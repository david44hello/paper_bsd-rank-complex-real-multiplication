#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
# Re-check every BSDArtinCMRM declaration with Lean's native kernel and independent export checkers.
# Supports Lean 4.35.0 split-file module mode (.olean / .olean.server / .olean.private).
set -euo pipefail

PROJECT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
WORK_DIR=
CHECKER_TIME_LIMIT_SECONDS=2400
MEMORY_WARN_KB=8000000
EXPORT_CHECKERS=("leanchecker --from-export" "leanchecker-paranoid --from-export" "lean4lean --import"
                 "nanoda" "con-leche --verified" "con-ron --verified")

SUMMARY=()
ANY_FAIL=0
RUN_EXIT=0 RUN_SECONDS=0 RUN_RSS_KB=0

die() { echo "ERROR: $*" >&2; exit 2; }

setup_work_dirs() {
    local work_root="$PROJECT_DIR/.lake/kernel_replay"
    mkdir -p "$work_root"
    WORK_DIR=$(mktemp -d "$work_root/run.XXXXXXXX") || die "cannot create isolated replay directory"
}

setup_environment() {
    export PATH="$HOME/.elan/bin:$PATH"
    cd "$PROJECT_DIR"
    local prefix
    prefix=$(lean --print-prefix) || die "cannot find the project's Lean toolchain"
    TOOLCHAIN_BIN="$prefix/bin"
    export LEAN_SYSROOT="$prefix"
    export LEAN_NUM_THREADS=1
    export LEAN_ABORT_ON_PANIC=1
    local tool
    for tool in lean leanchecker leanchecker-paranoid leanexport lean4lean nanoda_bin con-leche con-ron; do
        [[ -x "$TOOLCHAIN_BIN/$tool" ]] || die "missing toolchain binary $TOOLCHAIN_BIN/$tool"
    done
    command -v python3 > /dev/null || die "python3 is required"
    command -v rg > /dev/null || die "ripgrep is required"
    command -v timeout > /dev/null || die "GNU timeout is required"
    [[ -x /usr/bin/time ]] || die "GNU time (/usr/bin/time) is required"
    setup_work_dirs
    HELPER_DIR="$WORK_DIR/helpers"
    mkdir -p "$HELPER_DIR"
    write_constant_lister "$HELPER_DIR/ListConstants.lean"
    write_export_analyzer "$HELPER_DIR/analyze_export.py"
}

write_constant_lister() {
    cat > "$1" <<'EOF'
import Lean
open Lean

def nameLiteral (name : Name) : Except String String := do
  let parts ← name.componentsRev.reverse.mapM fun
    | .str _ part => match Name.escapePart part with
      | some escaped => pure escaped
      | none => throw s!"cannot write {name} as a name literal"
    | .num _ index => pure (toString index)
    | .anonymous => throw s!"anonymous component in {name}"
  return ".".intercalate parts

def main (oleanFiles : List String) : IO Unit := do
  for file in oleanFiles do
    let server : System.FilePath := file ++ ".server"
    let privateFile : System.FilePath := file ++ ".private"
    let split ← server.pathExists
    unless split == (← privateFile.pathExists) do
      throw (IO.userError s!"missing counterpart artifact for {file}")
    let files : Array System.FilePath :=
      if split then #[file, server, privateFile] else #[file]
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back?
      | throw (IO.userError s!"incomplete module data for {file}")
    unless data.isModule == split do
      throw (IO.userError s!"wrong module mode for {file}")
    for info in data.constants do
      if info.isUnsafe || info.isPartial then
        IO.eprintln s!"skipped unsafe/partial: {info.name}"
      else
        match nameLiteral info.name with
        | .ok literal => IO.println literal
        | .error message => throw (IO.userError message)
EOF
}

write_export_analyzer() {
    cat > "$1" <<'EOF'
import json, sys

DECLARATION_PREFIXES = tuple('{"%s":' % kind for kind in ("axiom", "def", "thm", "opaque", "quot", "inductive"))
export_path, names_path, missing_path = sys.argv[1:4]
names = {0: ""}
declared, axioms = set(), []
counts = {"records": 0, "quot_records": 0, "inductive_records": 0, "inductive_members": 0}
for line in open(export_path, encoding="utf-8"):
    if line.startswith('{"in":'):
        record = json.loads(line)
        part = record["str"] if "str" in record else record["num"]
        component = str(part["str"] if "str" in part else part["i"])
        prefix = names[part["pre"]]
        names[record["in"]] = prefix + "." + component if prefix else component
    elif line.startswith(DECLARATION_PREFIXES):
        (kind, body), = json.loads(line).items()
        counts["records"] += 1
        if kind == "inductive":
            members = body["types"] + body["ctors"] + body["recs"]
            counts["inductive_records"] += 1
            counts["inductive_members"] += len(members)
            declared.update(names[member["name"]] for member in members)
        else:
            declared.add(names[body["name"]])
            counts["quot_records"] += kind == "quot"
            if kind == "axiom":
                axioms.append(names[body["name"]])
requested = [line.strip().replace("«", "").replace("»", "") for line in open(names_path, encoding="utf-8")]
requested = [name for name in requested if name]
missing = [name for name in requested if name not in declared]
with open(missing_path, "w", encoding="utf-8") as out:
    out.write("".join(name + "\n" for name in missing))
for key, value in counts.items():
    print(f"{key}={value}")
print(f"requested={len(requested)}")
print(f"missing={len(missing)}")
print("axioms=" + ",".join(axioms))
EOF
}

all_modules() { { echo BSDArtinCMRM; rg --files --hidden --no-ignore BSDArtinCMRM -g '*.lean' | sed 's|\.lean$||; s|/|.|g'; } | sort; }
olean_of() { echo "$PROJECT_DIR/.lake/build/lib/lean/${1//.//}.olean"; }
source_of() { echo "$PROJECT_DIR/${1//.//}.lean"; }

check_oleans_fresh() {
    local module
    MISSING_MODULES=(); STALE_MODULES=()
    for module in "$@"; do
        if [[ ! -f $(olean_of "$module") ]]; then MISSING_MODULES+=("$module")
        elif [[ $(source_of "$module") -nt $(olean_of "$module") ]]; then STALE_MODULES+=("$module"); fi
    done
    (( ${#MISSING_MODULES[@]} == 0 && ${#STALE_MODULES[@]} == 0 )) && return 0
    (( ${#MISSING_MODULES[@]} )) && echo "PRECONDITION: no olean for: ${MISSING_MODULES[*]}" >&2
    (( ${#STALE_MODULES[@]} )) && echo "PRECONDITION: olean older than source for: ${STALE_MODULES[*]}" >&2
    return 3
}

snapshot_inputs() {
    python3 -I - "$PROJECT_DIR" <<'PY'
import hashlib, pathlib, sys
root = pathlib.Path(sys.argv[1])
sources = sorted([root / "BSDArtinCMRM.lean", *(root / "BSDArtinCMRM").rglob("*.lean")])
paths = set(sources)
paths.update(root / name for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"))
for source in sources:
    relative = source.relative_to(root).with_suffix(".olean")
    artifact = root / ".lake/build/lib/lean" / relative
    paths.add(artifact)
    paths.update(artifact.parent.glob(artifact.name + ".*"))
digest = hashlib.sha256()
for path in sorted(paths):
    digest.update(str(path.relative_to(root)).encode() + b"\0")
    if not path.is_file():
        digest.update(b"MISSING\0")
        continue
    with path.open("rb") as stream:
        content = hashlib.sha256()
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            content.update(chunk)
    digest.update(b"FILE\0" + content.digest())
print(digest.hexdigest())
PY
}

check_lake_fresh() {
    if ! lake --no-build build BSDArtinCMRM > "$WORK_DIR/build_freshness.log" 2>&1; then
        echo "PRECONDITION: Lake cannot confirm current sources are built; see $WORK_DIR/build_freshness.log" >&2
        return 3
    fi
}

record() { SUMMARY+=("$(printf '%-36s %s' "$1" "$2")"); }

timed_run() {
    local out=$1 err=$2; shift 2
    RUN_EXIT=0
    if [[ $out == "$err" ]]; then
        /usr/bin/time -o "$err.time" -f '%e %M' \
            timeout "$CHECKER_TIME_LIMIT_SECONDS" nice -n 19 "$@" > "$out" 2>&1 || RUN_EXIT=$?
    else
        /usr/bin/time -o "$err.time" -f '%e %M' \
            timeout "$CHECKER_TIME_LIMIT_SECONDS" nice -n 19 "$@" > "$out" 2> "$err" || RUN_EXIT=$?
    fi
    read -r RUN_SECONDS RUN_RSS_KB < <(tail -n 1 "$err.time")
    [[ $RUN_SECONDS =~ ^[0-9.]+$ && $RUN_RSS_KB =~ ^[0-9]+$ ]] || { RUN_SECONDS=0; RUN_RSS_KB=0; }
}

resource_note() {
    local note
    note=$(awk -v seconds="$RUN_SECONDS" -v kb="$RUN_RSS_KB" \
        'BEGIN { printf "%.0f s, peak RSS %.1f GB", seconds, kb / 1e6 }')
    (( RUN_RSS_KB > MEMORY_WARN_KB )) && note+=" (ABOVE 8 GB)"
    echo "$note"
}

show_failure_tail() { echo "---- last lines of $1:" >&2; grep -v '^/\|^backtrace' "$1" | tail -n 12 >&2 || true; }

is_parent_module() {
    local other
    for other in "${ALL_MODULES[@]}"; do [[ $other == "$1".* ]] && return 0; done
    return 1
}

leanchecker_replay() {
    local label=$1; shift
    local module log failed=() replayed=0 total_seconds=0 peak_kb=0
    mkdir -p "$LOG_DIR/leanchecker"
    for module in "$@"; do
        if is_parent_module "$module"; then
            if [[ -n $("$TOOLCHAIN_BIN/lean" --run "$HELPER_DIR/ListConstants.lean" "$(olean_of "$module")" 2>&1) ]]; then
                record "$label" "FAIL(parent module $module declares constants)"
                ANY_FAIL=1; return 1
            fi
            echo "  $module: parent module with zero declarations"
            continue
        fi
        log="$LOG_DIR/leanchecker/$module.log"
        timed_run "$log" "$log" lake env "$TOOLCHAIN_BIN/leanchecker" "$module"
        replayed=$((replayed + 1))
        total_seconds=$(awk -v a="$total_seconds" -v b="$RUN_SECONDS" 'BEGIN { print a + b }')
        (( RUN_RSS_KB > peak_kb )) && peak_kb=$RUN_RSS_KB
        if (( RUN_EXIT == 0 )); then echo "  $module: accepted"
        else echo "  $module: REJECTED (exit $RUN_EXIT)"; failed+=("$module"); show_failure_tail "$log"; fi
    done
    RUN_SECONDS=$total_seconds; RUN_RSS_KB=$peak_kb
    if (( ${#failed[@]} == 0 )); then record "$label" "PASS($replayed modules, $(resource_note))"; return 0; fi
    record "$label" "FAIL(${#failed[@]} of $replayed modules: ${failed[*]}; logs in $LOG_DIR/leanchecker)"
    ANY_FAIL=1; return 1
}

list_constants() {
    local names_file=$1; shift
    local module
    local -a oleans=()
    for module in "$@"; do oleans+=("$(olean_of "$module")"); done
    if ! "$TOOLCHAIN_BIN/lean" --run "$HELPER_DIR/ListConstants.lean" "${oleans[@]}" \
        > "$names_file" 2> "$names_file.skipped"; then
        record "leanexport" "FAIL(listing constants failed: $(grep -v '^skipped' "$names_file.skipped" | head -n 1))"
        ANY_FAIL=1; return 1
    fi
}

export_constants() {
    local export_file=$1 names_file=$2; shift 2
    local log="$export_file.log"
    local -a names
    mapfile -t names < "$names_file"
    (( ${#names[@]} > 0 )) || { record "leanexport" "FAIL(no constants to export)"; ANY_FAIL=1; return 1; }
    timed_run "$export_file" "$log" lake env "$TOOLCHAIN_BIN/leanexport" "$@" -- "${names[@]}"
    if (( RUN_EXIT != 0 )) || [[ -s $log ]]; then
        record "leanexport" "FAIL(exit $RUN_EXIT; $log)"; show_failure_tail "$log"; ANY_FAIL=1; return 1
    fi
}

analyze_export() {
    local export_file=$1 names_file=$2 key value
    python3 -I "$HELPER_DIR/analyze_export.py" "$export_file" "$names_file" "$export_file.missing" \
        > "$export_file.analysis" || { record "leanexport" "FAIL(cannot analyze $export_file)"; ANY_FAIL=1; return 1; }
    while IFS='=' read -r key value; do printf -v "EXPORT_${key^^}" '%s' "$value"; done < "$export_file.analysis"
    if (( EXPORT_MISSING != 0 || EXPORT_RECORDS == 0 )); then
        record "leanexport" "FAIL(declares $EXPORT_RECORDS records and lacks $EXPORT_MISSING of $EXPORT_REQUESTED requested names)"
        ANY_FAIL=1; return 1
    fi
    EXPECTED_RECORD_COUNT=$EXPORT_RECORDS
    EXPECTED_LEAN4LEAN_COUNT=$(( EXPORT_RECORDS - (EXPORT_QUOT_RECORDS > 0 ? EXPORT_QUOT_RECORDS - 1 : 0) ))
    EXPECTED_NANODA_COUNT=$(( EXPORT_RECORDS - EXPORT_INDUCTIVE_RECORDS + EXPORT_INDUCTIVE_MEMBERS ))
    record "leanexport" "PASS($EXPORT_REQUESTED requested constants + dependencies = $EXPORT_RECORDS declaration records, $(du -h "$export_file" | cut -f1), $(resource_note))"
}

write_nanoda_config() {
    local config=$1 export_file=$2
    python3 -I - "$config" "$export_file" "$EXPORT_AXIOMS" <<'EOF'
import json, sys
config_path, export_path, axioms = sys.argv[1:4]
with open(config_path, "w", encoding="utf-8") as out:
    json.dump({"export_file_path": export_path, "use_stdin": False,
               "permitted_axioms": [name for name in axioms.split(",") if name],
               "unpermitted_axiom_hard_error": True, "num_threads": 1,
               "nat_extension": True, "string_extension": True, "print_success_message": True}, out)
EOF
}

export_checker() {
    local label=$1 accept_regex=$2 count_regex=$3 expected=$4; shift 4
    local log="$LOG_DIR/export_${label//[^A-Za-z0-9]/_}.log" count reason
    timed_run "$log" "$log" "$@"
    if (( RUN_EXIT == 124 )); then
        record "$label" "FAIL(stopped at the ${CHECKER_TIME_LIMIT_SECONDS} s limit)"; ANY_FAIL=1; return 1
    fi
    if (( RUN_EXIT == 2 )) && reason=$(grep -Eo '(declined|not implemented yet): [^[(]*' "$log" | head -n 1) \
        && [[ -n $reason ]]; then
        record "$label" "FAIL(checker declined export: ${reason% })"; ANY_FAIL=1; return 1
    fi
    if (( RUN_EXIT != 0 )) || ! grep -Eq "$accept_regex" "$log"; then
        record "$label" "FAIL(exit $RUN_EXIT, $(resource_note); $log)"; show_failure_tail "$log"; ANY_FAIL=1; return 1
    fi
    if [[ -z $count_regex ]]; then
        record "$label" "PASS(no count printed; export has $EXPORT_RECORDS records, $(resource_note))"; return 0
    fi
    count=$(grep -Eo "$count_regex" "$log" | grep -Eo '[0-9]+' | tail -n 1 || true)
    if [[ $count != "$expected" ]]; then
        record "$label" "FAIL(reports ${count:-no} declarations, expected $expected; $log)"; ANY_FAIL=1; return 1
    fi
    record "$label" "PASS($count declarations, $(resource_note))"
}

run_export_checkers() {
    local export_file=$1 not_passed=0
    write_nanoda_config "$export_file.nanoda.json" "$export_file"
    export_checker "${EXPORT_CHECKERS[0]}" "Lean default kernel accepts" "" "" \
        "$TOOLCHAIN_BIN/leanchecker" --from-export "$export_file" || not_passed=$((not_passed + 1))
    export_checker "${EXPORT_CHECKERS[1]}" "Lean default kernel accepts" "" "" \
        "$TOOLCHAIN_BIN/leanchecker-paranoid" --from-export "$export_file" || not_passed=$((not_passed + 1))
    export_checker "${EXPORT_CHECKERS[2]}" "^checked [0-9]+ declarations" "^checked [0-9]+ declarations" \
        "$EXPECTED_LEAN4LEAN_COUNT" "$TOOLCHAIN_BIN/lean4lean" --import "$export_file" || not_passed=$((not_passed + 1))
    export_checker "${EXPORT_CHECKERS[3]}" "no typechecker errors" "^Checked [0-9]+ declarations with no typechecker errors" \
        "$EXPECTED_NANODA_COUNT" "$TOOLCHAIN_BIN/nanoda_bin" "$export_file.nanoda.json" || not_passed=$((not_passed + 1))
    export_checker "${EXPORT_CHECKERS[4]}" "^con-leche: accepted [0-9]+ declarations" "accepted [0-9]+ declarations" \
        "$EXPECTED_RECORD_COUNT" "$TOOLCHAIN_BIN/con-leche" --jobs=1 "$export_file" || not_passed=$((not_passed + 1))
    export_checker "${EXPORT_CHECKERS[5]}" "^con-ron: accepted [0-9]+ declarations" "accepted [0-9]+ declarations" \
        "$EXPECTED_RECORD_COUNT" "$TOOLCHAIN_BIN/con-ron" --jobs=1 "$export_file" || not_passed=$((not_passed + 1))
    return "$not_passed"
}

print_summary() {
    echo
    echo "==== kernel_replay summary $(date '+%Y%m%d__%H:%M') — logs in $LOG_DIR ===="
    printf '%s\n' "${SUMMARY[@]}"
}

main_full_run() {
    mapfile -t ALL_MODULES < <(all_modules)
    LOG_DIR="$WORK_DIR/logs_$(date +%Y%m%d_%H%M)"
    mkdir -p "$LOG_DIR"
    echo "Project $PROJECT_DIR: ${#ALL_MODULES[@]} modules; toolchain $TOOLCHAIN_BIN"
    check_lake_fresh || exit 3
    check_oleans_fresh "${ALL_MODULES[@]}" || exit 3

    local before names_file="$WORK_DIR/bsd_constants.txt" export_file="$WORK_DIR/bsd_export.ndjson" label
    before=$(snapshot_inputs) || die "cannot snapshot replay inputs"

    echo "(a) leanchecker olean replay, one process per module:"
    leanchecker_replay "leanchecker (olean replay)" "${ALL_MODULES[@]}" || true
    echo "(b) leanexport of every safe BSDArtinCMRM constant with its dependencies..."
    if list_constants "$names_file" "${ALL_MODULES[@]}" \
        && export_constants "$export_file" "$names_file" "${ALL_MODULES[@]}" \
        && analyze_export "$export_file" "$names_file"; then
        echo "    $EXPORT_RECORDS declaration records; running the 6 export checkers..."
        run_export_checkers "$export_file" || true
        record "axioms declared in the export" "${EXPORT_AXIOMS//,/, }"
    else
        for label in "${EXPORT_CHECKERS[@]}"; do record "$label" "SKIPPED(export failed)"; done
        ANY_FAIL=1
    fi
    record "not exported (unsafe/partial)" "$(grep -c '^skipped' "$names_file.skipped" || true) compiler helpers (excluded from both native replay and export)"

    local changed=0 after
    after=$(snapshot_inputs) || die "cannot recheck replay inputs"
    [[ $before == "$after" ]] || changed=1
    (( changed )) && record "consistency" "INCONSISTENT(inputs changed during run)"
    print_summary
    if (( ANY_FAIL )); then
        echo "FAIL kernel_replay encountered checker failure(s)." >&2
        exit 1
    fi
    if (( changed )); then
        echo "FAIL kernel_replay inputs changed during run." >&2
        exit 3
    fi
    echo "PASS All native and export kernel replay checks succeeded."
    exit 0
}

main() {
    case "${1:-}" in
        "") setup_environment; main_full_run ;;
        *) die "unknown argument '$1' (run with no arguments)" ;;
    esac
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
    main "$@"
fi
