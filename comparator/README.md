# Comparator configuration

This folder contains the statement-only `Challenge.lean`, `comparator.json`, and `lakefile.toml` used to compare the verified solution library (`BSDArtinCMRM`) against the locked 72-theorem signatures.

## Staging a single comparator workspace from sibling `lean/` and `comparator/` folders

Because `lake comparator` expects `Challenge.lean`, `comparator.json`, and the solution library (`BSDArtinCMRM.lean` and `BSDArtinCMRM/`) inside one Lake workspace, stage a fresh temporary directory from the repository root as follows (set `PATH` after `cd "$STAGE"` so `lean --print-prefix` resolves the pinned `lean-toolchain` and finds bundled `nanoda_bin` when `"enable_nanoda": true`):

```bash
STAGE=$(mktemp -d)
cp -a comparator/lakefile.toml comparator/Challenge.lean comparator/comparator.json "$STAGE/"
cp -a lean/lean-toolchain lean/lake-manifest.json lean/BSDArtinCMRM.lean lean/BSDArtinCMRM "$STAGE/"
cd "$STAGE"
export PATH="$(lean --print-prefix)/bin:$PATH"
lake build Challenge BSDArtinCMRM
lake comparator
lake comparator --paranoid
```

For an additional check with standalone NanoDa `0.4.32`, copy `comparator.json` with `"enable_nanoda": false` and add `"external_kernels": {"nanoda": ["/path/to/nanoda_0.4.32/nanoda_bin"]}` (a one-element JSON list), then run `lake comparator`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
