# What to Read: `BSDArtinCMRM`

Guide to the Lean 4 (`v4.35.0`, Mathlib `56a00585`) formalization of *Birch and Swinnerton-Dyer Rank Conjecture Proven in Every Dimension for Complex and Real Multiplication* (aligned with version 1 of the paper, Zenodo `10.5281/zenodo.25501472`).

> **Library comments note:** Comments and docstrings throughout this Lean library are short informal signposts to help readers navigate the files; they omit hypotheses and technical conventions. **What is proved is the Lean statement** in the `.lean` source files themselves.

## 1. Architecture and Scope

- **Standard axioms only:** Every one of the 88 mapped declarations in `CLAIM_MAP.tsv` depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom `axiom` declarations, audited by `scripts/check.sh` and `PrintAxioms.lean`. Shared definitions (`Defs/` and `Inputs/OutsideDefs.lean`, `Inputs/OutsideSec45Defs.lean`, `Inputs/SeparatedBundleDefs.lean`) and `comparator/Challenge.lean` import no `BSDArtinCMRM.Proofs` modules.
- **78 unconditional pure-Mathlib theorems and witnesses (`PROVED`):**
  - 61 self-contained theorems across Sections 2–6 covering algebraic RM dichotomy, Frobenius reciprocity, character-shift units, Skolem–Noether, Double Centralizer, Rosati positivity, trace-Gram polarization, cyclic class-function spanning, local Euler factors and Mackey/inertia-orbit identities, functional-equation symmetry, Phragmén–Lindelöf strip growth, virtual-quotient completion, four-interval shift-bit averaging, Choquet submodularity, real-block tracial energy, compressed-trace radical quotients, calibration/retention, and Proposition 6.4 support/equivariance/`E`-kernel/weak-approximation/Gram deductions.
  - 11 end-to-end separated-input Block 5 theorems in `Inputs/` (`prop64_from_separated_inputs`, `Inputs.prop64_from_separated_inputs_nonreal`, `Inputs.prop64_from_separated_inputs_real`, `Inputs.step4eA_finite_subgroup_reduction`, `Inputs.step4eB_direction_extraction_nonreal`, `Inputs.step4eB_direction_extraction_real`, `Inputs.step4eC_calib_retention_telescoping`, `Inputs.step1c3_equivariance_nonreal`, `Inputs.step1c3_eigen_real`, `Inputs.step2c2_descend_points_to_mw`, `Inputs.step3b1_relation_bound`) closing all six own-paper Block 5 steps (`4e-A`, `4e-B`, `4e-C`, `1c-3`, `2c-2`, `3b-1`).
  - 6 kernel-checked concrete consistency witnesses in `Inputs/Witnesses.lean` (`witness_4eA`, `witness_4eB`, `witness_4eC`, `witness_1c3`, `witness_2c2`, `witness_3b1`) proving non-vacuity of every separated cited-input structure.
- **10 conditional headline assembly/reduction deductions (`PROVED GIVEN` explicit named structures):** Theorem 2.4 (`CyclicCMReductionData`), Theorem 2.6(i)–(ii) (`PotentiallyCMSystem`, `SelfAdjointRMSystem`), and all 7 headline specializations of Theorem 1.1(a)–(b) and Theorem 1.2(a)–(e) (`PotentiallyCMSystem`, `SelfAdjointRMSystem`, `IsogenousProductSystem`).

## 2. Proved vs. Supplied Arithmetic-Geometry & Cited-Paper Boundary

1. **Derived in Lean (Blocks 1–5 closed; 0 open own-paper steps):**
   - **Block 1 (Representation & local-block identifications):** `PotentiallyCMSystem.cyclicRed` acts directly on `S.mwRepKQ.comp H.subtype` and `restrictEulerData S.eulerK H`; Step 1 local orbit Euler factorization from untwisted `projLocal`; Step 3 splitting from `splitProjQ` + totally-real complexification; `IsogenousProductSystem` rational isogeny descent and untwisted same-place direct-sum Weil-module splitting.
   - **Block 2 (Endomorphisms & splitting):** Step 1 orthogonal idempotents from `mwDecomp`; center degree `[M : M₀] = [H₁ : H₀]` from `centerAct_fixedField`; `SelfAdjointRMSystem` derives `centralizerEmbed` from `centralizerHodgeAct` and proves `C = E ∨ C = M` via `prop_rm_dichotomy`; Step 3 CM/totally-real field proved on `fixedSubalgebra (splitMatAut i j)`.
   - **Block 3 (Analytic continuation, order `≤ 1`, & non-zero germs):** `SelfAdjointRMSystem` derives the Galois compositum tower, explicit `ℤ`-exponent virtual-product assembly, global `HasOrderAtMostOneOn` via `PhragmenLindelof.vertical_strip`, removable critical-line filling, and `analyticOrderAt ≠ ⊤` via `Complex.Gammaℂ` from `lFunSigmaK_prop31` (`Prop31CompletedLFunData`); `PotentiallyCMSystem.lFunK` and `CyclicCMReductionData.{factorLFun, splitLFun}` derive entireness and non-zero germs from `CompletedLFunData`.
   - **Block 4 (Section 3 Proposition 3.6 upper bounds):** `SelfAdjointRMSystem` and `PotentiallyCMSystem` derive upper bounds `m ≤ r` from converse-proof `RMUpperBoundClosureData` at actual degree `g = [E : ℚ]`.
   - **Block 5 (Sections 4–6 Proposition 6.4 lower bounds):** `PotentiallyCMSystem.split_cm_prop64`, `SelfAdjointRMSystem.prop64_on_centralizer_ker`, and `thm_cm_cyclic_reduction` take `Inputs.Prop64SeparatedInputs` and discharge `Prop64LowerBoundData` and `r ≤ homMultiplicity` end-to-end via `Inputs.prop64_from_separated_inputs` (chaining `Step4eA`, `Step4eB`, `Step4eC`, `Step2c2`, `Step1c3`, and `Step3b1`).
2. **Supplied arithmetic-geometry & cited-paper boundary outside pinned Mathlib `56a00585`:**
   - Concrete arithmetic-geometry realizations of abelian varieties `A/F`, polarizations, Rosati involutions, Mordell–Weil representations, `ℓ`-adic `H¹_ét`, Weil–Deligne representations, global/local endomorphism/Hodge actions, and the 15 cited papers — specifically **5 earlier papers by the author** (`Tower`, `Pairs`, `GoelRM`, `GoelWeil`, `GoelCM`) and **10 external cited references** (`Chandler`, `ChandlerGL`, `ChenRM`, `DD`, `OAISha`, `OAIBSD`, `OAIRH`, `ST68`, `Shimizu`, `Tate`) — are packaged as explicit named hypothesis fields in `PotentiallyCMSystem`, `SelfAdjointRMSystem`, `IsogenousProductSystem`, `CyclicCMReductionData`, `CompletedLFunData`, `Prop31CompletedLFunData`, `RMUpperBoundClosureData`, and `Inputs.Prop64SeparatedInputs`.
   - No assertion is made regarding the leading-coefficient formula.

## 3. Explicit Scope Notes

- **Full roster:** Use `CLAIM_MAP.tsv` (88 rows) and `PrintAxioms.lean` (88 entries) for the complete declaration roster, and [OPEN_STEPS.md](OPEN_STEPS.md) for the step-by-step closure summary of `4e-A`, `4e-B`, `4e-C`, `1c-3`, `2c-2`, and `3b-1`.
- **Comparator scope:** `comparator/Challenge.lean` and `comparator/comparator.json` lock the selected statement signatures verified by `lake comparator` and `nanoda 0.4.32`; all remaining supporting theorems remain proved in the library and audited by `scripts/check.sh`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
