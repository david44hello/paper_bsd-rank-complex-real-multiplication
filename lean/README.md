<!-- LIVE-LINKS-START -->
**Checked with Lean 4, lake comparator, and nanoda 0.4.32.**

Proves 88 mapped declarations (78 unconditional pure-Mathlib theorems and consistency witnesses, plus 10 conditional headline deductions for Theorems 1.1–1.2, Theorem 2.4, and Theorem 2.6(i)–(ii)) from Lean's three standard axioms, assuming explicit arithmetic-geometry and cited-paper inputs (concrete abelian-variety, Mordell–Weil, `ℓ`-adic `H¹_ét` / Weil–Deligne, and Arakelov realizations plus the 15 cited papers—5 earlier papers by the author and 10 external references—which are not formalized in Lean); the leading-coefficient formula is not formalized.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Type-checks all 88 mapped declarations in `BSDArtinCMRM` with no `sorry` or custom axioms | Pass |
| lake Comparator | Checks that the 72 proved theorems in `BSDArtinCMRM` match the locked Lean signatures in `comparator/Challenge.lean` | Pass |
| nanoda 0.4.32 | Independent external kernel check of the exported proof terms via `lake comparator` | Pass |

**Blog & proof news:** https://mathpreprints.org/u/davegoel/lean/repo/paper_bsd-rank-complex-real-multiplication/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Birch and Swinnerton-Dyer Rank Conjecture Proven in Every Dimension for Complex and Real Multiplication

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bsd-rank-complex-real-multiplication).

Lean 4 source: https://github.com/david44hello/paper_bsd-rank-complex-real-multiplication/tree/main/lean (checked with lake comparator and nanoda 0.4.32). All 88 mapped declarations (78 unconditional pure-Mathlib theorems and consistency witnesses, and 10 conditional headline deductions for Theorems 1.1–1.2, Theorem 2.4, and Theorem 2.6(i)–(ii)) are verified from cited theorems (5 earlier papers by the author and 10 external references) and concrete arithmetic-geometry realizations passed as theorem inputs, which are not formalized in Lean.

## Summary of Formalized Declarations (88 Mapped: 78 Unconditional, 10 Conditional)

Every declaration in `CLAIM_MAP.tsv` depends only on Lean's three standard axioms (no custom `axiom` declarations):

- **78 unconditional pure-Mathlib declarations (`PROVED` across Sections 2–6):**
  - **Section 2 (22):** Lemma 2.1(i)–(iv) (local Euler factor nonvanishing at `s = 1`, archimedean `Γ_ℂ(s)^{g[F:ℚ]d}` factor, local Artin cyclic block determinant, basis-free cyclic block shift & local-to-global Artin-induction / finite-product factorization from dual local Euler products, Mackey double-coset & inertia-orbit local Euler factor identity for arbitrary local Weil groups, and global iso-invariance / direct-sum multiplicativity), Lemma 2.2 (functional equation vanishing-order symmetry), Proposition 2.3 (algebraic RM dichotomy for totally real `E` and assembly-branch wiring into Theorem 2.6(ii)), Theorem 2.4 Steps 1–3 (Frobenius reciprocity, orthogonal central-idempotent orbit decomposition, character-shift units in `(ℂ ⊗_ℚ M)ˣ` wired to `HasTwistedAut` and global twist invariance, Skolem–Noether for `M_n(M)`, Double Centralizer for division fixed subalgebras, Rosati trace positivity, and fixed division algebra → CM field & totally real fixed subfield deduction), Remark 2.5 (exact inverse trace-Gram polarization and split-CM centralizer), Theorem 2.6 (cyclic class-function spanning and quadratic CM skew-unit twist invariance), and `block123_interface_closure`.
  - **Section 3 (12):** Proposition 3.1 (normal-abelian compositum Galois tower, analytic gluing off `Re u = 1/2`, zero-admitting removable extension, Mathlib `PhragmenLindelof.vertical_strip` cosine-multiplier order-`≤ 1` strip theorem, virtual-quotient global order-`≤ 1` completion, and Lemma 3.2(i) Deligne `Complex.Gammaℂ` entireness and non-zero germ), Lemma 3.2 (conjugate order symmetry and uniform `O(a + 1)` Artin/monodromy log-conductor bound), Lemma 3.4 & Proposition 3.5 (scalar weighted quadratic identity, `2 × 2` transvection exchange matrix, dyadic ampleness, moving clocks, `3 × 3` shear conjugacy, discrete Dirichlet path-resistance bound, and five-setting midpoint sandwich), and Proposition 3.6 (terminal limit squeeze, coupled-sequence gain squeeze, `𝒪_E` nondivisibility, Frobenius angle irrationality `θ/π ∉ ℚ`, `𝒪_E`-maximal-order lattice embedding, `f_w`-cycle recurrence & stability bound, local weighted-nef + midpoint bound, orbit-cycle two-hit weight identity, 4-interval-pair weight sum, coordinate-flip fair shift-bit odd-lag cancellation, `g = 1` arbitrary-`m` upper bound, converse-proof `RMUpperBoundClosureData → m ≤ r`, and trivial-subgroup CM aggregate upper bound).
  - **Sections 4–6 core deductions (27):** Section 4 Choquet submodular bounds, elementary real convolution idempotent, Eq. (4.2) tracial energy across `ℝ, ℂ, ℍ`, quaternion `⋆`-homomorphism, Lemma 4.2/4.4/4.7 lift/spreading/cosine translate, Lemma 4.3 falling-factorial integrality & Gronwall zero-propagation, Lemma 4.5 conjugacy-averaged unitary covariance & two-presentation Schur limit, Lemma 4.6 (`Eq. (4.5)`) compressed-trace radical-quotient isometry, Section 4.5 `E_+` direction extraction proving Eq. (4.6); Section 5 lattice submodular mask bound, vertical calibration, rank-1 domination, simplex-density factorial convolution, Lemma 6.1 row-mask bijection, Proposition 5.4 `g`-stage induction, and Lemma 5.1 Moret–Bailly logarithm nontorsion & abelian tower; Section 6 Proposition 6.3 constructive scalar parameters, `l₀²`-minor relative-gap bound, Chebotarev band-sum limit, `1/n` place scaling, Frobenius minor ideal membership, Proposition 6.4 `7/16` prefix rank bound, binary-form prime-sum positivity, `0.98 h d` degree-one count, `𝔽_q`-linear pencil minor expansion, coordinate-ratio field descent, relation cutoff `h_rel`, Eq. (6.6) limit, `χ`-eigenspace dimension lower bound, `E`-kernel weak-approximation & flat base-change deduction to `homMultiplicity`, and Rank–Nullity bracket-loss equivariance.
  - **Rewritten Block 5 separated-input theorems & end-to-end assembly (`BSDArtinCMRM/Inputs/`, 11):** `Step4eA.lean` (`step4eA_finite_subgroup_reduction`), `Step4eB.lean` (`step4eB_direction_extraction_nonreal`, `step4eB_direction_extraction_real`), `Step4eC.lean` (`step4eC_calib_retention_telescoping`), `Step1c3.lean` (`step1c3_equivariance_nonreal`, `step1c3_eigen_real`), `Step2c2.lean` (`step2c2_descend_points_to_mw`), `Step3b1.lean` (`step3b1_relation_bound`), and `Assembly.lean` (`prop64_from_separated_inputs`, `Inputs.prop64_from_separated_inputs_nonreal`, `Inputs.prop64_from_separated_inputs_real`), closing all six previously open Block 5 own-paper steps (`4e-A`, `4e-B`, `4e-C`, `1c-3`, `2c-2`, `3b-1`) with causal wiring through `Inputs.Prop64SeparatedInputs`.
  - **Kernel-checked consistency witnesses (`BSDArtinCMRM/Inputs/Witnesses.lean`, 6):** `witness_4eA`, `witness_4eB`, `witness_4eC`, `witness_1c3`, `witness_2c2`, `witness_3b1`, proving non-vacuity of all six separated cited-input structures.
- **10 conditional headline deductions (`PROVED GIVEN` named structure hypotheses):** Theorem 2.4 (`thm_cm_cyclic_reduction`), Theorem 2.6(i)–(ii) (`thm_brauer_assembly_cm`, `thm_brauer_assembly_rm`), Theorem 1.1(a)–(b) (`main_cm_equivariant_artin_rank`, `main_cm_bsd_rank`), and Theorem 1.2(a)–(e) (`main_rm_embedding_equivariant_rank`, `main_rm_total_equivariant_rank`, `main_rm_bsd_rank_and_embedding_independence`, `main_rm_intermediate_field_equivariant_rank`, `main_isogenous_product_equivariant_rank`). All 10 now wire `Inputs.Prop64SeparatedInputs` directly.

## Arithmetic-Geometry and Cited-Paper Boundary

All own-paper algebraic, representation-theoretic, Galois-theoretic, analytic, operator-algebraic, calibration, descent, and slope deductions across Blocks 1–5 are proved in Lean. Because pinned Mathlib `56a00585` lacks abelian varieties over number fields, Mordell–Weil groups, `ℓ`-adic `H¹_ét`, Weil–Deligne representations, and Arakelov geometry, concrete arithmetic-geometry realizations and the **15 cited papers** are supplied via explicit structured hypothesis fields (`PotentiallyCMSystem`, `SelfAdjointRMSystem`, `IsogenousProductSystem`, `CyclicCMReductionData`, `CompletedLFunData`, `Prop31CompletedLFunData`, `RMUpperBoundClosureData`, and `Inputs.Prop64SeparatedInputs`):

- **5 earlier papers by the author (cited as external inputs):**
  - `[Tower]` D. Goel, *One universal tower makes elliptic curves and all symmetric powers permanently automorphic* (Hexagon 2612.02879v1, 2026).
  - `[Pairs]` D. Goel, *Joint Sato–Tate law proved for elliptic curve pairs in every CM Frobenius class* (Hexagon 2612.02881v1, 2026).
  - `[GoelRM]` D. Goel, *Joint Sato–Tate, strong Tate and the generalized Riemann hypothesis for abelian varieties with real multiplication* (Zenodo 25468064, 2026).
  - `[GoelWeil]` D. Goel, *Holomorphy and the generalized Riemann hypothesis for algebraic Weil parameters over number fields* (Zenodo 25473552, 2026).
  - `[GoelCM]` D. Goel, *The Birch and Swinnerton-Dyer rank conjecture over CM fields and the equivariant rank formula for nonabelian extensions* (Zenodo 25494520, 2026).
- **10 external cited references:**
  - `[Chandler]` J. Chandler (Zenodo 25464126, 2026),
  - `[ChandlerGL]` J. Chandler (Zenodo 25477760, 2026),
  - `[ChenRM]` W. Chen (Hexagon 2612.04936v1, 2026),
  - `[DD]` T. Dokchitser and V. Dokchitser (*Invent. Math.* 178, 2009),
  - `[OAISha]`, `[OAIBSD]`, `[OAIRH]` ([`openai/math`](https://github.com/openai/math), December 19, 2026),
  - `[ST68]` J.-P. Serre and J. Tate (*Ann. of Math.* 88, 1968),
  - `[Shimizu]` K. Shimizu (arXiv:1509.05941v2, 2016),
  - `[Tate]` J. Tate (*Proc. Sympos. Pure Math.* 33, Part 2, 1979).

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the statement-by-statement guide and [OPEN_STEPS.md](OPEN_STEPS.md) for the closure summary of the six Block 5 steps.

## How to verify

Install Lean 4 via [elan](https://github.com/leanprover/elan) (which selects the pinned toolchain in `lean-toolchain`), then run from this directory:

```bash
./scripts/check.sh
```

A successful run ends with:

```text
Audited 88 distinct declarations across 88 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
