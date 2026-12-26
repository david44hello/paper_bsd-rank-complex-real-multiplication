> **Status update (Partial formalization — supersedes earlier scope statements below):** The 10 conditional headline deductions (and `prop64_from_separated_inputs` with its 2 assembly wrappers) are currently vacuous for positive analytic rank (`r > 0`) due to a quantifier bug in `Inputs.Prop64SeparatedInputs.sec4b` that forces `r = 0`, and additional own-paper steps remain packaged inside the typed input structures. See [`README.md`](README.md) for the current scope summary; a repaired formalization is forthcoming.

# Library Boundary and Closed Own-Paper Steps (`BSDArtinCMRM`)

This note records the scope of the Lean 4 (`v4.35.0`, pinned Mathlib `56a00585`) formalization of *Birch and Swinnerton-Dyer Rank Conjecture Proven in Every Dimension for Complex and Real Multiplication* and documents how all six previously open Block 5 own-paper steps are now proved in Lean from separated cited-input structures.

## Summary

- **Formalized declarations:** 88 mapped declarations in `CLAIM_MAP.tsv` (78 unconditional pure-Mathlib theorems and consistency witnesses across Sections 2–6 and 10 conditional assembly/reduction theorems for Theorem 2.4, Theorem 2.6(i)–(ii), Theorem 1.1(a)–(b), and Theorem 1.2(a)–(e)), depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
- **Own-paper steps closed (0 remaining open own-paper steps):**
  - **Blocks 1–4 (Sections 2–3):** Proved in Lean on `PotentiallyCMSystem`, `SelfAdjointRMSystem`, `IsogenousProductSystem`, and `CyclicCMReductionData`.
  - **Block 5 (Sections 4–6):** All six previously open own-paper steps (`1c-3`, `2c-2`, `3b-1`, `4e-A`, `4e-B`, `4e-C`) are now **proved** in `BSDArtinCMRM/Inputs/` (`Step4eA.lean`, `Step4eB.lean`, `Step4eC.lean`, `Step1c3.lean`, `Step2c2.lean`, `Step3b1.lean`), assembled end-to-end in `Inputs/Assembly.lean` (`prop64_from_separated_inputs`, `_nonreal`, `_real`), instantiated by six kernel-checked non-vacuous consistency witnesses in `Inputs/Witnesses.lean` (`witness_4eA` through `witness_3b1`), and wired directly into `PotentiallyCMSystem.split_cm_prop64`, `SelfAdjointRMSystem.prop64_on_centralizer_ker`, and `thm_cm_cyclic_reduction` via `Inputs.Prop64SeparatedInputs`.
- **Remaining library boundary outside pinned Mathlib `56a00585`:**
  - Constructing concrete abelian varieties `A/F`, polarizations, Rosati involutions, Mordell–Weil representations, `ℓ`-adic `H¹_ét`, Weil–Deligne Euler data, and realizing the 15 cited papers (5 earlier papers by the author: `Tower`, `Pairs`, `GoelRM`, `GoelWeil`, `GoelCM`; and 10 external references: `Chandler`, `ChandlerGL`, `ChenRM`, `DD`, `OAISha`, `OAIBSD`, `OAIRH`, `ST68`, `Shimizu`, `Tate`) inside the structured hypothesis interfaces (`PotentiallyCMSystem`, `SelfAdjointRMSystem`, `IsogenousProductSystem`, `CyclicCMReductionData`, and `Inputs.Prop64SeparatedInputs`).
  - No assertion is made regarding the leading-coefficient formula.

---

## Status of the Six Rewritten Block 5 Own-Paper Steps (All 6 Proved & Wired)

1. **`4e-A` (`Inputs/Step4eA.lean`, `OutsideSec4LiftData`, `witness_4eA` — PROVED):**
   Constructs the continuous connected circle section `σ : Circle →* T_tor` from non-finite `K_grp` + `[GoelRM Prop. 2.1]` prime returns + Hecke uniqueness, lifts the 2-object CM period frame `b_frame` into the wreath product `BlockPermGrp`, proves the 4-point Haar average, and executes the finite quotient-subgroup reduction (`step4eA_finite_subgroup_reduction`) via an explicit 2-cocycle transfer coboundary in `Q_0`, producing provably finite `(U_fin, T_fin ◁ U_fin, J_fin ≤ U_fin, π_fin, γ_fin, t_i_fin)` with central `t_i_fin`. Verified non-vacuous on `M = ℚ(i), E = ℚ` by `witness_4eA`.

2. **`4e-B` (`Inputs/Step4eB.lean`, `OutsideSec4BlockData`, `witness_4eB` — PROVED):**
   Proves Grönwall volume integrality (`V_vol = F_vol → b / q ∈ ℕ₊`), two-placement `Q = I` collapse, conditional-expectation trace cyclicity (`Tr(M_bar) = 4 b α`), common radical quotient `W = F_free ⧸ rad(M_joint)` with central idempotents `P_cent s`, Wedderburn trace count, and character-isotypic projection `Q_ψ` extracting orthonormal directions `ξ, ζ` satisfying both halves of Eq. `(4.6)` (`step4eB_direction_extraction_nonreal`, `step4eB_direction_extraction_real`). Verified non-vacuous on `U = Q_8` acting faithfully on `ℍ ≅ ℝ^4` by `witness_4eB`.

3. **`4e-C` (`Inputs/Step4eC.lean`, `OutsideSec5CalibData`, `witness_4eC` — PROVED):**
   Proves Lemma 5.1 Moret–Bailly formal-group logarithm nontorsion (`∀ n > 0, n • P_glob ≠ 0`), positive rational rank, and abelian eligible tower; constructs coset unit directions `v_t`, integrates `MaskedSimplexMeasure` (`[ChenRM Prop. D.4]`), tracks all `i.val + 1` stages through terminal `Q = 1, a = W, c = A_*`, applies `(8.5)` rank-1 domination with explicit return integer `m_ret = ⌈S_cent / (4 η_ret)⌉ + 1`, and telescopes Proposition 5.4 to `0 < R_star` and `C_final ≤ R_star` (`step4eC_calib_retention_telescoping`). Verified non-vacuous by `witness_4eC`.

4. **`1c-3` (`Inputs/Step1c3.lean`, `OutsidePairEquivData`, `witness_1c3` — PROVED):**
   From unconditional `OutsidePairEquivData` (never guarded by failure of equivariance), proves char-`q` thick-point jet remainder membership in `I_low + I_high^q` and nilpotency, Mertens–Chebotarev band-difference limit, `[OAIRH Cor. 5.55 (5.21)]` `1/n_B` place scaling, and pairwise contradiction yielding `Q(i, a) = ρE a (Q(i, 1))` and real-character eigenrelations (`step1c3_equivariance_nonreal`, `step1c3_eigen_real`). Verified non-vacuous unconditionally on `Y = (1)` over `ℤ ⊂ ℚ` by `witness_1c3`.

5. **`2c-2` (`Inputs/Step2c2.lean`, `OutsideDescentData`, `witness_2c2` — PROVED):**
   Defines explicit `phiQ q y₀ y₁ := y₀ * y₁^q - y₁ * y₀^q`, proves the `𝔽_q`-bilinear pencil-minor expansion, thick-point unitness killing `ker_loc` for `deg > 1`, Galois fiber degree-one count, and genuine point descent from `W_alg` to `Q : Idx → W_mw` (`step2c2_descend_points_to_mw`). Verified non-vacuous using `Nat.Primes.not_summable_one_div` by `witness_2c2`.

6. **`3b-1` (`Inputs/Step3b1.lean`, `OutsideSlopeData`, `witness_3b1` — PROVED):**
   From unconditional `B`-sections and monic Gröbner division on `A/B`, proves Kronecker `slopeGram` additivity, `[ChandlerGL (9.19)]` positive definiteness at every real embedding `τ`, Loewner determinant monotonicity, Arakelov generic-injection slope comparison, and Eq. `(6.6)` (`step3b1_relation_bound`). Verified non-vacuous over all injective integer sublattices of `oneGram` by `witness_3b1`.

---

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
