-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Classical

/-! ### Helper Lemmas -/

/-- For `a > 0`, `z ↦ (a : ℂ) ^ (c * z)` is analytic at every `s : ℂ` and never vanishes. -/
private lemma analyticAt_cpow_mul_const {a : ℝ} (ha : 0 < a) (c s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (a : ℂ) ^ (c * z)) s ∧ (a : ℂ) ^ (c * s) ≠ 0 := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have heq : (fun z : ℂ => (a : ℂ) ^ (c * z)) =
      fun z : ℂ => Complex.exp (Complex.log (a : ℂ) * (c * z)) := by
    ext z
    rw [Complex.cpow_def_of_ne_zero haC]
  have hlin : AnalyticAt ℂ (fun z : ℂ => Complex.log (a : ℂ) * (c * z)) s :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id)
  refine ⟨?_, ?_⟩
  · rw [heq]; exact hlin.cexp
  · rw [Complex.cpow_def_of_ne_zero haC]; exact Complex.exp_ne_zero _

/-- Generalized cyclic block matrix `M(f, T, B)` with `I_n` on the diagonal, `-T • I_n` on the
superdiagonal `k = j + 1`, and `-B` at `(f - 1, 0)` (equal to `1 - B` when `f = 1`). -/
private def cyclicDetAux (f : ℕ) [NeZero f] {n : ℕ} (T : ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin f × Fin n) (Fin f × Fin n) ℂ :=
  (1 : Matrix (Fin f × Fin n) (Fin f × Fin n) ℂ) -
    Matrix.of fun (p q : Fin f × Fin n) =>
      if p.1.val + 1 < f then
        if q.1.val = p.1.val + 1 then T * (1 : Matrix (Fin n) (Fin n) ℂ) p.2 q.2 else 0
      else
        if q.1.val = 0 then B p.2 q.2 else 0

/-- Induction on `f ≥ 1`: `det (cyclicDetAux f T B) = det (1 - T ^ (f - 1) • B)`. -/
private lemma det_cyclicDetAux : ∀ (f : ℕ) [NeZero f] {n : ℕ} (T : ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ),
    (cyclicDetAux f T B).det = (1 - T ^ (f - 1) • B).det
  | 0, h, _, _, _ => absurd rfl h.out
  | 1, _, n, T, B => by
      let e : Fin 1 × Fin n ≃ Fin n :=
        { toFun := Prod.snd
          invFun := fun r => (0, r)
          left_inv := fun ⟨i, r⟩ => Prod.ext (Fin.eq_zero i).symm rfl
          right_inv := fun _ => rfl }
      have hmat : (cyclicDetAux 1 T B).reindex e e = 1 - B := by
        ext r c
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, cyclicDetAux, e, Matrix.one_apply]
      rw [← Matrix.det_reindex_self e (cyclicDetAux 1 T B), hmat, Nat.sub_self, pow_zero, one_smul]
  | k + 2, _, n, T, B => by
      let e : Fin (k + 2) × Fin n ≃ Fin n ⊕ (Fin (k + 1) × Fin n) :=
        { toFun := fun p =>
            if h : p.1.val = 0 then Sum.inl p.2
            else Sum.inr (⟨p.1.val - 1, by omega⟩, p.2)
          invFun := fun s =>
            match s with
            | Sum.inl r => (0, r)
            | Sum.inr q => (q.1.succ, q.2)
          left_inv := fun ⟨i, r⟩ => by
            by_cases h : i.val = 0
            · simp only [h, ↓reduceDIte]
              exact Prod.ext (Fin.ext h.symm) rfl
            · simp only [h, ↓reduceDIte]
              exact Prod.ext (Fin.ext (by simp; omega)) rfl
          right_inv := fun s => by
            cases s with
            | inl r => simp
            | inr q =>
              rcases q with ⟨j, r⟩
              have hne : j.succ.val ≠ 0 := by simp [Fin.val_succ]
              simp only [hne, ↓reduceDIte]
              exact congrArg Sum.inr (Prod.ext (Fin.ext (by simp)) rfl) }
      let B_blk : Matrix (Fin n) (Fin (k + 1) × Fin n) ℂ :=
        Matrix.of fun r q => if q.1.val = 0 then -(T * (1 : Matrix (Fin n) (Fin n) ℂ) r q.2) else 0
      let C_blk : Matrix (Fin (k + 1) × Fin n) (Fin n) ℂ :=
        Matrix.of fun p c => if p.1.val = k then -(B p.2 c) else 0
      let D_blk : Matrix (Fin (k + 1) × Fin n) (Fin (k + 1) × Fin n) ℂ :=
        (1 : Matrix (Fin (k + 1) × Fin n) (Fin (k + 1) × Fin n) ℂ) -
          Matrix.of fun (p q : Fin (k + 1) × Fin n) =>
            if p.1.val + 1 < k + 1 then
              if q.1.val = p.1.val + 1 then T * (1 : Matrix (Fin n) (Fin n) ℂ) p.2 q.2 else 0
            else 0
      have hreidx : (cyclicDetAux (k + 2) T B).reindex e e =
          Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) B_blk C_blk D_blk := by
        ext s₁ s₂
        cases s₁ with
        | inl r =>
          cases s₂ with
          | inl c =>
            simp [Matrix.reindex_apply, Matrix.submatrix_apply, cyclicDetAux, e,
              Matrix.fromBlocks, Matrix.one_apply]
          | inr q =>
            rcases q with ⟨j, c⟩
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks,
              Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, e, Equiv.coe_fn_symm_mk,
              cyclicDetAux, B_blk, Matrix.sub_apply, Matrix.one_apply]
            have hne : ((0 : Fin (k + 2)), r) ≠ (j.succ, c) := by
              intro heq
              have := congrArg (fun p : Fin (k + 2) × Fin n => p.1.val) heq
              simp [Fin.val_succ] at this
            simp only [↓reduceIte, hne, zero_sub, Fin.val_zero, zero_add, Fin.val_succ,
              Nat.succ_inj]
            by_cases hj : j.val = 0
            · simp [hj]
            · simp [hj]
        | inr p =>
          rcases p with ⟨i, r⟩
          cases s₂ with
          | inl c =>
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks,
              Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, e, Equiv.coe_fn_symm_mk,
              cyclicDetAux, C_blk, Matrix.sub_apply, Matrix.one_apply]
            have hne : (i.succ, r) ≠ ((0 : Fin (k + 2)), c) := by
              intro heq
              have := congrArg (fun p : Fin (k + 2) × Fin n => p.1.val) heq
              simp [Fin.val_succ] at this
            simp only [hne, ↓reduceIte, zero_sub, Fin.val_zero, Fin.val_succ]
            by_cases hi : i.val = k
            · simp [hi]
            · have hlt : i.val + 1 + 1 < k + 2 := by omega
              simp [hi, hlt]
          | inr q =>
            rcases q with ⟨j, c⟩
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks,
              Matrix.of_apply, Sum.elim_inr, e, Equiv.coe_fn_symm_mk,
              cyclicDetAux, D_blk, Matrix.sub_apply, Matrix.one_apply, Fin.val_succ]
            have hiff_eq : ((i.succ, r) = (j.succ, c)) ↔ ((i, r) = (j, c)) := by
              simp [Prod.ext_iff, Fin.ext_iff]
            have hiff_lt : (i.val + 1 + 1 < k + 2) ↔ (i.val + 1 < k + 1) := by omega
            have hiff_s : (j.val + 1 = i.val + 1 + 1) ↔ (j.val = i.val + 1) := by omega
            have hne0 : ¬ (j.val + 1 = 0) := by omega
            simp only [hiff_eq, hiff_lt, hiff_s, hne0, ↓reduceIte]
      have hschur : D_blk - C_blk * B_blk = cyclicDetAux (k + 1) T (T • B) := by
        ext ⟨i, r⟩ ⟨j, c⟩
        have hCB : (C_blk * B_blk) (i, r) (j, c) =
            if i.val = k ∧ j.val = 0 then (T • B) r c else 0 := by
          rw [Matrix.mul_apply]
          simp only [C_blk, B_blk, Matrix.of_apply]
          by_cases hi : i.val = k
          · by_cases hj : j.val = 0
            · simp only [hi, hj, and_self, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
              rw [Finset.sum_eq_single c]
              · simp [mul_comm]
              · intro m _ hmc; simp [hmc]
              · intro hc; exact absurd (Finset.mem_univ c) hc
            · simp only [hi, hj, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          · simp only [hi, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        simp only [Matrix.sub_apply, hCB, D_blk, cyclicDetAux, Matrix.of_apply]
        by_cases hlt : i.val + 1 < k + 1
        · have hne : i.val ≠ k := by omega
          simp [hlt, hne]
        · have heq : i.val = k := by omega
          by_cases hj : j.val = 0
          · simp [heq, hj]
          · simp [heq, hj]
      rw [← Matrix.det_reindex_self e (cyclicDetAux (k + 2) T B), hreidx,
        Matrix.det_fromBlocks_one₁₁, hschur, det_cyclicDetAux (k + 1) T (T • B)]
      rw [smul_smul, ← pow_succ]
      have hexp : k + 1 - 1 + 1 = k + 2 - 1 := by omega
      rw [hexp]

/-! ### Track B — Seven Unconditional Pure-Mathlib Analytic & Algebraic Bridge Theorems -/

/-- **Theorem 1 — Lemma 2.1(i) (Local Euler Factor Holomorphy & Nonvanishing)**
(`lem:local-ind`, `manuscript.tex` L288–339): For any `M : Matrix (Fin n) (Fin n) ℂ` and `q > 1`
whose eigenvalues all satisfy `‖α‖ ≤ √q`, the local Euler factor
`s ↦ ((1 - q^{-s} M).det)⁻¹` is analytic and nonzero on `{s : ℂ | 1/2 < s.re}` (in particular
at `s = 1`). -/
theorem lem_local_euler_nonzero_at_one
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (q : ℝ) (hq : 1 < q)
    (hweil : ∀ α : ℂ, Polynomial.aeval α M.charpoly = 0 → ‖α‖ ≤ Real.sqrt q) :
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re →
      AnalyticAt ℂ (fun z : ℂ => ((1 - (q : ℂ) ^ (-z) • M).det)⁻¹) s ∧
      ((1 - (q : ℂ) ^ (-s) • M).det)⁻¹ ≠ 0) ∧
    AnalyticAt ℂ (fun z : ℂ => ((1 - (q : ℂ) ^ (-z) • M).det)⁻¹) 1 ∧
    ((1 - (q : ℂ) ^ (-1 : ℂ) • M).det)⁻¹ ≠ 0 := by
  have hq_pos : 0 < q := by linarith
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hdet_ne : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → (1 - (q : ℂ) ^ (-s) • M).det ≠ 0 := by
    intro s hs h0
    let w : ℂ := (q : ℂ) ^ s
    have hw_ne : w ≠ 0 := by
      dsimp only [w]
      rw [Complex.cpow_def_of_ne_zero hqC]
      exact Complex.exp_ne_zero _
    have hwinv : w * (q : ℂ) ^ (-s) = 1 := by
      dsimp only [w]
      rw [← Complex.cpow_add _ _ hqC, add_neg_cancel, Complex.cpow_zero]
    have hmat_eq : w • (1 - (q : ℂ) ^ (-s) • M) = w • (1 : Matrix (Fin n) (Fin n) ℂ) - M := by
      rw [smul_sub, smul_smul, hwinv, one_smul]
    have hchar0 : Polynomial.aeval w M.charpoly = 0 := by
      change Polynomial.eval w M.charpoly = 0
      rw [Matrix.eval_charpoly]
      have hdet_scale : (w • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det = 0 := by
        rw [← hmat_eq, Matrix.det_smul, Fintype.card_fin, h0, mul_zero]
      have hsc : Matrix.scalar (Fin n) w = w • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; simp [Matrix.scalar, Matrix.diagonal, Matrix.one_apply]
      rw [hsc]
      exact hdet_scale
    have hnorm_le : ‖w‖ ≤ Real.sqrt q := hweil w hchar0
    have hnorm_eq : ‖w‖ = q ^ s.re := Complex.norm_cpow_eq_rpow_re_of_pos hq_pos s
    rw [hnorm_eq, Real.sqrt_eq_rpow] at hnorm_le
    have hlt : q ^ (1 / 2 : ℝ) < q ^ s.re := Real.rpow_lt_rpow_of_exponent_lt hq hs
    linarith
  have hdet_ana : ∀ s : ℂ, AnalyticAt ℂ (fun z : ℂ => (1 - (q : ℂ) ^ (-z) • M).det) s := by
    intro s
    have hcpow : AnalyticAt ℂ (fun z : ℂ => (q : ℂ) ^ (-z)) s := by
      have h := (analyticAt_cpow_mul_const hq_pos (-1) s).1
      simpa [neg_one_mul] using h
    have hdet_eq : (fun z : ℂ => (1 - (q : ℂ) ^ (-z) • M).det) =
        fun z : ℂ => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - (q : ℂ) ^ (-z) * M (σ i) i) := by
      ext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
    rw [hdet_eq]
    have hsum_ana : ∀ {ι : Type} (S : Finset ι) (F : ι → ℂ → ℂ),
        (∀ i ∈ S, AnalyticAt ℂ (F i) s) → AnalyticAt ℂ (fun z => ∑ i ∈ S, F i z) s := by
      intro ι S F hF
      induction S using Finset.induction_on with
      | empty => simpa using (analyticAt_const (v := (0 : ℂ)))
      | @insert a S ha ih =>
        have hstep : (fun z => ∑ i ∈ insert a S, F i z) = fun z => F a z + ∑ i ∈ S, F i z := by
          ext z; exact Finset.sum_insert ha
        rw [hstep]
        exact (hF a (Finset.mem_insert_self a S)).add
          (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hprod_ana : ∀ {ι : Type} (S : Finset ι) (F : ι → ℂ → ℂ),
        (∀ i ∈ S, AnalyticAt ℂ (F i) s) → AnalyticAt ℂ (fun z => ∏ i ∈ S, F i z) s := by
      intro ι S F hF
      induction S using Finset.induction_on with
      | empty => simpa using (analyticAt_const (v := (1 : ℂ)))
      | @insert a S ha ih =>
        have hstep : (fun z => ∏ i ∈ insert a S, F i z) = fun z => F a z * ∏ i ∈ S, F i z := by
          ext z; exact Finset.prod_insert ha
        rw [hstep]
        exact (hF a (Finset.mem_insert_self a S)).mul
          (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
    refine hsum_ana Finset.univ
      (fun σ z => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - (q : ℂ) ^ (-z) * M (σ i) i))
      (fun σ _ => analyticAt_const.mul (hprod_ana Finset.univ
        (fun i z => (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i - (q : ℂ) ^ (-z) * M (σ i) i)
        (fun i _ => analyticAt_const.sub (hcpow.mul analyticAt_const))))
  have hall : ∀ s : ℂ, (1 / 2 : ℝ) < s.re →
      AnalyticAt ℂ (fun z : ℂ => ((1 - (q : ℂ) ^ (-z) • M).det)⁻¹) s ∧
      ((1 - (q : ℂ) ^ (-s) • M).det)⁻¹ ≠ 0 := by
    intro s hs
    have hne := hdet_ne s hs
    exact ⟨(hdet_ana s).inv hne, inv_ne_zero hne⟩
  have h1 := hall 1 (by norm_num)
  exact ⟨hall, h1.1, h1.2⟩

/-- **Theorem 2 — Lemma 2.1(ii) (Archimedean Gamma Factor & Place Counting)**
(`lem:local-ind`, `manuscript.tex` L293–360): `Γ_ℂ(s) = 2 (2π)^{-s} Γ(s)` is analytic and
nonvanishing on `{s : ℂ | 0 < s.re}`, and multiplying `Γ_ℂ(s)^{gd}` over real places and
`Γ_ℂ(s)^{2gd}` over complex places of any number field `F` yields `Γ_ℂ(s)^{g [F:ℚ] d}`. -/
theorem lem_archimedean_gamma_factor :
    (∀ s : ℂ, 0 < s.re → AnalyticAt ℂ gammaC s ∧ gammaC s ≠ 0) ∧
    (∀ (F : Type) [Field F] [NumberField F] (g d : ℕ) (s : ℂ),
      (∏ _ : {v : NumberField.InfinitePlace F // v.IsReal}, gammaC s ^ (g * d)) *
      (∏ _ : {v : NumberField.InfinitePlace F // v.IsComplex}, gammaC s ^ (2 * g * d)) =
        gammaC s ^ (g * Module.finrank ℚ F * d)) := by
  constructor
  · intro s hs
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hpow := analyticAt_cpow_mul_const h2pi_pos (-1) s
    have hpow_ana : AnalyticAt ℂ (fun z : ℂ => ((2 * Real.pi : ℝ) : ℂ) ^ (-z)) s := by
      simpa [neg_one_mul] using hpow.1
    have hpow_ne : ((2 * Real.pi : ℝ) : ℂ) ^ (-s) ≠ 0 := by
      simp
    have hgam_ana : AnalyticAt ℂ Complex.Gamma s := by
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hdiff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
        intro z hz
        refine (Complex.differentiableAt_Gamma z fun m hm => ?_).differentiableWithinAt
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hz_pos : 0 < z.re := hz
        linarith
      exact hdiff.analyticAt (hopen.mem_nhds hs)
    have hgam_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
    have hcast_eq : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    have hana : AnalyticAt ℂ gammaC s := by
      have heq : gammaC = fun z : ℂ => 2 * (((2 * Real.pi : ℝ) : ℂ) ^ (-z)) * Complex.Gamma z := by
        ext z; unfold gammaC; rw [hcast_eq]
      rw [heq]
      exact (analyticAt_const.mul hpow_ana).mul hgam_ana
    have hne : gammaC s ≠ 0 := by
      unfold gammaC
      rw [hcast_eq]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpow_ne) hgam_ne
    exact ⟨hana, hne⟩
  · intro F _ _ g d s
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
      ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have hrank :
        Fintype.card {v : NumberField.InfinitePlace F // v.IsReal} +
          2 * Fintype.card {v : NumberField.InfinitePlace F // v.IsComplex} =
        Module.finrank ℚ F :=
      NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
    rw [← hrank]
    ring

/-- **Theorem 3 — Lemma 2.1(iii) (Cyclic Block Return Determinant Identity)**
(`lem:local-ind`, `manuscript.tex` L361–374): For `f ≥ 1`, `A : Matrix (Fin n) (Fin n) ℂ`, and
`T : ℂ`, `(1 - T • cyclicBlockMatrix f A).det = (1 - T ^ f • A).det`. -/
theorem lem_local_artin_cyclic_det
    (f : ℕ) [NeZero f] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (T : ℂ) :
    (1 - T • cyclicBlockMatrix f A).det = (1 - T ^ f • A).det := by
  have hmat : 1 - T • cyclicBlockMatrix f A = cyclicDetAux f T (T • A) := by
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, cyclicBlockMatrix, cyclicDetAux,
      Matrix.of_apply]
    split_ifs <;> simp
  rw [hmat, det_cyclicDetAux f T (T • A), smul_smul, ← pow_succ]
  have hf : 1 ≤ f := Nat.pos_of_ne_zero (NeZero.ne f)
  have hexp : f - 1 + 1 = f := Nat.sub_add_cancel hf
  rw [hexp]

/-- **Theorem 4 — Lemma 2.2 (Functional Equation Order Symmetry)**
(`lem:cm-weil`, `manuscript.tex` L393–415): If `L` and `Ldual` are analytic at `s = 1` and
`Λ(s) = A^{s/2} Γ_ℂ(s)^N L(s)` satisfies `Λ(s) = ε Λ_dual(2 - s)` near `s = 1` with `A > 0` and
`ε ≠ 0`, then `analyticOrderAt L 1 = analyticOrderAt Ldual 1` (and when `L` is not identically
zero near `1`, `analyticOrderAt Ldual 1 ≠ ⊤` and
`analyticOrderNatAt L 1 = analyticOrderNatAt Ldual 1`). -/
theorem lem_cm_functional_eq_order_symm
    (L Ldual : ℂ → ℂ) (A : ℝ) (hA : 0 < A) (N : ℕ) (ε : ℂ) (hε : ε ≠ 0)
    (hL : AnalyticAt ℂ L 1) (hLdual : AnalyticAt ℂ Ldual 1)
    (hfe : ∀ᶠ s in nhds (1 : ℂ),
      (A : ℂ) ^ (s / 2) * gammaC s ^ N * L s =
        ε * ((A : ℂ) ^ ((2 - s) / 2) * gammaC (2 - s) ^ N * Ldual (2 - s))) :
    analyticOrderAt L 1 = analyticOrderAt Ldual 1 ∧
    (analyticOrderAt L 1 ≠ ⊤ →
      analyticOrderAt Ldual 1 ≠ ⊤ ∧ analyticOrderNatAt L 1 = analyticOrderNatAt Ldual 1) := by
  let W : ℂ → ℂ := fun s => (A : ℂ) ^ (s / 2) * gammaC s ^ N
  have hApow : AnalyticAt ℂ (fun s : ℂ => (A : ℂ) ^ (s / 2)) 1 ∧ (A : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 := by
    have h := analyticAt_cpow_mul_const hA ((2 : ℂ)⁻¹) 1
    have heq : (fun s : ℂ => (A : ℂ) ^ (s / 2)) = fun s : ℂ => (A : ℂ) ^ ((2 : ℂ)⁻¹ * s) := by
      ext s; rw [div_eq_inv_mul]
    rw [heq]
    exact ⟨h.1, by simpa [div_eq_inv_mul] using h.2⟩
  have hgam1 := lem_archimedean_gamma_factor.1 1 (by norm_num)
  have hW_ana : AnalyticAt ℂ W 1 := hApow.1.mul (hgam1.1.pow N)
  have hW_ne : W 1 ≠ 0 := mul_ne_zero hApow.2 (pow_ne_zero N hgam1.2)
  have hW_ord : analyticOrderAt W 1 = 0 := hW_ana.analyticOrderAt_eq_zero.mpr hW_ne
  have hLHS : analyticOrderAt (fun s => W s * L s) 1 = analyticOrderAt L 1 := by
    change analyticOrderAt (W * L) 1 = _
    rw [analyticOrderAt_mul hW_ana hL, hW_ord, zero_add]
  have hDual_ana : AnalyticAt ℂ (fun s => W s * Ldual s) 1 := hW_ana.mul hLdual
  have hDual_ord : analyticOrderAt (fun s => W s * Ldual s) 1 = analyticOrderAt Ldual 1 := by
    change analyticOrderAt (W * Ldual) 1 = _
    rw [analyticOrderAt_mul hW_ana hLdual, hW_ord, zero_add]
  let g : ℂ → ℂ := fun s => 2 - s
  have hg_ana : AnalyticAt ℂ g 1 := analyticAt_const.sub analyticAt_id
  have hg1 : g 1 = 1 := by norm_num [g]
  have hg_sub_ord : analyticOrderAt (fun s => g s - g 1) 1 = 1 := by
    have hsub : (fun s : ℂ => g s - g 1) = (fun _ : ℂ => (-1 : ℂ)) * (fun s : ℂ => s - 1) := by
      ext s; simp only [g, Pi.mul_apply]; ring
    have hlin_ana : AnalyticAt ℂ (fun s : ℂ => s - (1 : ℂ)) 1 :=
      analyticAt_id.sub analyticAt_const
    rw [hsub, analyticOrderAt_mul analyticAt_const hlin_ana,
      analyticAt_const.analyticOrderAt_eq_zero.mpr (by norm_num : (-1 : ℂ) ≠ 0), zero_add]
    have h1 : analyticOrderAt (fun s : ℂ => s - (1 : ℂ)) 1 = 1 := by
      have h := hlin_ana.analyticOrderAt_eq_natCast (n := 1)
      exact h.mpr ⟨fun _ => (1 : ℂ), analyticAt_const, one_ne_zero,
        Filter.Eventually.of_forall fun z => by simp⟩
    exact h1
  have hDual_g1 : AnalyticAt ℂ (fun s => W s * Ldual s) (g 1) := by
    rwa [hg1]
  have hcomp_ana : AnalyticAt ℂ (fun s => W (2 - s) * Ldual (2 - s)) 1 :=
    hDual_g1.comp hg_ana
  have hcomp_ord : analyticOrderAt (fun s => W (2 - s) * Ldual (2 - s)) 1 = analyticOrderAt Ldual 1 := by
    change analyticOrderAt ((fun s => W s * Ldual s) ∘ g) 1 = _
    rw [AnalyticAt.analyticOrderAt_comp hDual_g1 hg_ana, hg_sub_ord, hg1, hDual_ord, mul_one]
  have hRHS : analyticOrderAt (fun s => ε * (W (2 - s) * Ldual (2 - s))) 1 = analyticOrderAt Ldual 1 := by
    change analyticOrderAt ((fun _ : ℂ => ε) * (fun s => W (2 - s) * Ldual (2 - s))) 1 = _
    rw [analyticOrderAt_mul analyticAt_const hcomp_ana,
      analyticAt_const.analyticOrderAt_eq_zero.mpr hε, zero_add, hcomp_ord]
  have hord : analyticOrderAt L 1 = analyticOrderAt Ldual 1 := by
    rw [← hLHS, ← hRHS]
    exact analyticOrderAt_congr hfe
  refine ⟨hord, fun hfin => ?_⟩
  refine ⟨hord ▸ hfin, ?_⟩
  simp [analyticOrderNatAt, hord]

/-- **Theorem 5 — Proposition 3.1 (Gluing Analyticity & Nonvanishing Off `Re u = 1/2`)**
(`prop:rm-completion`, `manuscript.tex` L956–962): Given right-half-plane factorization `C = U * B`,
nonvanishing analytic `B` and `Cdual` on `Re u > 1/2`, functional equation `C u = ε u * Cdual (1 - u)`,
and critical-line analyticity `hcrit`, glue these to conclude `AnalyticOnNhd ℂ C Set.univ` and
`∀ u, u.re ≠ 1/2 → C u ≠ 0`. -/
theorem prop_rm_completion_analytic_quotient
    (B C Cdual ε : ℂ → ℂ)
    (hCB : ∃ U : ℂ → ℂ, ∀ u : ℂ, 0 < u.re → AnalyticAt ℂ U u ∧ U u ≠ 0 ∧ C u = U u * B u)
    (hB : ∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ B u ∧ B u ≠ 0)
    (hfe : ∀ u : ℂ, C u = ε u * Cdual (1 - u))
    (hε : ∀ u : ℂ, AnalyticAt ℂ ε u ∧ ε u ≠ 0)
    (hCdual : ∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ Cdual u ∧ Cdual u ≠ 0)
    (hcrit : ∀ u : ℂ, u.re = (1 / 2 : ℝ) → AnalyticAt ℂ C u) :
    AnalyticOnNhd ℂ C Set.univ ∧ ∀ u : ℂ, u.re ≠ (1 / 2 : ℝ) → C u ≠ 0 := by
  rcases hCB with ⟨U, hU⟩
  have hright : ∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ C u ∧ C u ≠ 0 := by
    intro u hu
    have hu0 : 0 < u.re := by linarith
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hprod_ana : AnalyticAt ℂ (fun z => U z * B z) u := (hU u hu0).1.mul (hB u hu).1
    have hev : (fun z => U z * B z) =ᶠ[nhds u] C := by
      filter_upwards [hopen.mem_nhds hu0] with z hz
      exact (hU z hz).2.2.symm
    exact ⟨hprod_ana.congr hev, by rw [(hU u hu0).2.2]; exact mul_ne_zero (hU u hu0).2.1 (hB u hu).2⟩
  have hleft : ∀ u : ℂ, u.re < (1 / 2 : ℝ) → AnalyticAt ℂ C u ∧ C u ≠ 0 := by
    intro u hu
    have h1u : (1 / 2 : ℝ) < (1 - u).re := by simp; linarith
    have hsub_ana : AnalyticAt ℂ (fun z : ℂ => (1 : ℂ) - z) u := analyticAt_const.sub analyticAt_id
    have hcomp_ana : AnalyticAt ℂ (fun z => ε z * Cdual (1 - z)) u :=
      (hε u).1.mul ((hCdual (1 - u) h1u).1.comp hsub_ana)
    have heq : C = fun z => ε z * Cdual (1 - z) := funext hfe
    rw [heq]
    exact ⟨hcomp_ana, mul_ne_zero (hε u).2 (hCdual (1 - u) h1u).2⟩
  refine ⟨fun u _ => ?_, fun u hne => ?_⟩
  · rcases lt_trichotomy u.re (1 / 2 : ℝ) with hlt | heq | hgt
    · exact (hleft u hlt).1
    · exact hcrit u heq
    · exact (hright u hgt).1
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hleft u hlt).2
    · exact (hright u hgt).2

/-- **Theorem 6 — Proposition 3.6 Step 4 (Explicit Gain Summation & Coupled-Sequence Limit Squeeze)**
(`prop:upper-rm`, `manuscript.tex` L1677–1709):
(i) Exact gain sum `2 * ∑_{j : Fin N} (j + 3) / N = N + 5`.
(ii) `A_λ = (λ/2)(exp(2/λ) - 1) → 1` as integer `λ → ∞`.
(iii) If for each positive integer `λ ≥ 1` there exists ONE coupled sequence `(N_n, p_n, err1_n, err2_n)`
with `N_n → ∞`, `p_n → ∞`, and vanishing remainders `err1_n → 0`, `err2_n → 0` (absorbing both
`O_λ(L_0^{-1/200})`, `O_λ(L_0^{-2/25})`, and the `o(1)` averaging remainder of TeX L1708) along
which `2 m exp(-m/λ) (1 + p_n⁻¹) - err1_n ≤ (1 + 5/N_n) (m A_λ + r (1 + p_n⁻¹)² + err2_n)`
eventually, then `m ≤ r`. -/
theorem prop_upper_rm_gain_squeeze :
    (∀ N : ℕ, 0 < N →
      2 * ∑ j : Fin N, (((j : ℕ) : ℝ) + 3) / (N : ℝ) = (N : ℝ) + 5) ∧
    Filter.Tendsto (fun lam : ℕ => ((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1))
      Filter.atTop (nhds 1) ∧
    (∀ (m r : ℝ), 0 ≤ m →
      (∀ lam : ℕ, 1 ≤ lam →
        ∃ (N_seq : ℕ → ℕ) (p_seq err1 err2 : ℕ → ℝ),
          Filter.Tendsto (fun n => (N_seq n : ℝ)) Filter.atTop Filter.atTop ∧
          Filter.Tendsto p_seq Filter.atTop Filter.atTop ∧
          Filter.Tendsto err1 Filter.atTop (nhds 0) ∧
          Filter.Tendsto err2 Filter.atTop (nhds 0) ∧
          ∀ᶠ n : ℕ in Filter.atTop,
            2 * m * Real.exp (-m / (lam : ℝ)) * (1 + (p_seq n)⁻¹) - err1 n ≤
              (1 + 5 / (N_seq n : ℝ)) *
                (m * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) +
                  r * (1 + (p_seq n)⁻¹) ^ 2 + err2 n)) →
      m ≤ r) := by
  have hA_lim : Filter.Tendsto (fun lam : ℕ => ((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1))
      Filter.atTop (nhds 1) := by
    have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have h2div : Filter.Tendsto (fun n : ℕ => 2 / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds.div_atTop Filter.tendsto_id).comp hcast
    have hexp_deriv : HasDerivAt Real.exp 1 0 := by
      simpa [Real.exp_zero] using Real.hasDerivAt_exp 0
    have hslope : Filter.Tendsto (fun u : ℝ => (Real.exp u - 1) / u)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have h := hexp_deriv.tendsto_slope_zero
      simpa [Real.exp_zero, smul_eq_mul, div_eq_inv_mul] using h
    have h2div_ne : Filter.Tendsto (fun n : ℕ => 2 / (n : ℝ)) Filter.atTop
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h2div, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact div_ne_zero two_ne_zero hn0
    refine (hslope.comp h2div_ne).congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp only [Function.comp_apply]
    field_simp [hn0]
  refine ⟨?_, hA_lim, ?_⟩
  · -- Part 1: 2 * ∑_{j=0}^{N-1} (j + 3) / N = N + 5
    intro N hN
    have hsum_nat : ∀ k : ℕ, 2 * ∑ j ∈ Finset.range k, (j + 3) = k * (k + 5) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hsum_real : 2 * ∑ j : Fin N, (((j : ℕ) : ℝ) + 3) = (N : ℝ) * ((N : ℝ) + 5) := by
      have h1 : ∑ j : Fin N, (((j : ℕ) : ℝ) + 3) = ((∑ j ∈ Finset.range N, (j + 3) : ℕ) : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ) + 3) N]
        push_cast
        rfl
      rw [h1]
      exact_mod_cast hsum_nat N
    rw [← Finset.sum_div, mul_div_assoc', hsum_real, mul_div_cancel_left₀ _ hN0]
  · -- Part 3: Coupled sequence limit n → ∞ at each integer lam ≥ 1, then lam → ∞
    intro m r hm hbound
    have hstep_lam : ∀ lam : ℕ, 1 ≤ lam →
        2 * m * Real.exp (-m / (lam : ℝ)) ≤
          m * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) + r := by
      intro lam hlam
      rcases hbound lam hlam with ⟨N_seq, p_seq, err1, err2, hN_top, hp_top, herr1, herr2, hev⟩
      have hN_lim : Filter.Tendsto (fun n : ℕ => 1 + 5 / (N_seq n : ℝ)) Filter.atTop (nhds 1) := by
        have h5 : Filter.Tendsto (fun n : ℕ => 5 / (N_seq n : ℝ)) Filter.atTop (nhds 0) :=
          (tendsto_const_nhds.div_atTop Filter.tendsto_id).comp hN_top
        have h : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + 5 / (N_seq n : ℝ)) Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add h5
        rwa [add_zero] at h
      have hp_inv : Filter.Tendsto (fun n : ℕ => 1 + (p_seq n)⁻¹) Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun n : ℕ => (p_seq n)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp hp_top
        have h : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + (p_seq n)⁻¹) Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add h0
        rwa [add_zero] at h
      have hL_seq : Filter.Tendsto
          (fun n : ℕ => 2 * m * Real.exp (-m / (lam : ℝ)) * (1 + (p_seq n)⁻¹) - err1 n)
          Filter.atTop (nhds (2 * m * Real.exp (-m / (lam : ℝ)) * 1 - 0)) :=
        (hp_inv.const_mul _).sub herr1
      have hinner : Filter.Tendsto
          (fun n : ℕ => m * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) +
            r * (1 + (p_seq n)⁻¹) ^ 2 + err2 n)
          Filter.atTop
          (nhds (m * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) + r * (1 : ℝ) ^ 2 + 0)) :=
        (tendsto_const_nhds.add ((hp_inv.pow 2).const_mul r)).add herr2
      have hR_seq := hN_lim.mul hinner
      have hle := le_of_tendsto_of_tendsto hL_seq hR_seq hev
      simpa using hle
    have _ := hm
    have hmdiv : Filter.Tendsto (fun lam : ℕ => -m / (lam : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds.div_atTop Filter.tendsto_id).comp tendsto_natCast_atTop_atTop
    have hLHS_lam : Filter.Tendsto (fun lam : ℕ => 2 * m * Real.exp (-m / (lam : ℝ)))
        Filter.atTop (nhds (2 * m)) := by
      have h := (Real.continuous_exp.tendsto 0).comp hmdiv
      simpa [Real.exp_zero] using h.const_mul (2 * m)
    have hRHS_lam : Filter.Tendsto
        (fun lam : ℕ => m * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) + r)
        Filter.atTop (nhds (m * 1 + r)) :=
      (hA_lim.const_mul m).add tendsto_const_nhds
    have hle := le_of_tendsto_of_tendsto hLHS_lam hRHS_lam
      (Filter.eventually_atTop.mpr ⟨1, fun lam hlam => hstep_lam lam hlam⟩)
    linarith

/-- **Theorem 7 — Proposition 6.4 (Relation-Bound Cofinal Width & Multiple Scaling Limit, Eq. (6.6))**
(`prop:rm-lower-bound`, `manuscript.tex` L3860–3895):
(i) Along ANY cofinal sequence of widths `M_seq : ℕ → ℝ` with `M_seq → +∞` (covering integer,
dyadic, or arbitrary unbounded widths) and `h_rel = 2 ⌊M_seq n / (4 C₀ a₂ V)⌋`, the width limit
yields `(1/2) a₂ normSq ≤ 4 s₀ C₀ a₂ R_* V + C`.
(ii) Applying (i) to arbitrary integral multiples `k ≥ 1` (scaling `normSq` and `V` by `k²` with
relation-independent `C`) and letting `k → ∞` eliminates `C` and yields Eq. (6.6):
`normSq ≤ 8 s₀ C₀ R_* V`. -/
theorem prop_lower_bound_relation_limit
    (s0 C0 : ℕ) (a2 R_star V normSq C : ℝ)
    (ha2 : 0 < a2) (hV : 0 < V) (hC0 : 0 < C0) (hnorm : 0 ≤ normSq) :
    ((∃ M_seq : ℕ → ℝ, Filter.Tendsto M_seq Filter.atTop Filter.atTop ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          -2 * (s0 : ℝ) * R_star * M_seq n ≤
            -(1 / 2 : ℝ) * a2 * (2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * V)⌋ : ℝ)) * normSq +
              C * (2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * V)⌋ : ℝ))) →
      (1 / 2 : ℝ) * a2 * normSq ≤ 4 * (s0 : ℝ) * (C0 : ℝ) * a2 * R_star * V + C) ∧
    ((∀ k : ℕ, 1 ≤ k →
        ∃ M_seq : ℕ → ℝ, Filter.Tendsto M_seq Filter.atTop Filter.atTop ∧
          ∀ᶠ n : ℕ in Filter.atTop,
            -2 * (s0 : ℝ) * R_star * M_seq n ≤
              -(1 / 2 : ℝ) * a2 *
                (2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ)) *
                ((k : ℝ) ^ 2 * normSq) +
                C * (2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ))) →
      normSq ≤ 8 * (s0 : ℝ) * (C0 : ℝ) * R_star * V) := by
  have _ := hnorm
  have hC0_pos : (0 : ℝ) < (C0 : ℝ) := by exact_mod_cast hC0
  have hwidth : ∀ (V' normSq' : ℝ), 0 < V' →
      (∃ M_seq : ℕ → ℝ, Filter.Tendsto M_seq Filter.atTop Filter.atTop ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          -2 * (s0 : ℝ) * R_star * M_seq n ≤
            -(1 / 2 : ℝ) * a2 * (2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * V')⌋ : ℝ)) * normSq' +
              C * (2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * V')⌋ : ℝ))) →
      (1 / 2 : ℝ) * a2 * normSq' ≤ 4 * (s0 : ℝ) * (C0 : ℝ) * a2 * R_star * V' + C := by
    intro V' normSq' hV' ⟨M_seq, hM_top, hM_ev⟩
    let K : ℝ := 4 * (C0 : ℝ) * a2 * V'
    have hK_pos : 0 < K := by positivity
    have hratio_real : Filter.Tendsto
        (fun M0 : ℝ => (2 * (⌊M0 / K⌋ : ℝ)) / M0) Filter.atTop (nhds (2 / K)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max 1 (2 / ε + 1), fun M0 hM0 => ?_⟩
      have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hM0)
      have hM0_big : 2 / ε < M0 := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hM0)
      have hfl_lo : M0 / K - 1 < (⌊M0 / K⌋ : ℝ) := Int.sub_one_lt_floor (M0 / K)
      have hfl_hi : (⌊M0 / K⌋ : ℝ) ≤ M0 / K := Int.floor_le (M0 / K)
      have hlo : 2 / K - 2 / M0 < (2 * (⌊M0 / K⌋ : ℝ)) / M0 := by
        have hmul : 2 * (M0 / K - 1) < 2 * (⌊M0 / K⌋ : ℝ) := by linarith
        have hdiv := div_lt_div_of_pos_right hmul hM0_pos
        have heq : 2 * (M0 / K - 1) / M0 = 2 / K - 2 / M0 := by
          field_simp [hM0_pos.ne', hK_pos.ne']
        rwa [heq] at hdiv
      have hhi : (2 * (⌊M0 / K⌋ : ℝ)) / M0 ≤ 2 / K := by
        have hmul : 2 * (⌊M0 / K⌋ : ℝ) ≤ 2 * (M0 / K) := by linarith
        have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hM0_pos)
        have heq : 2 * (M0 / K) / M0 = 2 / K := by field_simp [hM0_pos.ne', hK_pos.ne']
        rwa [heq] at hdiv
      have h2div : 2 / M0 < ε := by
        rw [div_lt_iff₀ hM0_pos]
        have := (div_lt_iff₀ hε).mp hM0_big
        linarith
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hratio : Filter.Tendsto
        (fun n : ℕ => (2 * (⌊M_seq n / K⌋ : ℝ)) / M_seq n) Filter.atTop (nhds (2 / K)) :=
      hratio_real.comp hM_top
    have hLHS_lim : Filter.Tendsto
        (fun n : ℕ => ((1 / 2 : ℝ) * a2 * normSq' - C) * ((2 * (⌊M_seq n / K⌋ : ℝ)) / M_seq n))
        Filter.atTop (nhds (((1 / 2 : ℝ) * a2 * normSq' - C) * (2 / K))) :=
      hratio.const_mul _
    have hpos_ev : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < M_seq n :=
      hM_top.eventually (Filter.eventually_gt_atTop 0)
    have hineq : ∀ᶠ n : ℕ in Filter.atTop,
        ((1 / 2 : ℝ) * a2 * normSq' - C) * ((2 * (⌊M_seq n / K⌋ : ℝ)) / M_seq n) ≤
          2 * (s0 : ℝ) * R_star := by
      filter_upwards [hM_ev, hpos_ev] with n hstep hM0_pos
      have hrearr : ((1 / 2 : ℝ) * a2 * normSq' - C) * (2 * (⌊M_seq n / K⌋ : ℝ)) ≤
          2 * (s0 : ℝ) * R_star * M_seq n := by
        dsimp only [K]
        linarith
      have hdiv := div_le_div_of_nonneg_right hrearr (le_of_lt hM0_pos)
      rw [mul_div_assoc, mul_div_cancel_right₀ _ hM0_pos.ne'] at hdiv
      exact hdiv
    have hlim := le_of_tendsto_of_tendsto hLHS_lim tendsto_const_nhds hineq
    have hmulK := mul_le_mul_of_nonneg_right hlim (le_of_lt hK_pos)
    have hsimp : ((1 / 2 : ℝ) * a2 * normSq' - C) * (2 / K) * K =
        2 * ((1 / 2 : ℝ) * a2 * normSq' - C) := by
      field_simp [hK_pos.ne']
    rw [hsimp] at hmulK
    dsimp only [K] at hmulK
    linarith
  refine ⟨hwidth V normSq hV, fun hmult => ?_⟩
  have hscaled : ∀ k : ℕ, 1 ≤ k →
      (1 / 2 : ℝ) * a2 * normSq ≤
        4 * (s0 : ℝ) * (C0 : ℝ) * a2 * R_star * V + C / ((k : ℝ) ^ 2) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by
      have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    have hwk := hwidth ((k : ℝ) ^ 2 * V) ((k : ℝ) ^ 2 * normSq) (mul_pos hk_pos hV) (hmult k hk)
    have hdiv := div_le_div_of_nonneg_right hwk (le_of_lt hk_pos)
    have hL : (1 / 2 : ℝ) * a2 * ((k : ℝ) ^ 2 * normSq) / (k : ℝ) ^ 2 =
        (1 / 2 : ℝ) * a2 * normSq := by field_simp [hk_pos.ne']
    have hR : (4 * (s0 : ℝ) * (C0 : ℝ) * a2 * R_star * ((k : ℝ) ^ 2 * V) + C) / (k : ℝ) ^ 2 =
        4 * (s0 : ℝ) * (C0 : ℝ) * a2 * R_star * V + C / (k : ℝ) ^ 2 := by
      field_simp [hk_pos.ne']
    rwa [hL, hR] at hdiv
  have hC_lim : Filter.Tendsto (fun k : ℕ => C / ((k : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hsq
  have hR_lim : Filter.Tendsto
      (fun k : ℕ => 4 * (s0 : ℝ) * (C0 : ℝ) * a2 * R_star * V + C / ((k : ℝ) ^ 2))
      Filter.atTop (nhds (4 * (s0 : ℝ) * (C0 : ℝ) * a2 * R_star * V)) := by
    simpa using tendsto_const_nhds.add hC_lim
  have hfinal := le_of_tendsto_of_tendsto tendsto_const_nhds hR_lim
    (Filter.eventually_atTop.mpr ⟨1, fun k hk => hscaled k hk⟩)
  have hmul2 : a2 * normSq ≤ a2 * (8 * (s0 : ℝ) * (C0 : ℝ) * R_star * V) := by linarith
  exact le_of_mul_le_mul_left hmul2 ha2

end BSDArtinCMRM.Proofs
