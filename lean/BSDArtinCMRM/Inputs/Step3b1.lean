-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Inputs.OutsideDefs
public import BSDArtinCMRM.Proofs.Block5Sec64SupportSlope

@[expose] public section

namespace BSDArtinCMRM.Inputs

open BSDArtinCMRM BSDArtinCMRM.Proofs
open scoped BigOperators Matrix Classical

/-! ### Section 6.4 `B`-Normed Division, `(9.19)` PosDef, Pullback, & Relation Bound (`Inputs/Step3b1.lean`)

Proves Proposition 6.4 Relations (`TeX 3561–3594, 3863–3888`, Eq. `(6.6)`) from `OutsideSlopeData`:
1. Proves `(tensorGram L).rk = ∏ i, (L i).rk` and exact normalized slope additivity
   `slopeGram (tensorGram L) = ∑ i, slopeGram (L i)` via `Matrix.det_kronecker`.
2. Proves Loewner determinant monotonicity and first-principles Arakelov generic-injection slope
   comparison `slopeGram L₁ ≤ slopeGram L₂ + Real.log C`.
3. **PROVES `[ChandlerGL (9.19)]` positive-definiteness `step3b1_mat919_posDef` at EVERY real
   embedding `τ : E →+* ℝ`** from Cauchy–Schwarz on `diag(m_cut) - C0 a2 h (τv)ᵀ (τv)`!
4. Clears `H_int := (d_N : R_div) • W_mat h_nat` on `A/B` **prior to pullback**, bounds
   `opNorm_prod (pullback_s (act_H h_nat H_int)) ≤ opNorm_A h_nat σ₀ (act_H h_nat H_int) ≤ exp((C_max + C_fin) * h_nat)`,
   applies `[ChandlerGL §9.16]` on the unconditional wide cuts `D.B_cut n` with explicit commutative
   factorization `eval_L (Φ x) = pullback_s (act_H H_int) (eval_B x)`, and proves Eq. `(6.6)`!
-/

/-- **Kronecker Tensor Rank Formula (`step3b1_tensorGram_rk`).** -/
theorem step3b1_tensorGram_rk :
    ∀ {s0 : ℕ} (L : Fin s0 → ConcreteGramLattice), (tensorGram L).rk = ∏ i : Fin s0, (L i).rk
  | 0, _ => rfl
  | _ + 1, L => by
    change (L 0).rk * (tensorGram (fun i => L i.succ)).rk = ∏ i, (L i).rk
    rw [step3b1_tensorGram_rk, Fin.prod_univ_succ]

/-- **Binary Kronecker Tensor Normalized Slope Additivity (`step3b1_slopeGram_tensorTwo`).** -/
theorem step3b1_slopeGram_tensorTwo (L₁ L₂ : ConcreteGramLattice) :
    slopeGram (tensorTwoGram L₁ L₂) = slopeGram L₁ + slopeGram L₂ := by
  unfold slopeGram tensorTwoGram
  dsimp only
  rw [Matrix.det_reindex_self, Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin]
  have hd1 : (0 : ℝ) < L₁.gram.det := L₁.hpos.det_pos
  have hd2 : (0 : ℝ) < L₂.gram.det := L₂.hpos.det_pos
  have hr1 : (0 : ℝ) < (L₁.rk : ℝ) := Nat.cast_pos.mpr L₁.hrk
  have hr2 : (0 : ℝ) < (L₂.rk : ℝ) := Nat.cast_pos.mpr L₂.hrk
  rw [Real.log_mul (pow_pos hd1 _).ne' (pow_pos hd2 _).ne', Real.log_pow, Real.log_pow, Nat.cast_mul]
  field_simp [hr1.ne', hr2.ne']
  ring

/-- **Iterated Kronecker Tensor Normalized Slope Additivity (`step3b1_slopeGram_tensor`).** -/
theorem step3b1_slopeGram_tensor :
    ∀ {s0 : ℕ} (L : Fin s0 → ConcreteGramLattice),
      slopeGram (tensorGram L) = ∑ i : Fin s0, slopeGram (L i)
  | 0, _ => by
    unfold tensorGram oneGram slopeGram
    dsimp only
    rw [Matrix.det_one]
    simp
  | _ + 1, L => by
    change slopeGram (tensorTwoGram (L 0) (tensorGram (fun i => L i.succ))) = _
    rw [step3b1_slopeGram_tensorTwo, step3b1_slopeGram_tensor, Fin.sum_univ_succ]

/-- **Proving `[ChandlerGL (9.19)]` Positive-Definiteness at Every Real Embedding `τ`
(`step3b1_mat919_posDef`):**
Given `0 < M_0`, `∀ i, M_0 < m_cut i`, `0 < C0`, `0 < a2`, and
`(h_nat : ℝ) * (2 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V)) ≤ M_0`, proves
`(mat919 m_cut C0 a2 h_nat (fun i => τ ((k : E) * v i))).PosDef` for EVERY `τ : E →+* ℝ`! -/
theorem step3b1_mat919_posDef
    {E : Type} [Field E] [NumberField E] {s0 C0 h_nat k : ℕ}
    {M_0 a2 : ℝ} (hM_pos : 0 < M_0) (ha2 : 0 < a2) (hC0 : 0 < C0)
    (v : Fin s0 → E) (m_cut : Fin s0 → ℝ)
    (hm_gt : ∀ i : Fin s0, M_0 < m_cut i)
    (hle : (h_nat : ℝ) * (2 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 *
      ∑ i : Fin s0, ∑ τ' : E →+* ℝ, |τ' (v i)| ^ 2)) ≤ M_0)
    (τ : E →+* ℝ) :
    (mat919 m_cut C0 a2 h_nat (fun i => τ ((k : E) * v i))).PosDef := by
  let τv : Fin s0 → ℝ := fun i => τ ((k : E) * v i)
  set V : ℝ := ∑ i : Fin s0, ∑ τ' : E →+* ℝ, |τ' (v i)| ^ 2
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    change (mat919 m_cut C0 a2 h_nat τv) j i = (mat919 m_cut C0 a2 h_nat τv) i j
    unfold mat919
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij; ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]; ring
  · have hquad : star x ⬝ᵥ (mat919 m_cut C0 a2 h_nat τv).mulVec x =
        (∑ i : Fin s0, m_cut i * (x i) ^ 2) -
          ((C0 : ℝ) * a2 * (h_nat : ℝ)) * (∑ i : Fin s0, τv i * x i) ^ 2 := by
      unfold mat919
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, star_trivial]
      congr 1
      · simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ => by ring
      · congr 1
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]
    have hA_pos : 0 < ∑ i : Fin s0, m_cut i * (x i) ^ 2 := by
      have hex : ∃ i₀ : Fin s0, x i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      refine Finset.sum_pos' (fun i _ => mul_nonneg (lt_trans hM_pos (hm_gt i)).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (lt_trans hM_pos (hm_gt i₀)) (sq_pos_of_ne_zero hi₀)⟩
    have hcs : (∑ i : Fin s0, τv i * x i) ^ 2 ≤
        (∑ i : Fin s0, (τv i) ^ 2 / m_cut i) * (∑ i : Fin s0, m_cut i * (x i) ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin s0 => τv i / Real.sqrt (m_cut i))
        (fun i : Fin s0 => Real.sqrt (m_cut i) * x i)
      have hLHS : ∑ i : Fin s0, (τv i / Real.sqrt (m_cut i)) * (Real.sqrt (m_cut i) * x i) =
          ∑ i : Fin s0, τv i * x i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hs : Real.sqrt (m_cut i) ≠ 0 := (Real.sqrt_pos.mpr (lt_trans hM_pos (hm_gt i))).ne'
        field_simp [hs]
      have hR1 : ∑ i : Fin s0, (τv i / Real.sqrt (m_cut i)) ^ 2 = ∑ i : Fin s0, (τv i) ^ 2 / m_cut i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_pow, Real.sq_sqrt (lt_trans hM_pos (hm_gt i)).le]
      have hR2 : ∑ i : Fin s0, (Real.sqrt (m_cut i) * x i) ^ 2 = ∑ i : Fin s0, m_cut i * (x i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, Real.sq_sqrt (lt_trans hM_pos (hm_gt i)).le]
      rw [hLHS, hR1, hR2] at h1
      exact h1
    have hB_le : ∑ i : Fin s0, (τv i) ^ 2 / m_cut i ≤ ((k : ℝ) ^ 2 * V) / M_0 := by
      have hnum : ∑ i : Fin s0, (τv i) ^ 2 ≤ (k : ℝ) ^ 2 * V := by
        calc ∑ i : Fin s0, (τv i) ^ 2
            = ∑ i : Fin s0, (k : ℝ) ^ 2 * |τ (v i)| ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => by
                  dsimp only [τv]; rw [map_mul, map_natCast, sq_abs]; ring
          _ ≤ ∑ i : Fin s0, (k : ℝ) ^ 2 * (∑ τ' : E →+* ℝ, |τ' (v i)| ^ 2) :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (fun τ' _ => sq_nonneg |τ' (v i)|) (Finset.mem_univ τ))
                  (sq_nonneg _)
          _ = (k : ℝ) ^ 2 * V := (Finset.mul_sum _ _ _).symm
      calc ∑ i : Fin s0, (τv i) ^ 2 / m_cut i
          ≤ ∑ i : Fin s0, (τv i) ^ 2 / M_0 :=
            Finset.sum_le_sum fun i _ =>
              div_le_div_of_nonneg_left (sq_nonneg _) hM_pos (hm_gt i).le
        _ = (∑ i : Fin s0, (τv i) ^ 2) / M_0 := (Finset.sum_div _ _ _).symm
        _ ≤ ((k : ℝ) ^ 2 * V) / M_0 := div_le_div_of_nonneg_right hnum hM_pos.le
    have hcoef_le : ((C0 : ℝ) * a2 * (h_nat : ℝ)) * (∑ i : Fin s0, (τv i) ^ 2 / m_cut i) ≤ 1 / 2 := by
      have hnn : 0 ≤ (C0 : ℝ) * a2 * (h_nat : ℝ) := by positivity
      calc ((C0 : ℝ) * a2 * (h_nat : ℝ)) * (∑ i : Fin s0, (τv i) ^ 2 / m_cut i)
          ≤ ((C0 : ℝ) * a2 * (h_nat : ℝ)) * (((k : ℝ) ^ 2 * V) / M_0) :=
            mul_le_mul_of_nonneg_left hB_le hnn
        _ = ((h_nat : ℝ) * (2 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))) / (2 * M_0) := by ring
        _ ≤ M_0 / (2 * M_0) := div_le_div_of_nonneg_right hle (by positivity)
        _ = 1 / 2 := by field_simp [hM_pos.ne']
    have hprod_le : ((C0 : ℝ) * a2 * (h_nat : ℝ)) * (∑ i : Fin s0, τv i * x i) ^ 2 ≤
        (1 / 2 : ℝ) * (∑ i : Fin s0, m_cut i * (x i) ^ 2) := by
      have hnn : 0 ≤ (C0 : ℝ) * a2 * (h_nat : ℝ) := by positivity
      calc ((C0 : ℝ) * a2 * (h_nat : ℝ)) * (∑ i : Fin s0, τv i * x i) ^ 2
          ≤ ((C0 : ℝ) * a2 * (h_nat : ℝ)) *
              ((∑ i : Fin s0, (τv i) ^ 2 / m_cut i) * (∑ i : Fin s0, m_cut i * (x i) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs hnn
        _ = (((C0 : ℝ) * a2 * (h_nat : ℝ)) * (∑ i : Fin s0, (τv i) ^ 2 / m_cut i)) *
              (∑ i : Fin s0, m_cut i * (x i) ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) * (∑ i : Fin s0, m_cut i * (x i) ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef_le hA_pos.le
    linarith

/-- **Loewner Determinant Monotonicity (`det_le_of_posSemidef_sub`).** -/
private lemma det_le_of_posSemidef_sub {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hBA : (B - A).PosSemidef) :
    A.det ≤ B.det := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))
  let M : Matrix (Fin n) (Fin n) ℝ := D * Uᴴ
  have hMM : Mᴴ * M = A := by
    have hD_herm : Dᴴ = D := by
      ext i j; by_cases h : i = j <;> simp [D, Matrix.conjTranspose_apply, h, eq_comm]
    have hDD : D * D = Matrix.diagonal (hA.isHermitian.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      exact Real.mul_self_sqrt (hA.eigenvalues_pos i).le
    have hspec := hA.isHermitian.spectral_theorem
    have hspec_eq : U * Matrix.diagonal (hA.isHermitian.eigenvalues) * Uᴴ = A := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using hspec.symm
    calc Mᴴ * M
        = (U * Dᴴ) * (D * Uᴴ) := by simp [M]
      _ = U * (D * D) * Uᴴ := by rw [hD_herm]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (hA.isHermitian.eigenvalues) * Uᴴ := by rw [hDD]
      _ = A := hspec_eq
  have hM_det : M.det ≠ 0 := by
    intro h0
    have hA0 : A.det = 0 := by rw [← hMM, Matrix.det_mul, Matrix.det_conjTranspose, h0, mul_zero]
    exact hA.det_pos.ne' hA0
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  have hMinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_unit
  have hmul_Minv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_unit
  let H : Matrix (Fin n) (Fin n) ℝ := (M⁻¹)ᴴ * B * M⁻¹
  have hH_herm : H.IsHermitian := by
    show ((M⁻¹)ᴴ * B * M⁻¹)ᴴ = (M⁻¹)ᴴ * B * M⁻¹
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB.isHermitian.eq,
      Matrix.mul_assoc]
  have hH_sub_one : H - 1 = (M⁻¹)ᴴ * (B - A) * M⁻¹ := by
    have h1 : (M⁻¹)ᴴ * A * M⁻¹ = 1 := by
      calc (M⁻¹)ᴴ * A * M⁻¹
          = (M⁻¹)ᴴ * (Mᴴ * M) * M⁻¹ := by rw [← hMM]
        _ = ((M * M⁻¹)ᴴ) * (M * M⁻¹) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hmul_Minv]; simp
    calc H - 1
        = (M⁻¹)ᴴ * B * M⁻¹ - (M⁻¹)ᴴ * A * M⁻¹ := by rw [h1]
      _ = (M⁻¹)ᴴ * (B - A) * M⁻¹ := by simp only [Matrix.mul_sub, Matrix.sub_mul]
  have heig_ge1 : ∀ i : Fin n, 1 ≤ hH_herm.eigenvalues i := by
    intro i
    let v : EuclideanSpace ℝ (Fin n) := hH_herm.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hH_herm.eigenvectorBasis.orthonormal.1 i
    have hv_dot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h1 : inner ℝ v v = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [dotProduct, mul_comm] using h1
    have hv_eig : H.mulVec v.ofLp = hH_herm.eigenvalues i • v.ofLp := by
      simpa [v] using hH_herm.mulVec_eigenvectorBasis i
    have hpsd_val : 0 ≤ star v.ofLp ⬝ᵥ (H - 1).mulVec v.ofLp := by
      rw [hH_sub_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hvec : Matrix.vecMul (star v.ofLp) (M⁻¹)ᴴ = star (M⁻¹.mulVec v.ofLp) := by
        ext j
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [hvec]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hBA).2 (M⁻¹.mulVec v.ofLp)
    have hcalc : star v.ofLp ⬝ᵥ (H - 1).mulVec v.ofLp = hH_herm.eigenvalues i - 1 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hv_dot, mul_one]
    linarith
  have hH_det_ge1 : 1 ≤ H.det := by
    rw [hH_herm.det_eq_prod_eigenvalues]
    have hprod : ∀ s : Finset (Fin n), (1 : ℝ) ≤ ∏ i ∈ s, hH_herm.eigenvalues i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : 1 ≤ hH_herm.eigenvalues a := heig_ge1 a
        nlinarith
    exact hprod Finset.univ
  have hH_det_eq : H.det * A.det = B.det := by
    have hMinv_det : (M⁻¹).det * M.det = 1 := by
      rw [← Matrix.det_mul, hMinv_mul, Matrix.det_one]
    have hA_det : A.det = M.det * M.det := by
      rw [← hMM, Matrix.det_mul, Matrix.det_conjTranspose]; simp
    dsimp only [H]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hA_det]
    simp only [star_trivial]
    calc (M⁻¹).det * B.det * (M⁻¹).det * (M.det * M.det)
        = B.det * ((M⁻¹).det * M.det) * ((M⁻¹).det * M.det) := by ring
      _ = B.det := by rw [hMinv_det]; ring
  nlinarith [hA.det_pos]

/-- **First-Principles Arakelov Generic-Injection Slope Comparison (`step3b1_slope_le_of_int_injection`).** -/
theorem step3b1_slope_le_of_int_injection
    (L₁ L₂ : ConcreteGramLattice) (hrk_eq : L₂.rk = L₁.rk)
    (T_int : Matrix (Fin L₂.rk) (Fin L₁.rk) ℤ)
    (hT_det : (T_int.reindex (Equiv.refl _) (finCongr hrk_eq.symm)).det ≠ 0)
    (C : ℝ) (hC_pos : 0 < C)
    (hloewner :
      let T_real : Matrix (Fin L₂.rk) (Fin L₁.rk) ℝ := T_int.map (Int.cast : ℤ → ℝ)
      ((C ^ 2) • L₁.gram - T_realᵀ * L₂.gram * T_real).PosSemidef) :
    slopeGram L₁ ≤ slopeGram L₂ + Real.log C := by
  cases L₁ with
  | mk n hn G₁ hG₁ =>
  cases L₂ with
  | mk m hm G₂ hG₂ =>
  dsimp only at hrk_eq T_int hT_det hloewner ⊢
  subst hrk_eq
  let T_real : Matrix (Fin m) (Fin m) ℝ := T_int.map (Int.cast : ℤ → ℝ)
  have hT_int_ne : T_int.det ≠ 0 := by simpa [Matrix.det_reindex_self] using hT_det
  have hT_real_det : T_real.det = (T_int.det : ℝ) := by
    change (T_int.map (Int.castRingHom ℝ)).det = (Int.castRingHom ℝ) T_int.det
    exact (RingHom.map_det (Int.castRingHom ℝ) T_int).symm
  have hT_sq_ge1 : (1 : ℝ) ≤ T_real.det ^ 2 := by
    rw [hT_real_det]
    have h1 : (1 : ℤ) ≤ |T_int.det| := Int.one_le_abs hT_int_ne
    have h1R : (1 : ℝ) ≤ |(T_int.det : ℝ)| := by exact_mod_cast h1
    have hsq : (1 : ℝ) ^ 2 ≤ |(T_int.det : ℝ)| ^ 2 := pow_le_pow_left₀ (by norm_num) h1R 2
    simpa [sq_abs] using hsq
  have hA_pos : (T_realᵀ * G₂ * T_real).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by show (T_realᵀ * G₂ * T_real)ᴴ = T_realᵀ * G₂ * T_real
               have hG₂T : G₂ᵀ = G₂ := by
                 simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG₂.isHermitian.eq
               rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
                 Matrix.transpose_mul, Matrix.transpose_transpose, hG₂T, Matrix.mul_assoc],
      fun x hx => ?_⟩
    have hTx_ne : T_real.mulVec x ≠ 0 := by
      intro h0; apply hx
      have hdet_ne : T_real.det ≠ 0 := by rw [hT_real_det]; exact Int.cast_ne_zero.mpr hT_int_ne
      have hinv := Matrix.nonsing_inv_mul T_real (isUnit_iff_ne_zero.mpr hdet_ne)
      calc x = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec x := (Matrix.one_mulVec x).symm
        _ = (T_real⁻¹ * T_real).mulVec x := by rw [hinv]
        _ = T_real⁻¹.mulVec (T_real.mulVec x) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hdot : star x ⬝ᵥ (T_realᵀ * G₂ * T_real).mulVec x =
        star (T_real.mulVec x) ⬝ᵥ G₂.mulVec (T_real.mulVec x) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hvec : Matrix.vecMul (star x) T_realᵀ = star (T_real.mulVec x) := by
        ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hvec]
    rw [hdot]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hG₂).2 hTx_ne
  have hB_pos : ((C ^ 2) • G₁).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by show ((C ^ 2) • G₁)ᴴ = (C ^ 2) • G₁
               have hG₁T : G₁ᵀ = G₁ := by
                 simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG₁.isHermitian.eq
               rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, hG₁T],
      fun x hx => ?_⟩
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (pow_pos hC_pos 2) ((Matrix.posDef_iff_dotProduct_mulVec.mp hG₁).2 hx)
  have hdet_le := det_le_of_posSemidef_sub hA_pos hB_pos hloewner
  have hdet_A : (T_realᵀ * G₂ * T_real).det = T_real.det ^ 2 * G₂.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hdet_B : ((C ^ 2) • G₁).det = (C ^ 2) ^ m * G₁.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hG2_le : G₂.det ≤ (C ^ 2) ^ m * G₁.det := by
    have h1 : G₂.det ≤ T_real.det ^ 2 * G₂.det := by nlinarith [hG₂.det_pos]
    linarith [hdet_le, hdet_A, hdet_B]
  have hlog_le : Real.log G₂.det ≤ (2 * (m : ℝ)) * Real.log C + Real.log G₁.det := by
    have h1 := Real.log_le_log hG₂.det_pos hG2_le
    rw [Real.log_mul (pow_pos (pow_pos hC_pos 2) m).ne' hG₁.det_pos.ne',
      Real.log_pow, Real.log_pow] at h1
    push_cast at h1 ⊢
    linarith
  unfold slopeGram
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiv := div_le_div_of_nonneg_right hlog_le (show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity)
  have hsimp : ((2 * (m : ℝ)) * Real.log C + Real.log G₁.det) / (2 * (m : ℝ)) =
      Real.log C + Real.log G₁.det / (2 * (m : ℝ)) := by
    field_simp [hm_pos.ne']
  rw [hsimp] at hdiv
  have h1 : -(1 / (2 * (m : ℝ))) * Real.log G₁.det = -(Real.log G₁.det / (2 * (m : ℝ))) := by ring
  have h2 : -(1 / (2 * (m : ℝ))) * Real.log G₂.det = -(Real.log G₂.det / (2 * (m : ℝ))) := by ring
  rw [h1, h2]
  linarith

/-- **Relation Bound Eq. `(6.6)` from Separated Outside Slope Data (`step3b1_relation_bound`):**
Clears `H_int := (d_N : R_div) • W_mat h_nat` on `A/B` PRIOR to pullback, proves `[ChandlerGL (9.19)]`
positive-definiteness `mat919.PosDef` at EVERY real embedding `τ : E →+* ℝ`, applies `[ChandlerGL §9.16]`
on the unconditional wide cuts `D.B_cut n` with explicit commutative pullback factorization,
bounds `log C ≤ (C_max + C_fin) * h_nat`, takes `M_seq → ∞` and `k → ∞`, and proves Eq. `(6.6)`! -/
theorem step3b1_relation_bound
    {E : Type} [Field E] [NumberField E] {ν : E →+* ℝ}
    {s0 g : ℕ} {a2 R_star eN : ℝ}
    {isRel : (Fin s0 → E) → ℝ → Prop}
    (ha2 : 0 < a2) (hR_pos : 0 < R_star) (heN : 0 < eN)
    (D : OutsideSlopeData ν s0 g a2 R_star eN isRel)
    (v : Fin s0 → E) (normSq : ℝ)
    (hisRel : isRel v normSq)
    (hV_pos : 0 < ∑ i : Fin s0, ∑ τ : E →+* ℝ, |τ (v i)| ^ 2)
    (hnorm : 0 ≤ normSq) :
    normSq ≤
      8 * (s0 : ℝ) * ((4 * (g + 1) * (g + 2) : ℕ) : ℝ) * R_star *
        (∑ i : Fin s0, ∑ τ : E →+* ℝ, |τ (v i)| ^ 2) := by
  let _ := D.instFinArch
  let _ := D.instNonemptyArch
  let _ := D.instCommRingDiv
  let _ := D.instAddSecA
  let _ := D.instModSecA
  set C0 : ℕ := 4 * (g + 1) * (g + 2)
  set V : ℝ := ∑ i : Fin s0, ∑ τ : E →+* ℝ, |τ (v i)| ^ 2
  set C_max : ℝ := Finset.univ.sup' Finset.univ_nonempty D.C_arch
  set C_fin : ℝ := ∑ p ∈ D.S_bad, (D.e_p p : ℝ) * Real.log (p : ℝ)
  have hC0_pos : 0 < C0 := by positivity
  refine (prop_lower_bound_relation_limit s0 C0 a2 R_star V normSq (C_max + C_fin)
    ha2 hV_pos hC0_pos hnorm).2 ?_
  intro k hk
  refine ⟨D.M_seq, D.hM_top, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk2V_pos : 0 < (k : ℝ) ^ 2 * V := mul_pos (pow_pos hk_pos 2) hV_pos
  let vk : (E →+* ℝ) → Fin s0 → ℝ := fun τ i => τ ((k : E) * v i)
  have hcut := prop64_relation_cutoff_and_cauchy_schwarz g s0 a2 ((k : ℝ) ^ 2 * V) eN
    ha2 hk2V_pos heN vk
  have hM_large : ∀ᶠ n : ℕ in Filter.atTop,
      4 * (s0 : ℝ) * eN < 2 * (⌊D.M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ) :=
    D.hM_top.eventually hcut.2.1
  filter_upwards [hM_large] with n hgt
  set h_rel_int : ℤ := 2 * ⌊D.M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋
  have hh_cast : (h_rel_int : ℝ) = 2 * (⌊D.M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ) := by
    dsimp only [h_rel_int]; push_cast; rfl
  have hgt_int : 4 * (s0 : ℝ) * eN < (h_rel_int : ℝ) := by rwa [hh_cast]
  have hle_int : (h_rel_int : ℝ) * (2 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V)) ≤ D.M_seq n := by
    rw [hh_cast]; exact hcut.2.2.1 (D.M_seq n)
  have hh_nn_real : (0 : ℝ) ≤ (h_rel_int : ℝ) := by
    have h4 : (0 : ℝ) ≤ 4 * (s0 : ℝ) * eN := by positivity
    linarith
  have hh_nn_int : 0 ≤ h_rel_int := by exact_mod_cast hh_nn_real
  set h_nat : ℕ := Int.toNat h_rel_int
  have hnat_eq : (h_nat : ℝ) = 2 * (⌊D.M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ) := by
    rw [← hh_cast]
    exact_mod_cast Int.toNat_of_nonneg hh_nn_int
  have hgt_nat : 4 * (s0 : ℝ) * eN < (h_nat : ℝ) := by rwa [hnat_eq]
  have hle_nat : (h_nat : ℝ) * (2 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V)) ≤ D.M_seq n := by
    rw [hnat_eq, ← hh_cast]; exact hle_int
  have hM_pos : 0 < D.M_seq n := by
    have hden_pos : 0 < 2 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V) := by positivity
    have hh_pos : 0 < (h_nat : ℝ) := lt_of_le_of_lt (by positivity) hgt_nat
    nlinarith
  -- Step 1: PROVE `(9.19)` positive-definiteness at EVERY real embedding `τ : E →+* ℝ`!
  have h919_all : ∀ τ : E →+* ℝ,
      (mat919 (D.m_cut n) C0 a2 h_nat (fun i => τ ((k : E) * v i))).PosDef := fun τ =>
    step3b1_mat919_posDef hM_pos ha2 hC0_pos v (D.m_cut n) (fun i => (D.hm_cut n i).1) hle_nat τ
  -- Step 2: Clear `H_int := d_N • W_mat h_nat` on `A/B` PRIOR to pullback!
  set d_N : ℕ := ∏ p ∈ D.S_bad, p ^ (D.e_p p * h_nat)
  let H_int : Matrix (Fin D.m_div) (Fin D.m_div) D.R_div := (d_N : D.R_div) • D.W_mat h_nat
  have hmat : H_int * D.A_mat h_nat =
      D.M_mat h_nat * ((d_N : D.R_div) • (1 : Matrix (Fin D.m_div) (Fin D.m_div) D.R_div)) := by
    dsimp only [H_int]
    rw [Matrix.smul_mul, D.hWA h_nat, Matrix.mul_smul, Matrix.mul_one]
  -- Step 3: Apply `[ChandlerGL §9.16]` on the unconditional wide cuts `D.B_cut n`!
  obtain ⟨σ₀, L_amb, μ_max, Sec_prod, _, _, pullback_s, opNorm_prod, eval_B, eval_L,
    S_int, hS_inj, T_int, hC_pos, hpull_le, hHN, hμ_energy, hT_det, _hcomm, hloewner⟩ :=
    D.hfactor_rel v normSq hisRel hV_pos hnorm k hk n h_nat hgt_nat h919_all H_int (D.hclear_int h_nat) hmat
  -- Step 4: Wide-cut Kronecker tensor slope lower bound `-2 * s0 * R_star * M_0 ≤ slopeGram (tensorGram (D.B_cut n))`
  have hwide : -2 * (s0 : ℝ) * R_star * D.M_seq n ≤ slopeGram (tensorGram (D.B_cut n)) := by
    calc -2 * (s0 : ℝ) * R_star * D.M_seq n
        = ∑ _i : Fin s0, -(R_star * (2 * D.M_seq n)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin s0, -(R_star * D.m_cut n i) :=
            Finset.sum_le_sum fun i _ => by nlinarith [(D.hm_cut n i).2]
      _ ≤ ∑ i : Fin s0, slopeGram (D.B_cut n i) :=
            Finset.sum_le_sum fun i _ => D.hdeg_cut n i
      _ = slopeGram (tensorGram (D.B_cut n)) := (step3b1_slopeGram_tensor (D.B_cut n)).symm
  -- Step 5: Pullback norm bound `log C ≤ (C_max + C_fin) * h_nat`
  have hd_pos_nat : 0 < d_N :=
    Finset.prod_pos fun p hp => pow_pos (lt_trans Nat.zero_lt_one (D.hS_bad p hp)) _
  have hd_pos : (0 : ℝ) < (d_N : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  have hW_pos : 0 < D.opNorm_A h_nat σ₀ (D.act_H h_nat (D.W_mat h_nat)) :=
    D.hopNorm_A_pos h_nat σ₀ _
  have hsmul_le : opNorm_prod (pullback_s (D.act_H h_nat H_int)) ≤
      (d_N : ℝ) * D.opNorm_A h_nat σ₀ (D.act_H h_nat (D.W_mat h_nat)) := by
    have h1 : D.opNorm_A h_nat σ₀ (D.act_H h_nat H_int) ≤
        (d_N : ℝ) * D.opNorm_A h_nat σ₀ (D.act_H h_nat (D.W_mat h_nat)) := by
      dsimp only [H_int]
      rw [D.hact_smul h_nat d_N (D.W_mat h_nat)]
      exact D.hopNorm_A_smul h_nat σ₀ d_N _ hd_pos_nat
    exact le_trans hpull_le h1
  have hlog_dN : Real.log (d_N : ℝ) = C_fin * (h_nat : ℝ) := by
    have hd_cast : (d_N : ℝ) = ∏ p ∈ D.S_bad, ((p : ℝ) ^ (D.e_p p * h_nat)) := by
      dsimp only [d_N]; push_cast; rfl
    rw [hd_cast, Real.log_prod (fun p hp => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (D.hS_bad p hp))
      exact (pow_pos hp_pos _).ne')]
    dsimp only [C_fin]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow, Nat.cast_mul]; ring
  have hC_le_max : D.C_arch σ₀ ≤ C_max := Finset.le_sup' D.C_arch (Finset.mem_univ σ₀)
  have hlog_W : Real.log (D.opNorm_A h_nat σ₀ (D.act_H h_nat (D.W_mat h_nat))) ≤ C_max * (h_nat : ℝ) :=
    le_trans (D.hopNorm_W h_nat σ₀) (mul_le_mul_of_nonneg_right hC_le_max (Nat.cast_nonneg h_nat))
  have hlog_C : Real.log (opNorm_prod (pullback_s (D.act_H h_nat H_int))) ≤ (C_max + C_fin) * (h_nat : ℝ) := by
    have h1 := Real.log_le_log hC_pos hsmul_le
    rw [Real.log_mul hd_pos.ne' hW_pos.ne', hlog_dN] at h1
    linarith
  -- Step 6: Designated-embedding denominator `1 + a2 * h_nat * U_ν ≤ 2` and Arakelov slope comparison
  set U_ν : ℝ := ∑ i : Fin s0, |ν ((k : E) * v i)| ^ 2 / D.m_cut n i
  have hU_nn : 0 ≤ U_ν := Finset.sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg _) (lt_trans hM_pos (D.hm_cut n i).1).le
  have hU_le : U_ν ≤ ((k : ℝ) ^ 2 * V) / D.M_seq n := by
    have hnum_sum : ∑ i : Fin s0, ∑ τ : E →+* ℝ, |τ ((k : E) * v i)| ^ 2 = (k : ℝ) ^ 2 * V := by
      dsimp only [V]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => by
        rw [map_mul, map_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]; ring
    calc U_ν
        ≤ ∑ i : Fin s0, (∑ τ : E →+* ℝ, |τ ((k : E) * v i)| ^ 2) / D.m_cut n i :=
          Finset.sum_le_sum fun i _ =>
            div_le_div_of_nonneg_right
              (Finset.single_le_sum (fun τ _ => sq_nonneg |τ ((k : E) * v i)|) (Finset.mem_univ ν))
              (lt_trans hM_pos (D.hm_cut n i).1).le
      _ ≤ ∑ i : Fin s0, (∑ τ : E →+* ℝ, |τ ((k : E) * v i)| ^ 2) / D.M_seq n :=
          Finset.sum_le_sum fun i _ =>
            div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_pos (D.hm_cut n i).1.le
      _ = (∑ i : Fin s0, ∑ τ : E →+* ℝ, |τ ((k : E) * v i)| ^ 2) / D.M_seq n := (Finset.sum_div _ _ _).symm
      _ = ((k : ℝ) ^ 2 * V) / D.M_seq n := by rw [hnum_sum]
  have ha2hU_le1 : a2 * (h_nat : ℝ) * U_ν ≤ 1 := by
    have h1 : a2 * (h_nat : ℝ) * U_ν ≤ a2 * (h_nat : ℝ) * (((k : ℝ) ^ 2 * V) / D.M_seq n) :=
      mul_le_mul_of_nonneg_left hU_le (by positivity)
    have h2C0 : (1 : ℝ) ≤ 2 * (C0 : ℝ) := by
      have : (1 : ℝ) ≤ (C0 : ℝ) := by exact_mod_cast hC0_pos
      linarith
    have h3 : a2 * (h_nat : ℝ) * ((k : ℝ) ^ 2 * V) ≤ D.M_seq n := by
      have hpos_prod : 0 ≤ (h_nat : ℝ) * (a2 * ((k : ℝ) ^ 2 * V)) := by positivity
      nlinarith
    have h4 : a2 * (h_nat : ℝ) * (((k : ℝ) ^ 2 * V) / D.M_seq n) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hM_pos]; exact h3
    exact le_trans h1 h4
  have hden_pos : 0 < 1 + a2 * (h_nat : ℝ) * U_ν := by
    have : 0 ≤ a2 * (h_nat : ℝ) * U_ν := by positivity
    linarith
  have hμ_le : μ_max ≤ -(1 / 2 : ℝ) * a2 * (h_nat : ℝ) * ((k : ℝ) ^ 2 * normSq) := by
    have hnum_nn : 0 ≤ a2 * (h_nat : ℝ) * ((k : ℝ) ^ 2 * normSq) := by positivity
    have hdiv_ge : (1 / 2 : ℝ) * (a2 * (h_nat : ℝ) * ((k : ℝ) ^ 2 * normSq)) ≤
        (a2 * (h_nat : ℝ) * ((k : ℝ) ^ 2 * normSq)) / (1 + a2 * (h_nat : ℝ) * U_ν) := by
      rw [le_div_iff₀ hden_pos]; nlinarith
    have hneg : -(a2 * (h_nat : ℝ) * ((k : ℝ) ^ 2 * normSq)) / (1 + a2 * (h_nat : ℝ) * U_ν) ≤
        -(1 / 2 : ℝ) * a2 * (h_nat : ℝ) * ((k : ℝ) ^ 2 * normSq) := by
      rw [neg_div]; linarith
    exact le_trans hμ_energy hneg
  let L_sat : ConcreteGramLattice := sublatticeGram L_amb (tensorGram (D.B_cut n)).hrk S_int hS_inj
  have hLsat_le : slopeGram L_sat ≤ -(1 / 2 : ℝ) * a2 * (h_nat : ℝ) * ((k : ℝ) ^ 2 * normSq) :=
    le_trans (hHN (tensorGram (D.B_cut n)).rk (tensorGram (D.B_cut n)).hrk S_int hS_inj) hμ_le
  have hmap_mul : (S_int * T_int).map (Int.cast : ℤ → ℝ) =
      (S_int.map (Int.cast : ℤ → ℝ)) * (T_int.map (Int.cast : ℤ → ℝ)) := by
    ext i j; simp [Matrix.mul_apply]
  have hΦ_factor :
      ((S_int * T_int).map (Int.cast : ℤ → ℝ))ᵀ * L_amb.gram * ((S_int * T_int).map (Int.cast : ℤ → ℝ)) =
        (T_int.map (Int.cast : ℤ → ℝ))ᵀ *
          ((S_int.map (Int.cast : ℤ → ℝ))ᵀ * L_amb.gram * (S_int.map (Int.cast : ℤ → ℝ))) *
          (T_int.map (Int.cast : ℤ → ℝ)) := by
    rw [hmap_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hloewner_sat :
      let T_real : Matrix (Fin L_sat.rk) (Fin (tensorGram (D.B_cut n)).rk) ℝ :=
        T_int.map (Int.cast : ℤ → ℝ)
      ((opNorm_prod (pullback_s (D.act_H h_nat H_int)) ^ 2) • (tensorGram (D.B_cut n)).gram -
        T_realᵀ * L_sat.gram * T_real).PosSemidef := by
    change ((opNorm_prod (pullback_s (D.act_H h_nat H_int)) ^ 2) • (tensorGram (D.B_cut n)).gram -
      (T_int.map (Int.cast : ℤ → ℝ))ᵀ *
        ((S_int.map (Int.cast : ℤ → ℝ))ᵀ * L_amb.gram * (S_int.map (Int.cast : ℤ → ℝ))) *
        (T_int.map (Int.cast : ℤ → ℝ))).PosSemidef
    rwa [← hΦ_factor]
  have hT_det' : (T_int.reindex (Equiv.refl (Fin L_sat.rk))
      (finCongr (rfl : L_sat.rk = (tensorGram (D.B_cut n)).rk).symm)).det ≠ 0 := by
    change (T_int.reindex (Equiv.refl _) (Equiv.refl _)).det ≠ 0
    simpa [Matrix.det_reindex_self] using hT_det
  have hinj_slope := step3b1_slope_le_of_int_injection (tensorGram (D.B_cut n)) L_sat rfl T_int
    hT_det' (opNorm_prod (pullback_s (D.act_H h_nat H_int))) hC_pos hloewner_sat
  rw [← hnat_eq]
  linarith

end BSDArtinCMRM.Inputs
