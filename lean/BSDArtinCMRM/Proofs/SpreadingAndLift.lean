-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import Mathlib.Algebra.Quaternion
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Matrix

/-! ### Section 4 (`Lemmas 4.2, 4.4, 4.7`): Complex-Conjugation Lift, Spreading, & Joint Real Multipliers

Pure-Mathlib formalization closing out the remaining three numbered lemmas of **Section 4**:
1. **Lemma 4.2 (`sc:lift`, `TeX 1959–2007`) — Complex-Conjugation Lift & CM Trace Polarization:**
   - `lem_cm_trace_alternating_conj_flip`: for a CM field `M / K` (`(2 : K) ≠ 0`) with involution
     `conjM : M ≃ₐ[K] M` (`conjM² = id`) and purely imaginary `δ` (`conjM δ = -δ`), the trace form
     `ω(x, y) := Tr_{M/K}(δ · x · conjM y)` is alternating (`ω(y, x) = -ω(x, y)`, `ω(x, x) = 0`)
     and reverses sign under conjugation: `ω(conjM x, conjM y) = -ω(x, y)`.
   - `lem_quaternion_jS1_square_neg_one`: in `ℍ[ℝ]`, every `q = j · z` with `z ∈ S¹ ⊂ ℂ ⊂ ℍ`
     satisfies `q² = -1` and `q · w · q⁻¹ = conj w` for every `w ∈ ℂ ⊂ ℍ`.
2. **Lemma 4.4 (`sc:spread`, `TeX 2271–2378`) — Spreading, Schur Factorization, & Telescoping:**
   - `lem_spread_isometry_schur_det`: exact Schur-complement block determinant factorization for
     both rectangular isometries `U_0ᵀ U_0 = I` (with lower-right block `I + U_0 (C - I) U_0ᵀ`,
     `TeX 2277`) and square orthogonal `U_0` (with lower-right block `U_0 C U_0ᵀ`), yielding
     `det C · det(D - B' C⁻¹ B'ᵀ)`.
   - `lem_spread_resolvent_deriv`: exact resolvent derivative
     `HasDerivAt (fun t => (I + t • K_0)⁻¹) (-(G_s⁻¹ * K_0 * G_s⁻¹)) s` and spread covariance
     derivative `HasDerivAt (fun t => D_0 - t • (A * G_t⁻¹ * Aᵀ)) (-(A * G_s⁻¹ * G_s⁻¹ * Aᵀ)) s`
     (`P_s = -D_j'(s) = A_j G_s^{-2} A_jᵀ`, `TeX 2343–2350`).
   - `lem_spread_log_det_deriv_and_telescope`: Jacobi derivative of `det(I + t • K_0)` and
     `log det(I + t • K_0)` at `0` (`tr K_0`) and at any invertible `G_s` (`tr(K_0 G_s⁻¹)`),
     the power-law derivative of `b! u^b V_D` (`TeX 2317`), and the finite telescoping bound
     `|W k 0 - W 0 1| ≤ ∑ j, err j` (`TeX 2368–2372`).
3. **Lemma 4.7 (`sc:joint`, `TeX 2777–2795`) — Real Multiplier Circle-Translate Realization:**
   - `lem_joint_real_multiplier_cosine`: for any real multiplier `c : ℝ`, constructs `n ≥ 1` and
     `θ : ℝ` with `2 n cos θ = c` and `n • (exp(i θ) + exp(-i θ)) = (c : ℂ)`.
-/

/-! ### Part 1: Lemma 4.2 (`sc:lift`, `TeX 1959–2007`) -/

/-- **Lemma 4.2 CM Trace Polarization & Conjugation Sign Flip (`sc:lift`, `TeX 1978–1987`):**
Let `M / K` be a field extension with `(2 : K) ≠ 0`, `conjM : M ≃ₐ[K] M` a `K`-algebra
involution (`conjM (conjM x) = x`), and `δ : M` purely imaginary (`conjM δ = -δ`). Then
`ω(x, y) := Algebra.trace K M (δ * x * conjM y)` is skew-symmetric (`ω(y, x) = -ω(x, y)`),
alternating (`ω(x, x) = 0`), and flips sign under `conjM`: `ω(conjM x, conjM y) = -ω(x, y)`. -/
theorem lem_cm_trace_alternating_conj_flip
    {K M : Type*} [Field K] [Field M] [Algebra K M] (h2 : (2 : K) ≠ 0)
    (conjM : M ≃ₐ[K] M) (hinv : ∀ x : M, conjM (conjM x) = x)
    (δ : M) (hδ : conjM δ = -δ) :
    let ω : M → M → K := fun x y => Algebra.trace K M (δ * x * conjM y)
    (∀ x y : M, ω y x = -ω x y) ∧
    (∀ x : M, ω x x = 0) ∧
    (∀ x y : M, ω (conjM x) (conjM y) = -ω x y) := by
  intro ω
  have htr_conj : ∀ z : M, Algebra.trace K M (conjM z) = Algebra.trace K M z := by
    intro z
    have hconj_lm :
        conjM.toLinearEquiv.conj (Algebra.lmul K M z) = Algebra.lmul K M (conjM z) := by
      ext x
      change conjM (z * conjM.symm x) = conjM z * x
      rw [map_mul, conjM.apply_symm_apply]
    have htr := LinearMap.trace_conj' (Algebra.lmul K M z) conjM.toLinearEquiv
    rw [hconj_lm] at htr
    exact htr
  have hskew : ∀ x y : M, ω y x = -ω x y := by
    intro x y
    calc ω y x
        = Algebra.trace K M (δ * y * conjM x) := rfl
      _ = Algebra.trace K M (conjM (δ * y * conjM x)) := (htr_conj _).symm
      _ = Algebra.trace K M (-(δ * x * conjM y)) := by
          congr 1
          simp only [map_mul, hδ, hinv]
          ring
      _ = -Algebra.trace K M (δ * x * conjM y) := map_neg _ _
      _ = -ω x y := rfl
  have halt : ∀ x : M, ω x x = 0 := by
    intro x
    have h := hskew x x
    have h2x : (2 : K) * ω x x = 0 := by
      calc (2 : K) * ω x x = ω x x + ω x x := two_mul _
        _ = ω x x + (-ω x x) := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2x).resolve_left h2
  have hflip : ∀ x y : M, ω (conjM x) (conjM y) = -ω x y := by
    intro x y
    calc ω (conjM x) (conjM y)
        = Algebra.trace K M (δ * conjM x * conjM (conjM y)) := rfl
      _ = Algebra.trace K M (conjM (δ * conjM x * conjM (conjM y))) := (htr_conj _).symm
      _ = Algebra.trace K M (-(δ * x * conjM y)) := by
          congr 1
          simp only [map_mul, hδ, hinv]
          ring
      _ = -ω x y := map_neg _ _
  exact ⟨hskew, halt, hflip⟩

/-- **Lemma 4.2 Quaternion `j · S¹` Involution & Conjugation (`sc:lift`, `TeX 1995–2007`):**
In `ℍ[ℝ]`, let `z = a + b i` lie on the marked unit circle `S¹` (`a² + b² = 1`) and put
`q = j · z`. Then `q² = -1` (hence `q⁻¹ = -q`), and conjugation by `q` sends every
`w = u + v i ∈ ℂ ⊂ ℍ[ℝ]` to its complex conjugate `u - v i` (inverting the marked circle `S¹`). -/
theorem lem_quaternion_jS1_square_neg_one (a b u v : ℝ) (hunit : a ^ 2 + b ^ 2 = 1) :
    let j : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    let z : Quaternion ℝ := ⟨a, b, 0, 0⟩
    let q : Quaternion ℝ := j * z
    let w : Quaternion ℝ := ⟨u, v, 0, 0⟩
    let wbar : Quaternion ℝ := ⟨u, -v, 0, 0⟩
    q * q = -1 ∧ q⁻¹ = -q ∧ q * w * q⁻¹ = wbar := by
  intro j z q w wbar
  have hq_eq : q = ⟨0, 0, a, -b⟩ := by
    ext <;> simp [q, j, z]
  have hsq : q * q = -1 := by
    rw [hq_eq]
    ext <;> simp <;> nlinarith
  have hnorm : Quaternion.normSq q = 1 := by
    rw [hq_eq]
    simp [Quaternion.normSq_def']
    nlinarith
  have hinv : q⁻¹ = -q := by
    rw [Quaternion.inv_def, hnorm, inv_one, one_smul, hq_eq]
    ext <;> simp
  have hconj : q * w * q⁻¹ = wbar := by
    rw [hinv, hq_eq]
    ext
    · simp [w, wbar]; linear_combination u * hunit
    · simp [w, wbar]; linear_combination -v * hunit
    · simp [w, wbar]
    · simp [w, wbar]
  exact ⟨hsq, hinv, hconj⟩

/-! ### Part 2: Lemma 4.4 (`sc:spread`, `TeX 2271–2378`) -/

/-- **Lemma 4.4 Isometric Column & Orthogonal Pivot Schur-Complement Determinant (`sc:spread`, `TeX 2271–2282`):**
1. For any rectangular isometry `U_0 : Matrix (Fin n) (Fin r) ℝ` (`U_0ᵀ * U_0 = 1`) and invertible
   pivot `C : Matrix (Fin r) (Fin r) ℝ` (`IsUnit C.det`), setting `S = 1 + U_0 * (C - 1) * U_0ᵀ`:
   - `S` is invertible with exact inverse `1 + U_0 * (C⁻¹ - 1) * U_0ᵀ` and `det S = det C`;
   - `Matrix.det (Matrix.fromBlocks D (B' * U_0ᵀ) (U_0 * B'ᵀ) S) = det C * det (D - B' * C⁻¹ * B'ᵀ)`.
2. In particular, for any square orthogonal `U_0 : Matrix (Fin r) (Fin r) ℝ`
   (`U_0ᵀ * U_0 = 1`, `U_0 * U_0ᵀ = 1`),
   `Matrix.det (Matrix.fromBlocks D (B' * U_0ᵀ) (U_0 * B'ᵀ) (U_0 * C * U_0ᵀ)) = det C * det (D - B' * C⁻¹ * B'ᵀ)`. -/
theorem lem_spread_isometry_schur_det
    {m n r : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (B' : Matrix (Fin m) (Fin r) ℝ)
    (C : Matrix (Fin r) (Fin r) ℝ) (hC : IsUnit C.det)
    (U0 : Matrix (Fin n) (Fin r) ℝ) (hU : U0ᵀ * U0 = 1) :
    let S : Matrix (Fin n) (Fin n) ℝ := 1 + U0 * (C - 1) * U0ᵀ
    let Sinv : Matrix (Fin n) (Fin n) ℝ := 1 + U0 * (C⁻¹ - 1) * U0ᵀ
    S * Sinv = 1 ∧ Sinv * S = 1 ∧ S.det = C.det ∧
    (Matrix.fromBlocks D (B' * U0ᵀ) (U0 * B'ᵀ) S).det =
      C.det * (D - B' * C⁻¹ * B'ᵀ).det ∧
    (∀ (Q : Matrix (Fin r) (Fin r) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 →
      (Matrix.fromBlocks D (B' * Qᵀ) (Q * B'ᵀ) (Q * C * Qᵀ)).det =
        C.det * (D - B' * C⁻¹ * B'ᵀ).det) := by
  intro S Sinv
  have hCCi : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC
  have hCiC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC
  have hmid1 : (C - 1) * (C⁻¹ - 1) = 1 - C - C⁻¹ + 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hCCi]
    abel
  have hmid2 : (C⁻¹ - 1) * (C - 1) = 1 - C⁻¹ - C + 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hCiC]
    abel
  have hSSi : S * Sinv = 1 := by
    have hmul :
        (U0 * (C - 1) * U0ᵀ) * (U0 * (C⁻¹ - 1) * U0ᵀ) =
          U0 * ((C - 1) * (C⁻¹ - 1)) * U0ᵀ := by
      calc (U0 * (C - 1) * U0ᵀ) * (U0 * (C⁻¹ - 1) * U0ᵀ)
          = U0 * (C - 1) * (U0ᵀ * U0) * (C⁻¹ - 1) * U0ᵀ := by simp [Matrix.mul_assoc]
        _ = U0 * ((C - 1) * (C⁻¹ - 1)) * U0ᵀ := by rw [hU]; simp [Matrix.mul_assoc]
    have h0 : (C - 1) + (C⁻¹ - 1) + (C - 1) * (C⁻¹ - 1) = 0 := by
      rw [hmid1]; abel
    calc S * Sinv
        = 1 + U0 * (C - 1) * U0ᵀ + U0 * (C⁻¹ - 1) * U0ᵀ +
            (U0 * (C - 1) * U0ᵀ) * (U0 * (C⁻¹ - 1) * U0ᵀ) := by
            simp only [S, Sinv, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
            abel
      _ = 1 + (U0 * (C - 1) * U0ᵀ + U0 * (C⁻¹ - 1) * U0ᵀ +
            U0 * ((C - 1) * (C⁻¹ - 1)) * U0ᵀ) := by rw [hmul]; abel
      _ = 1 + U0 * ((C - 1) + (C⁻¹ - 1) + (C - 1) * (C⁻¹ - 1)) * U0ᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul]
      _ = 1 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hSiS : Sinv * S = 1 := by
    have hmul :
        (U0 * (C⁻¹ - 1) * U0ᵀ) * (U0 * (C - 1) * U0ᵀ) =
          U0 * ((C⁻¹ - 1) * (C - 1)) * U0ᵀ := by
      calc (U0 * (C⁻¹ - 1) * U0ᵀ) * (U0 * (C - 1) * U0ᵀ)
          = U0 * (C⁻¹ - 1) * (U0ᵀ * U0) * (C - 1) * U0ᵀ := by simp [Matrix.mul_assoc]
        _ = U0 * ((C⁻¹ - 1) * (C - 1)) * U0ᵀ := by rw [hU]; simp [Matrix.mul_assoc]
    have h0 : (C⁻¹ - 1) + (C - 1) + (C⁻¹ - 1) * (C - 1) = 0 := by
      rw [hmid2]; abel
    calc Sinv * S
        = 1 + U0 * (C⁻¹ - 1) * U0ᵀ + U0 * (C - 1) * U0ᵀ +
            (U0 * (C⁻¹ - 1) * U0ᵀ) * (U0 * (C - 1) * U0ᵀ) := by
            simp only [S, Sinv, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
            abel
      _ = 1 + (U0 * (C⁻¹ - 1) * U0ᵀ + U0 * (C - 1) * U0ᵀ +
            U0 * ((C⁻¹ - 1) * (C - 1)) * U0ᵀ) := by rw [hmul]; abel
      _ = 1 + U0 * ((C⁻¹ - 1) + (C - 1) + (C⁻¹ - 1) * (C - 1)) * U0ᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul]
      _ = 1 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hdetS : S.det = C.det := by
    calc S.det = (1 + (U0 * (C - 1)) * U0ᵀ).det := rfl
      _ = (1 + U0ᵀ * (U0 * (C - 1))).det := Matrix.det_one_add_mul_comm _ _
      _ = (1 + (U0ᵀ * U0) * (C - 1)).det := by rw [Matrix.mul_assoc]
      _ = C.det := by rw [hU, Matrix.one_mul, add_sub_cancel]
  have hS_unit : IsUnit S.det := hdetS ▸ hC
  have hS_inv_eq : S⁻¹ = Sinv := by
    calc S⁻¹ = S⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = S⁻¹ * (S * Sinv) := by rw [hSSi]
      _ = (S⁻¹ * S) * Sinv := (Matrix.mul_assoc _ _ _).symm
      _ = Sinv := by rw [Matrix.nonsing_inv_mul S hS_unit, Matrix.one_mul]
  have hU_Sinv_U : U0ᵀ * S⁻¹ * U0 = C⁻¹ := by
    rw [hS_inv_eq]
    calc U0ᵀ * (1 + U0 * (C⁻¹ - 1) * U0ᵀ) * U0
        = U0ᵀ * U0 + (U0ᵀ * U0) * (C⁻¹ - 1) * (U0ᵀ * U0) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 + (C⁻¹ - 1) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
      _ = C⁻¹ := add_sub_cancel _ _
  have hschur :
      (Matrix.fromBlocks D (B' * U0ᵀ) (U0 * B'ᵀ) S).det =
        C.det * (D - B' * C⁻¹ * B'ᵀ).det := by
    have : Invertible S := Matrix.invertibleOfIsUnitDet S hS_unit
    rw [Matrix.det_fromBlocks₂₂ D (B' * U0ᵀ) (U0 * B'ᵀ) S]
    have hinv_of : ⅟S = S⁻¹ := Matrix.invOf_eq_nonsing_inv S
    rw [hinv_of, hdetS]
    have hcomp : B' * U0ᵀ * S⁻¹ * (U0 * B'ᵀ) = B' * C⁻¹ * B'ᵀ := by
      calc B' * U0ᵀ * S⁻¹ * (U0 * B'ᵀ)
          = B' * (U0ᵀ * S⁻¹ * U0) * B'ᵀ := by simp [Matrix.mul_assoc]
        _ = B' * C⁻¹ * B'ᵀ := by rw [hU_Sinv_U]
    rw [hcomp]
  refine ⟨hSSi, hSiS, hdetS, hschur, ?_⟩
  intro Q hQtQ hQQt
  have hQ_eq : 1 + Q * (C - 1) * Qᵀ = Q * C * Qᵀ := by
    calc 1 + Q * (C - 1) * Qᵀ
        = 1 + Q * C * Qᵀ - Q * Qᵀ := by noncomm_ring
      _ = Q * C * Qᵀ := by rw [hQQt]; abel
  have hQ_det : (Q * C * Qᵀ).det = C.det := by
    rw [← hQ_eq]
    calc (1 + (Q * (C - 1)) * Qᵀ).det
        = (1 + Qᵀ * (Q * (C - 1))).det := Matrix.det_one_add_mul_comm _ _
      _ = (1 + (Qᵀ * Q) * (C - 1)).det := by rw [Matrix.mul_assoc]
      _ = C.det := by rw [hQtQ, Matrix.one_mul, add_sub_cancel]
  have hQ_unit : IsUnit (Q * C * Qᵀ).det := hQ_det ▸ hC
  have : Invertible (Q * C * Qᵀ) := Matrix.invertibleOfIsUnitDet _ hQ_unit
  have hQ_inv : (Q * C * Qᵀ)⁻¹ = Q * C⁻¹ * Qᵀ := by
    have hmul : (Q * C * Qᵀ) * (Q * C⁻¹ * Qᵀ) = 1 := by
      calc (Q * C * Qᵀ) * (Q * C⁻¹ * Qᵀ)
          = Q * C * (Qᵀ * Q) * C⁻¹ * Qᵀ := by simp [Matrix.mul_assoc]
        _ = Q * (C * C⁻¹) * Qᵀ := by rw [hQtQ]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hCCi, Matrix.mul_one, hQQt]
    calc (Q * C * Qᵀ)⁻¹
        = (Q * C * Qᵀ)⁻¹ * ((Q * C * Qᵀ) * (Q * C⁻¹ * Qᵀ)) := by rw [hmul, Matrix.mul_one]
      _ = ((Q * C * Qᵀ)⁻¹ * (Q * C * Qᵀ)) * (Q * C⁻¹ * Qᵀ) := (Matrix.mul_assoc _ _ _).symm
      _ = Q * C⁻¹ * Qᵀ := by rw [Matrix.nonsing_inv_mul _ hQ_unit, Matrix.one_mul]
  rw [Matrix.det_fromBlocks₂₂ D (B' * Qᵀ) (Q * B'ᵀ) (Q * C * Qᵀ),
    Matrix.invOf_eq_nonsing_inv, hQ_inv, hQ_det]
  have hcomp : B' * Qᵀ * (Q * C⁻¹ * Qᵀ) * (Q * B'ᵀ) = B' * C⁻¹ * B'ᵀ := by
    calc B' * Qᵀ * (Q * C⁻¹ * Qᵀ) * (Q * B'ᵀ)
        = B' * (Qᵀ * Q) * C⁻¹ * (Qᵀ * Q) * B'ᵀ := by simp [Matrix.mul_assoc]
      _ = B' * C⁻¹ * B'ᵀ := by rw [hQtQ, Matrix.mul_one, Matrix.mul_one]
  rw [hcomp]

/-- Entrywise continuity of `t ↦ (1 + t • K0).det`. -/
private lemma continuous_det_one_add_smul {r : ℕ} (K0 : Matrix (Fin r) (Fin r) ℝ) :
    Continuous (fun t : ℝ => (1 + t • K0).det) := by
  simp only [Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ => ?_
  refine Continuous.const_smul ?_ _
  refine continuous_finsetProd _ fun i _ => ?_
  exact continuous_const.add (continuous_id.mul continuous_const)

/-- Entrywise continuity of `t ↦ (1 + t • K0).adjugate i j`. -/
private lemma continuous_adjugate_one_add_smul {r : ℕ} (K0 : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin r) :
    Continuous (fun t : ℝ => (1 + t • K0).adjugate i j) := by
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ => ?_
  refine Continuous.const_smul ?_ _
  refine continuous_finsetProd _ fun k _ => ?_
  by_cases hk : σ k = j
  · simp [Matrix.updateRow_apply, hk]
    exact continuous_const
  · simp [Matrix.updateRow_apply, hk]
    exact continuous_const.add (continuous_id.mul continuous_const)

/-- Entrywise continuity of `t ↦ (1 + t • K0)⁻¹ i j` at any `s` where `1 + s • K0` is invertible. -/
private lemma continuousAt_inv_one_add_smul_entry {r : ℕ} (K0 : Matrix (Fin r) (Fin r) ℝ) (s : ℝ)
    (hs : IsUnit (1 + s • K0).det) (i j : Fin r) :
    ContinuousAt (fun t : ℝ => (1 + t • K0)⁻¹ i j) s := by
  have hdet_ne : (1 + s • K0).det ≠ 0 := hs.ne_zero
  have hinv_eq :
      (fun t : ℝ => (1 + t • K0)⁻¹ i j) =
        fun t : ℝ => ((1 + t • K0).det)⁻¹ * (1 + t • K0).adjugate i j := by
    ext t
    simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact ((continuous_det_one_add_smul K0).continuousAt.inv₀ hdet_ne).mul
    (continuous_adjugate_one_add_smul K0 i j).continuousAt

/-- **Lemma 4.4 Resolvent & Spread Covariance Derivative (`sc:spread`, `TeX 2343–2350`):**
For `G_s = 1 + s • K_0` with `IsUnit G_s.det`:
1. `HasDerivAt (fun t => (1 + t • K_0)⁻¹) (-(G_s⁻¹ * K_0 * G_s⁻¹)) s`;
2. `HasDerivAt (fun t => D_0 - t • (A * (1 + t • K_0)⁻¹ * Aᵀ)) (-(A * G_s⁻¹ * G_s⁻¹ * Aᵀ)) s`,
   proving `P_s = -D_j'(s) = A_j G_s^{-2} A_jᵀ`. -/
theorem lem_spread_resolvent_deriv
    {m r : ℕ} (K0 : Matrix (Fin r) (Fin r) ℝ)
    (D0 : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin r) ℝ)
    (s : ℝ) (hs : IsUnit (1 + s • K0).det) :
    let Gs : Matrix (Fin r) (Fin r) ℝ := 1 + s • K0
    HasDerivAt (fun t : ℝ => (1 + t • K0)⁻¹) (-(Gs⁻¹ * K0 * Gs⁻¹)) s ∧
    HasDerivAt (fun t : ℝ => D0 - t • (A * (1 + t • K0)⁻¹ * Aᵀ))
      (-(A * Gs⁻¹ * Gs⁻¹ * Aᵀ)) s := by
  intro Gs
  have hdet_ne : Gs.det ≠ 0 := hs.ne_zero
  have hev_ne : ∀ᶠ t in nhds s, (1 + t • K0).det ≠ 0 :=
    (continuous_det_one_add_smul K0).continuousAt.eventually_ne hdet_ne
  have hGs_mul : Gs * Gs⁻¹ = 1 := Matrix.mul_nonsing_inv Gs hs
  have hderiv_inv_entry : ∀ i j : Fin r,
      HasDerivAt (fun t : ℝ => (1 + t • K0)⁻¹ i j) ((-(Gs⁻¹ * K0 * Gs⁻¹)) i j) s := by
    intro i j
    rw [hasDerivAt_iff_tendsto_slope]
    have hev_slope :
        ∀ᶠ t in nhdsWithin s {s}ᶜ,
          slope (fun u : ℝ => (1 + u • K0)⁻¹ i j) s t =
            (-((1 + t • K0)⁻¹ * K0 * Gs⁻¹)) i j := by
      have hev_w : ∀ᶠ t in nhdsWithin s {s}ᶜ, (1 + t • K0).det ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds hev_ne
      filter_upwards [hev_w, self_mem_nhdsWithin] with t ht_det ht_ne
      have ht_sub : t - s ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht_ne)
      have ht_unit : IsUnit (1 + t • K0).det := isUnit_iff_ne_zero.mpr ht_det
      have hGt_inv : (1 + t • K0)⁻¹ * (1 + t • K0) = 1 := Matrix.nonsing_inv_mul _ ht_unit
      have hdiff : (1 + t • K0)⁻¹ - Gs⁻¹ = -((t - s) • ((1 + t • K0)⁻¹ * K0 * Gs⁻¹)) := by
        have hstep :
            (1 + t • K0)⁻¹ - Gs⁻¹ =
              (1 + t • K0)⁻¹ * (Gs - (1 + t • K0)) * Gs⁻¹ := by
          calc (1 + t • K0)⁻¹ - Gs⁻¹
              = (1 + t • K0)⁻¹ * 1 - 1 * Gs⁻¹ := by rw [Matrix.mul_one, Matrix.one_mul]
            _ = (1 + t • K0)⁻¹ * (Gs * Gs⁻¹) - ((1 + t • K0)⁻¹ * (1 + t • K0)) * Gs⁻¹ := by
                rw [hGs_mul, hGt_inv]
            _ = (1 + t • K0)⁻¹ * (Gs - (1 + t • K0)) * Gs⁻¹ := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        have hsub : Gs - (1 + t • K0) = -(t - s) • K0 := by
          simp only [Gs]
          ext a b
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hstep, hsub]
        simp only [neg_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hdiff_ij : (1 + t • K0)⁻¹ i j - Gs⁻¹ i j =
          -((t - s) * ((1 + t • K0)⁻¹ * K0 * Gs⁻¹) i j) := by
        have h := congr_fun (congr_fun hdiff i) j
        simpa [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] using h
      rw [slope_def_field, hdiff_ij]
      simp only [Matrix.neg_apply]
      field_simp [ht_sub]
    have htend_nhds :
        Filter.Tendsto (fun t : ℝ => (-((1 + t • K0)⁻¹ * K0 * Gs⁻¹)) i j)
          (nhds s) (nhds ((-(Gs⁻¹ * K0 * Gs⁻¹)) i j)) := by
      simp only [Matrix.neg_apply, Matrix.mul_apply]
      refine Filter.Tendsto.neg ?_
      refine tendsto_finsetSum _ fun k _ => ?_
      refine (tendsto_finsetSum _ fun l _ => ?_).mul tendsto_const_nhds
      exact (continuousAt_inv_one_add_smul_entry K0 s hs i l).tendsto.mul tendsto_const_nhds
    have htend :
        Filter.Tendsto (fun t : ℝ => (-((1 + t • K0)⁻¹ * K0 * Gs⁻¹)) i j)
          (nhdsWithin s {s}ᶜ) (nhds ((-(Gs⁻¹ * K0 * Gs⁻¹)) i j)) :=
      htend_nhds.mono_left nhdsWithin_le_nhds
    exact htend.congr' (hev_slope.mono fun _ h => h.symm)
  have hderiv_inv : HasDerivAt (fun t : ℝ => (1 + t • K0)⁻¹) (-(Gs⁻¹ * K0 * Gs⁻¹)) s :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hderiv_inv_entry i j
  have hderiv_quad_entry : ∀ i j : Fin m,
      HasDerivAt (fun t : ℝ => (A * (1 + t • K0)⁻¹ * Aᵀ) i j)
        ((A * (-(Gs⁻¹ * K0 * Gs⁻¹)) * Aᵀ) i j) s := by
    intro i j
    have hentry :
        (fun t : ℝ => (A * (1 + t • K0)⁻¹ * Aᵀ) i j) =
          fun t : ℝ => ∑ k : Fin r, (∑ l : Fin r, A i l * (1 + t • K0)⁻¹ l k) * Aᵀ k j := by
      ext t; simp [Matrix.mul_apply]
    rw [hentry]
    have hsum :
        HasDerivAt
          (fun t : ℝ => ∑ k : Fin r, (∑ l : Fin r, A i l * (1 + t • K0)⁻¹ l k) * Aᵀ k j)
          (∑ k : Fin r, (∑ l : Fin r, A i l * (-(Gs⁻¹ * K0 * Gs⁻¹)) l k) * Aᵀ k j) s := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      refine (HasDerivAt.fun_sum fun l _ => ?_).mul_const (Aᵀ k j)
      exact (hderiv_inv_entry l k).const_mul (A i l)
    simpa [Matrix.mul_apply] using hsum
  have hderiv_D :
      HasDerivAt (fun t : ℝ => D0 - t • (A * (1 + t • K0)⁻¹ * Aᵀ))
        (-(s • (A * (-(Gs⁻¹ * K0 * Gs⁻¹)) * Aᵀ) + (1 : ℝ) • (A * Gs⁻¹ * Aᵀ))) s := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    have hmul : HasDerivAt (fun t : ℝ => t * (A * (1 + t • K0)⁻¹ * Aᵀ) i j)
        (1 * (A * Gs⁻¹ * Aᵀ) i j + s * (A * (-(Gs⁻¹ * K0 * Gs⁻¹)) * Aᵀ) i j) s :=
      (hasDerivAt_id' s).mul (hderiv_quad_entry i j)
    have hsub := hmul.const_sub (D0 i j)
    simpa [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, add_comm] using hsub
  have hident :
      -(s • (A * (-(Gs⁻¹ * K0 * Gs⁻¹)) * Aᵀ) + (1 : ℝ) • (A * Gs⁻¹ * Aᵀ)) =
        -(A * Gs⁻¹ * Gs⁻¹ * Aᵀ) := by
    have hcore : Gs⁻¹ - s • (Gs⁻¹ * K0 * Gs⁻¹) = Gs⁻¹ * Gs⁻¹ := by
      calc Gs⁻¹ - s • (Gs⁻¹ * K0 * Gs⁻¹)
          = Gs⁻¹ * (Gs * Gs⁻¹) - Gs⁻¹ * (s • K0) * Gs⁻¹ := by
            rw [hGs_mul, Matrix.mul_one]
            simp
        _ = Gs⁻¹ * (Gs - s • K0) * Gs⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = Gs⁻¹ * Gs⁻¹ := by
            have h1 : Gs - s • K0 = 1 := by simp [Gs]
            rw [h1, Matrix.mul_one]
    have hA : A * (Gs⁻¹ - s • (Gs⁻¹ * K0 * Gs⁻¹)) * Aᵀ = A * Gs⁻¹ * Gs⁻¹ * Aᵀ := by
      rw [hcore]; simp only [Matrix.mul_assoc]
    rw [← hA]
    simp only [one_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_neg]
    abel
  rw [hident] at hderiv_D
  exact ⟨hderiv_inv, hderiv_D⟩

/-- Jacobi derivative at `0`: `HasDerivAt (fun t => (1 + t • K).det) (Matrix.trace K) 0`. -/
private lemma hasDerivAt_det_one_add_smul_zero {r : ℕ} (K : Matrix (Fin r) (Fin r) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • K).det) (Matrix.trace K) 0 := by
  have hdet_fun :
      (fun t : ℝ => (1 + t • K).det) =
        fun t : ℝ => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin r, ((1 : Matrix (Fin r) (Fin r) ℝ) (σ i) i + t * K (σ i) i) := by
    ext t
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet_fun]
  have hsum :
      HasDerivAt
        (fun t : ℝ => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin r, ((1 : Matrix (Fin r) (Fin r) ℝ) (σ i) i + t * K (σ i) i))
        (∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ i : Fin r, (∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin r) (Fin r) ℝ) (σ j) j) *
              K (σ i) i) 0 := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    refine HasDerivAt.const_mul _ ?_
    have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin r)))
      (f := fun i t => (1 : Matrix (Fin r) (Fin r) ℝ) (σ i) i + t * K (σ i) i)
      (f' := fun i => K (σ i) i) (x := (0 : ℝ)) (fun i _ => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (K (σ i) i)).const_add
          ((1 : Matrix (Fin r) (Fin r) ℝ) (σ i) i))
    have hfun_eq :
        (∏ i : Fin r, fun t : ℝ => (1 : Matrix (Fin r) (Fin r) ℝ) (σ i) i + t * K (σ i) i) =
          fun t : ℝ => ∏ i : Fin r, ((1 : Matrix (Fin r) (Fin r) ℝ) (σ i) i + t * K (σ i) i) := by
      ext t; simp [Finset.prod_apply]
    rw [hfun_eq] at hprod
    simpa [zero_mul, add_zero, mul_comm] using hprod
  have hval :
      (∑ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin r, (∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin r) (Fin r) ℝ) (σ j) j) *
            K (σ i) i) = Matrix.trace K := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
    · simp [Matrix.trace, Matrix.one_apply]
    · intro σ _ hσ_ne
      have hinner :
          ∑ i : Fin r, (∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin r) (Fin r) ℝ) (σ j) j) *
            K (σ i) i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hex : ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
          by_contra hall
          push Not at hall
          apply hσ_ne
          refine Equiv.ext fun x => ?_
          change σ x = x
          by_cases hxi : x = i
          · subst hxi
            by_contra hσx
            have h1 := hall (σ x) (Finset.mem_erase.mpr ⟨hσx, Finset.mem_univ _⟩)
            exact hσx (σ.injective h1)
          · exact hall x (Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩)
        obtain ⟨j, hj_mem, hj_ne⟩ := hex
        have hzero : (1 : Matrix (Fin r) (Fin r) ℝ) (σ j) j = 0 := by
          simp [hj_ne]
        have hprod_zero :
            ∏ k ∈ Finset.univ.erase i, (1 : Matrix (Fin r) (Fin r) ℝ) (σ k) k = 0 :=
          Finset.prod_eq_zero hj_mem hzero
        rw [hprod_zero, zero_mul]
      rw [hinner, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ 1) hnot
  rwa [hval] at hsum

/-- **Lemma 4.4 Jacobi Log-Det Derivative, Power-Law Derivative, & Telescoping (`sc:spread`, `TeX 2317`, `2360–2372`):**
1. At `0`: `HasDerivAt (fun t => Real.log (1 + t • K_0).det) (Matrix.trace K_0) 0`;
2. At any invertible `G_s = 1 + s • K_0`:
   `HasDerivAt (fun t => (1 + t • K_0).det) (Matrix.trace (K_0 * G_s⁻¹) * G_s.det) s` and
   `HasDerivAt (fun t => Real.log (1 + t • K_0).det) (Matrix.trace (K_0 * G_s⁻¹)) s`;
3. Power-law derivative (`TeX 2317`): for `u ≠ 0`,
   `HasDerivAt (fun x => (b.factorial : ℝ) * x ^ b * V_D) ((b : ℝ) * ((b.factorial : ℝ) * u ^ b * V_D) / u) u`;
4. Finite telescoping bound (`TeX 2368–2372`): if `∑ j, m j = 1` and
   `∀ j s, |W (j + 1) s - W j (s + m j)| ≤ err j`, then `|W k 0 - W 0 1| ≤ ∑ j, err j`. -/
theorem lem_spread_log_det_deriv_and_telescope
    {r : ℕ} (K0 : Matrix (Fin r) (Fin r) ℝ) (s : ℝ) (hs : IsUnit (1 + s • K0).det)
    (b : ℕ) (V_D u : ℝ) (hu : u ≠ 0)
    {k : ℕ} (W : ℕ → ℝ → ℝ) (m err : Fin k → ℝ)
    (hm_sum : ∑ j : Fin k, m j = 1)
    (hstep : ∀ (j : Fin k) (t : ℝ), |W (j.1 + 1) t - W j.1 (t + m j)| ≤ err j) :
    let Gs : Matrix (Fin r) (Fin r) ℝ := 1 + s • K0
    HasDerivAt (fun t : ℝ => Real.log (1 + t • K0).det) (Matrix.trace K0) 0 ∧
    HasDerivAt (fun t : ℝ => (1 + t • K0).det) (Matrix.trace (K0 * Gs⁻¹) * Gs.det) s ∧
    HasDerivAt (fun t : ℝ => Real.log (1 + t • K0).det) (Matrix.trace (K0 * Gs⁻¹)) s ∧
    HasDerivAt (fun x : ℝ => (b.factorial : ℝ) * x ^ b * V_D)
      ((b : ℝ) * ((b.factorial : ℝ) * u ^ b * V_D) / u) u ∧
    |W k 0 - W 0 1| ≤ ∑ j : Fin k, err j := by
  intro Gs
  have hlog0 : HasDerivAt (fun t : ℝ => Real.log (1 + t • K0).det) (Matrix.trace K0) 0 := by
    have h0 := hasDerivAt_det_one_add_smul_zero K0
    have hne : ((1 + (0 : ℝ) • K0).det) ≠ 0 := by simp
    have hlog := h0.log hne
    simpa using hlog
  have hdet_s : HasDerivAt (fun t : ℝ => (1 + t • K0).det) (Matrix.trace (K0 * Gs⁻¹) * Gs.det) s := by
    have hGs_mul : Gs⁻¹ * Gs = 1 := Matrix.nonsing_inv_mul Gs hs
    have hfac : ∀ t : ℝ, (1 + t • K0).det = (1 + (t - s) • (K0 * Gs⁻¹)).det * Gs.det := by
      intro t
      rw [← Matrix.det_mul]
      congr 1
      calc 1 + t • K0
          = Gs + (t - s) • K0 := by
            simp only [Gs]
            ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = 1 * Gs + (t - s) • (K0 * (Gs⁻¹ * Gs)) := by rw [Matrix.one_mul, hGs_mul, Matrix.mul_one]
        _ = (1 + (t - s) • (K0 * Gs⁻¹)) * Gs := by
            simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
    have heq : (fun t : ℝ => (1 + t • K0).det) =
        fun t : ℝ => (1 + (t - s) • (K0 * Gs⁻¹)).det * Gs.det := funext hfac
    rw [heq]
    have h0' :
        HasDerivAt (fun t : ℝ => (1 + t • (K0 * Gs⁻¹)).det) (Matrix.trace (K0 * Gs⁻¹)) (s - s) := by
      simpa [sub_self] using hasDerivAt_det_one_add_smul_zero (K0 * Gs⁻¹)
    have hshift : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
    have hcomp := HasDerivAt.comp (h := fun t : ℝ => t - s) s h0' hshift
    simpa [Function.comp_def, mul_one] using hcomp.mul_const Gs.det
  have hlog_s : HasDerivAt (fun t : ℝ => Real.log (1 + t • K0).det) (Matrix.trace (K0 * Gs⁻¹)) s := by
    have hne : Gs.det ≠ 0 := hs.ne_zero
    have hlog := hdet_s.log hne
    have hdiv : Matrix.trace (K0 * Gs⁻¹) * Gs.det / Gs.det = Matrix.trace (K0 * Gs⁻¹) :=
      mul_div_cancel_right₀ _ hne
    rwa [hdiv] at hlog
  have hpow :
      HasDerivAt (fun x : ℝ => (b.factorial : ℝ) * x ^ b * V_D)
        ((b : ℝ) * ((b.factorial : ℝ) * u ^ b * V_D) / u) u := by
    have h1 := ((hasDerivAt_pow b u).const_mul (b.factorial : ℝ)).mul_const V_D
    have hident :
        (b.factorial : ℝ) * ((b : ℝ) * u ^ (b - 1)) * V_D =
          (b : ℝ) * ((b.factorial : ℝ) * u ^ b * V_D) / u := by
      cases b with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp [hu]
    rwa [hident] at h1
  have htele_gen :
      ∀ (n : ℕ) (s0 : ℝ) (W' : ℕ → ℝ → ℝ) (m' err' : Fin n → ℝ),
        (∀ (j : Fin n) (t : ℝ), |W' (j.1 + 1) t - W' j.1 (t + m' j)| ≤ err' j) →
        |W' n s0 - W' 0 (s0 + ∑ j : Fin n, m' j)| ≤ ∑ j : Fin n, err' j := by
    intro n
    induction n with
    | zero =>
      intro s0 W' m' err' _
      simp
    | succ n ih =>
      intro s0 W' m' err' hst
      have hlast := hst (Fin.last n) s0
      have hih := ih (s0 + m' (Fin.last n)) W' (fun j => m' j.castSucc)
        (fun j => err' j.castSucc) (fun j t => hst j.castSucc t)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hadd : s0 + ((∑ j : Fin n, m' j.castSucc) + m' (Fin.last n)) =
          (s0 + m' (Fin.last n)) + ∑ j : Fin n, m' j.castSucc := by ring
      rw [hadd]
      calc |W' (n + 1) s0 - W' 0 ((s0 + m' (Fin.last n)) + ∑ j : Fin n, m' j.castSucc)|
          = |(W' (n + 1) s0 - W' n (s0 + m' (Fin.last n))) +
              (W' n (s0 + m' (Fin.last n)) -
                W' 0 ((s0 + m' (Fin.last n)) + ∑ j : Fin n, m' j.castSucc))| := by ring_nf
        _ ≤ |W' (n + 1) s0 - W' n (s0 + m' (Fin.last n))| +
              |W' n (s0 + m' (Fin.last n)) -
                W' 0 ((s0 + m' (Fin.last n)) + ∑ j : Fin n, m' j.castSucc)| := abs_add_le _ _
        _ ≤ err' (Fin.last n) + ∑ j : Fin n, err' j.castSucc := add_le_add hlast hih
        _ = (∑ j : Fin n, err' j.castSucc) + err' (Fin.last n) := add_comm _ _
  have htele : |W k 0 - W 0 1| ≤ ∑ j : Fin k, err j := by
    have h := htele_gen k 0 W m err hstep
    simpa [hm_sum] using h
  exact ⟨hlog0, hdet_s, hlog_s, hpow, htele⟩

/-! ### Part 3: Lemma 4.7 (`sc:joint`, `TeX 2777–2795`) -/

/-- **Lemma 4.7 Real Multiplier Circle-Translate Realization (`sc:joint`, `TeX 2790–2795`):**
For ANY real multiplier `c : ℝ`, there exist a positive integer `n ≥ 1` and an angle `θ : ℝ`
such that `2 n cos θ = c`, and equivalently `n` copies of the two circle-section translates
`exp(i θ)` and `exp(-i θ)` sum identically to `(c : ℂ)`. -/
theorem lem_joint_real_multiplier_cosine (c : ℝ) :
    ∃ (n : ℕ) (θ : ℝ), 1 ≤ n ∧
      2 * (n : ℝ) * Real.cos θ = c ∧
      (n : ℕ) • (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) =
        (c : ℂ) := by
  let n : ℕ := Nat.ceil (|c| / 2) + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have habs_le : |c| ≤ 2 * (n : ℝ) := by
    have hceil : |c| / 2 ≤ (Nat.ceil (|c| / 2) : ℝ) := Nat.le_ceil _
    have hn_cast : (n : ℝ) = (Nat.ceil (|c| / 2) : ℝ) + 1 := by simp [n]
    linarith
  have hbounds : -1 ≤ c / (2 * (n : ℝ)) ∧ c / (2 * (n : ℝ)) ≤ 1 := by
    have habs_c : -2 * (n : ℝ) ≤ c ∧ c ≤ 2 * (n : ℝ) := by
      have := abs_le.mp habs_le
      exact ⟨by linarith, this.2⟩
    constructor
    · rw [le_div_iff₀ h2n_pos]; linarith
    · rw [div_le_iff₀ h2n_pos]; linarith
  let θ : ℝ := Real.arccos (c / (2 * (n : ℝ)))
  have hcos : Real.cos θ = c / (2 * (n : ℝ)) :=
    Real.cos_arccos hbounds.1 hbounds.2
  have hreal : 2 * (n : ℝ) * Real.cos θ = c := by
    rw [hcos]
    field_simp [ne_of_gt hn_pos]
  refine ⟨n, θ, hn1, hreal, ?_⟩
  have hexp_cos :
      Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
        2 * (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
    have h2 : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
    rw [h1, h2]
    ring
  rw [nsmul_eq_mul, hexp_cos]
  calc (n : ℂ) * (2 * (Real.cos θ : ℂ))
      = ((2 * (n : ℝ) * Real.cos θ : ℝ) : ℂ) := by push_cast; ring
    _ = (c : ℂ) := by rw [hreal]

end BSDArtinCMRM.Proofs
