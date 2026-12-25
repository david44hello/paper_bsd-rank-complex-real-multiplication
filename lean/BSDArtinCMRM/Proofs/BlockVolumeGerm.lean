-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Proofs.AnalyticCore
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Matrix

/-! ### Section 4.4: Block Volume Germ, Gronwall Propagation, & Probe Residuals (`BlockVolumeGerm.lean`)

Pure-Mathlib formalization of the algebraic/analytic spine of **Lemma 4.3** (`sc:volume`,
`TeX 2170–2269`) and **Lemma 4.5** (`sc:probe-lemma`, `TeX 2453–2456`, `2515–2526`):
1. **Block Schur-Complement & Probe-Germ Identities (`TeX 2173–2181`):**
   - `lem_schur_block_det_probe`: exact Schur-complement factorization of the probe-augmented
     matrix `I + diag(u, v) · D[X, t]`, extracting `(1 + v t / b)^q` and changing `D` to
     `D - (v / (1 + v t / b)) • (X * Xᵀ)`.
   - `lem_germ_probe_deriv`: exact derivative at `v = 0` of `(1 + v t / b)^b · F(D - (v / (1 + v t / b)) • H)`
     yielding `t · F(D) - ∂_H F(D)` (`TeX 2177`).
   - `lem_germ_diag_det_deriv`: diagonal perturbation `D + (s / b) • E_{ii}` yields linear cofactor
     derivative `(u_i / b) · det(1 + diag(u_{-i}) D_{-i})` (and after `b`-th power, `u_i · F(D_{-i})`).
2. **Rank-1 Projection Specialization & Integrality (`TeX 2261–2269`):**
   - `lem_rank1_all_ones_det`: `det(1 + diag(u) · J_m) = 1 + ∑_i u_i` (via `Matrix.det_one_add_mul_comm`).
   - `lem_rpow_iterated_deriv_at_one`: the `m`-th derivative at `0` of `x ↦ (1 + x)^α` (equivalently
     the `m`-th mixed partial at `0` of `u ↦ (1 + ∑ u_i)^α`) equals `fallingFact α m`.
   - `lem_rank1_nonneg_forces_nat_pos`: links directly to `lem_block_volume_integrality` to deduce
     `∃ k : ℕ, 0 < k ∧ α = (k : ℝ)`.
3. **Gronwall Propagation (`TeX 2219–2234`):**
   - `lem_gronwall_zero_propagation`: `g ≥ 0`, `g a = 0`, `deriv g ≤ C · g` on `(a, b)` forces
     `g = 0` on `[a, b]`.
4. **Column-Attachment Positive-Definite Splitting (`TeX 2248–2260`):**
   - `lem_schur_column_attachment_split`: exact matrix decomposition
     `[[A, C], [Cᵀ, u I_q]] = diag(A - δ I, u I_q - δ⁻¹ ∑_i C_iᵀ C_i) + ∑_i V_i V_iᵀ`, proving
     every `V_i V_iᵀ` is PSD and the diagonal remainder is strictly PD for small `δ > 0` and large `u`.
5. **Lemma 4.5 Two-Presentation Limit & Collected Residual (`TeX 2453–2456`, `2515–2526`):**
   - `lem_probe_two_presentation_limit`: exact identity & `s → 1` limit
     `I - (2 / (1 + s)) R_j R_jᵀ → X⁻¹`.
   - `lem_probe_collected_residual`: exact `2 × 2` collected-residual Schur complements (`ε` and
     `r' ε / (r' + ε)`), cross-term cancellation `C U_Nᵀ + C (-r' U_Nᵀ) / r' = 0`, covariance
     increment `C Cᵀ / r'`, and determinant scaling `(r')^{-(b d)}`.
-/

/-! ### Part 1: Block Schur-Complement & Probe-Germ Identities (`TeX 2173–2181`) -/

/-- **Lemma 4.3 Block Schur-Complement Determinant (`TeX 2173–2176`):**
Eliminating the last `q × q` scalar block `(1 + v t / b) • I_q` from the probe-augmented block
matrix yields the scalar factor `(1 + v t / b)^q` times
`det(I + diag(u) · (D - (v / (1 + v t / b)) • (X * Xᵀ)))`. -/
theorem lem_schur_block_det_probe {m q : ℕ}
    (u : Fin m → ℝ) (D : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin m) (Fin q) ℝ)
    (v t b : ℝ) (hden : 1 + v * t / b ≠ 0) :
    Matrix.det
      (Matrix.fromBlocks (1 + Matrix.diagonal u * D) (Matrix.diagonal u * X)
        (v • Xᵀ) ((1 + v * t / b) • (1 : Matrix (Fin q) (Fin q) ℝ))) =
      (1 + v * t / b) ^ q *
        Matrix.det (1 + Matrix.diagonal u * (D - (v / (1 + v * t / b)) • (X * Xᵀ))) := by
  let s : ℝ := 1 + v * t / b
  have hs : s ≠ 0 := hden
  let B : Matrix (Fin q) (Fin q) ℝ := s • (1 : Matrix (Fin q) (Fin q) ℝ)
  let : Invertible B :=
    { invOf := s⁻¹ • (1 : Matrix (Fin q) (Fin q) ℝ)
      invOf_mul_self := by simp [B, smul_smul, mul_inv_cancel₀ hs]
      mul_invOf_self := by simp [B, smul_smul, inv_mul_cancel₀ hs] }
  have hdetB : B.det = s ^ q := by
    simp [B]
  rw [Matrix.det_fromBlocks₂₂, hdetB]
  congr 1
  have hschur : (1 + Matrix.diagonal u * D) -
      (Matrix.diagonal u * X) * (⅟ B) * (v • Xᵀ) =
      1 + Matrix.diagonal u * (D - (v / s) • (X * Xᵀ)) := by
    have hinvOf : (⅟ B : Matrix (Fin q) (Fin q) ℝ) = s⁻¹ • 1 := rfl
    rw [hinvOf]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_sub, smul_smul,
      Matrix.mul_assoc, div_eq_mul_inv]
    abel
  exact congrArg Matrix.det hschur

/-- **Lemma 4.3 Probe-Germ Derivative Identity (`TeX 2177`):**
For `G(v) = (1 + v t / b)^b · F(D - (v / (1 + v t / b)) • H)` with `b ≠ 0`, if `s ↦ F(D - s • H)`
has derivative `-dH` at `s = 0` (`dH = ∂_H F(D)`), then `G` has derivative `t · F(D) - dH` at `v = 0`. -/
theorem lem_germ_probe_deriv {ι : Type*}
    (F : Matrix ι ι ℝ → ℝ) (D H : Matrix ι ι ℝ) (t b dH : ℝ) (hb : b ≠ 0)
    (hF : HasDerivAt (fun s : ℝ => F (D - s • H)) (-dH) 0) :
    HasDerivAt
      (fun v : ℝ => (1 + v * t / b) ^ b * F (D - (v / (1 + v * t / b)) • H))
      (t * F D - dH) 0 := by
  have hlin : HasDerivAt (fun v : ℝ => 1 + v * t / b) (t / b) 0 := by
    have h1 : HasDerivAt (fun v : ℝ => v * (t / b)) (1 * (t / b)) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (t / b)
    have h2 : HasDerivAt (fun v : ℝ => (1 : ℝ) + v * (t / b)) (0 + 1 * (t / b)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add h1
    simpa [mul_div_assoc] using h2
  have hpow : HasDerivAt (fun v : ℝ => (1 + v * t / b) ^ b) t 0 := by
    have hpos : (0 : ℝ) < 1 + (0 : ℝ) * t / b := by norm_num
    have h := hlin.rpow_const (p := b) (Or.inl hpos.ne')
    have hval : t / b * b * (1 + (0 : ℝ) * t / b) ^ (b - 1) = t := by
      simp only [zero_mul, zero_div, add_zero, Real.one_rpow, mul_one]
      exact div_mul_cancel₀ t hb
    rwa [hval] at h
  have hfrac : HasDerivAt (fun v : ℝ => v / (1 + v * t / b)) 1 0 := by
    have h1 : (1 : ℝ) + (0 : ℝ) * t / b ≠ 0 := by norm_num
    have h : HasDerivAt (fun v : ℝ => v / (1 + v * t / b))
        ((1 * (1 + (0 : ℝ) * t / b) - 0 * (t / b)) / (1 + (0 : ℝ) * t / b) ^ 2) 0 :=
      (hasDerivAt_id (0 : ℝ)).div hlin h1
    have hval : (1 * (1 + (0 : ℝ) * t / b) - 0 * (t / b)) / (1 + (0 : ℝ) * t / b) ^ 2 = 1 := by
      norm_num
    rwa [hval] at h
  have hcomp : HasDerivAt (fun v : ℝ => F (D - (v / (1 + v * t / b)) • H)) (-dH) 0 := by
    have h0 : (0 : ℝ) / (1 + (0 : ℝ) * t / b) = 0 := by norm_num
    have hF' : HasDerivAt (fun s : ℝ => F (D - s • H)) (-dH) ((0 : ℝ) / (1 + (0 : ℝ) * t / b)) := by
      simpa [h0] using hF
    have h : HasDerivAt ((fun s : ℝ => F (D - s • H)) ∘ fun v : ℝ => v / (1 + v * t / b))
        (-dH * 1) 0 := hF'.comp (0 : ℝ) hfrac
    simpa [Function.comp_def, mul_one] using h
  have hprod : HasDerivAt
      (fun v : ℝ => (1 + v * t / b) ^ b * F (D - (v / (1 + v * t / b)) • H))
      (t * F (D - ((0 : ℝ) / (1 + (0 : ℝ) * t / b)) • H) + (1 + (0 : ℝ) * t / b) ^ b * (-dH)) 0 :=
    hpow.mul hcomp
  have hval : t * F (D - ((0 : ℝ) / (1 + (0 : ℝ) * t / b)) • H) +
      (1 + (0 : ℝ) * t / b) ^ b * (-dH) = t * F D - dH := by
    simp only [zero_mul, zero_div, add_zero, zero_smul, sub_zero, Real.one_rpow, one_mul]
    ring
  rwa [hval] at hprod

/-- **Lemma 4.3 Diagonal Perturbation Determinant Linearity (`TeX 2177–2179`):**
Adding `(s / b) • E_{ii}` to `D` shifts `det(I + diag(u) D)` linearly in `s` with slope
`(u i / b) · det((I + diag(u) D).submatrix (Fin.succAbove i) (Fin.succAbove i))`. -/
theorem lem_germ_diag_det_linear {m : ℕ}
    (u : Fin (m + 1) → ℝ) (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i : Fin (m + 1)) (s b : ℝ) :
    Matrix.det (1 + Matrix.diagonal u * (D + (s / b) • Matrix.single i i 1)) =
      Matrix.det (1 + Matrix.diagonal u * D) +
        (u i * s / b) *
          Matrix.det ((1 + Matrix.diagonal u * D).submatrix i.succAbove i.succAbove) := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := 1 + Matrix.diagonal u * D
  let M' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    1 + Matrix.diagonal u * (D + (s / b) • Matrix.single i i 1)
  have hrow_ne : ∀ r : Fin (m + 1), r ≠ i → M' r = M r := by
    intro r hr
    ext c
    simp only [M', M, Matrix.add_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_apply,
      Matrix.diagonal_mul, Matrix.single_apply, smul_eq_mul]
    have hri : ¬(i = r ∧ i = c) := fun h => hr h.1.symm
    simp [hri]
  have hrow_i : M' i = M i + (u i * s / b) • Pi.single i 1 := by
    ext c
    simp only [M', M, Matrix.add_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_apply,
      Matrix.diagonal_mul, Matrix.single_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul]
    by_cases hci : c = i
    · subst hci; simp; ring
    · have hic : i ≠ c := fun h => hci h.symm
      simp [hci, hic]
  have hupd : M' = M.updateRow i (M i + (u i * s / b) • Pi.single i 1) := by
    ext r c
    by_cases hr : r = i
    · subst hr; simp [hrow_i]
    · simp [hr, congrFun (hrow_ne r hr) c]
  rw [show Matrix.det (1 + Matrix.diagonal u * (D + (s / b) • Matrix.single i i 1)) = M'.det from rfl,
    hupd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
  congr 1
  have hdet_single : (M.updateRow i (Pi.single i 1)).det =
      (M.submatrix i.succAbove i.succAbove).det := by
    rw [Matrix.det_succ_row (M.updateRow i (Pi.single i 1)) i]
    rw [Finset.sum_eq_single i]
    · have hsign : (-1 : ℝ) ^ (i.1 + i.1) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      have hsub : (M.updateRow i (Pi.single i 1)).submatrix i.succAbove i.succAbove =
          M.submatrix i.succAbove i.succAbove := by
        ext r c
        simp [Matrix.submatrix_apply]
      simp [hsign, hsub]
    · intro j _ hji
      simp [Matrix.updateRow_self, Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hdet_single]

/-! ### Part 2: Rank-1 Projection Specialization & Integrality (`TeX 2261–2269`) -/

/-- **Lemma 4.3 Rank-1 All-Ones Determinant (`TeX 2264–2266`):**
For the `m × m` all-ones matrix `J_m` (modeling every diagonal/off-diagonal block set equal to a
fixed rank-1 orthogonal projection) and arbitrary `u : Fin m → ℝ`:
`det(1 + diag(u) · J_m) = 1 + ∑_i u_i`. -/
theorem lem_rank1_all_ones_det {m : ℕ} (u : Fin m → ℝ) :
    Matrix.det (1 + Matrix.diagonal u * Matrix.of (fun _ _ : Fin m => (1 : ℝ))) =
      1 + ∑ i : Fin m, u i := by
  let colU : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ => u i
  let row1 : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have hprod : Matrix.diagonal u * Matrix.of (fun _ _ : Fin m => (1 : ℝ)) = colU * row1 := by
    ext i j
    simp [colU, row1, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hprod, Matrix.det_one_add_mul_comm]
  simp [colU, row1, Matrix.mul_apply]

/-- **Falling-Factorial Iterated Derivative of `(1 + x)^α` at `0` (`TeX 2264–2269`):**
For any real `α` and `m : ℕ`, `iteratedDeriv m (fun x : ℝ => (1 + x) ^ α) 0 = fallingFact α m`. -/
theorem lem_rpow_iterated_deriv_at_zero (α : ℝ) (m : ℕ) :
    iteratedDeriv m (fun x : ℝ => (1 + x) ^ α) 0 = fallingFact α m := by
  have hgen : ∀ (k : ℕ) (β : ℝ) (x : ℝ), -1 < x →
      iteratedDeriv k (fun y : ℝ => (1 + y) ^ β) x = fallingFact β k * (1 + x) ^ (β - k) := by
    intro k
    induction k with
    | zero =>
      intro β x _
      simp [fallingFact]
    | succ k ih =>
      intro β x hx
      rw [iteratedDeriv_succ']
      have hev : ∀ᶠ y in nhds x,
          deriv (fun z : ℝ => (1 + z) ^ β) y = β * (1 + y) ^ (β - 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        have hpos : (0 : ℝ) < 1 + y := by linarith [Set.mem_Ioi.mp hy]
        have hd : HasDerivAt (fun z : ℝ => 1 + z) 1 y := (hasDerivAt_id y).const_add 1
        have hr := hd.rpow_const (p := β) (Or.inl hpos.ne')
        simpa [mul_one] using hr.deriv
      have heq_it : iteratedDeriv k (deriv (fun z : ℝ => (1 + z) ^ β)) x =
          iteratedDeriv k (fun y : ℝ => β * (1 + y) ^ (β - 1)) x :=
        Filter.EventuallyEq.iteratedDeriv_eq k hev
      rw [heq_it, iteratedDeriv_const_mul_field, ih (β - 1) x hx]
      have hff : β * fallingFact (β - 1) k = fallingFact β (k + 1) := by
        unfold fallingFact
        rw [Finset.prod_range_succ']
        simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j _ => by ring
      have hexp : β - 1 - (k : ℝ) = β - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [← mul_assoc, hff, hexp]
  simpa using hgen m α 0 (by norm_num)

/-- **Lemma 4.3 Rank-1 Integrality Corollary (`TeX 2261–2269`):**
If `α > 0` and every `m`-th derivative of `x ↦ (1 + x)^α` at `0` (the rank-1 coefficient of
`det(1 + diag(u) J_m)^α`) is nonnegative, then `α` is a positive integer. -/
theorem lem_rank1_nonneg_forces_nat_pos (α : ℝ) (hα : 0 < α)
    (hnonneg : ∀ m : ℕ, 0 ≤ iteratedDeriv m (fun x : ℝ => (1 + x) ^ α) 0) :
    ∃ k : ℕ, 0 < k ∧ α = (k : ℝ) :=
  lem_block_volume_integrality α hα fun m => by
    rw [← lem_rpow_iterated_deriv_at_zero α m]
    exact hnonneg m

/-! ### Part 3: Lemma 4.3 Gronwall Propagation (`TeX 2219–2234`) -/

/-- **Lemma 4.3 Gronwall Zero-Propagation (`TeX 2224–2234`):**
If `g : ℝ → ℝ` is continuous on `[a, b]`, differentiable on `(a, b)`, satisfies `0 ≤ g s` on
`[a, b]`, `g a = 0`, and `deriv g s ≤ C * g s` on `(a, b)`, then `g s = 0` for every `s ∈ [a, b]`. -/
theorem lem_gronwall_zero_propagation {g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ g (Set.Ioo a b))
    (hnn : ∀ s ∈ Set.Icc a b, 0 ≤ g s)
    (ha : g a = 0)
    (hderiv : ∀ s ∈ Set.Ioo a b, deriv g s ≤ C * g s) :
    ∀ s ∈ Set.Icc a b, g s = 0 := by
  let h : ℝ → ℝ := fun s => Real.exp (-C * s) * g s
  have hcont_h : ContinuousOn h (Set.Icc a b) :=
    (Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul hcont
  have hderiv_h : ∀ s ∈ Set.Ioo a b, deriv h s ≤ 0 := by
    intro s hs
    have hd_exp : HasDerivAt (fun x : ℝ => Real.exp (-C * x)) (-C * Real.exp (-C * s)) s := by
      have h1 : HasDerivAt (fun x : ℝ => -C * x) (-C * 1) s :=
        (hasDerivAt_id s).const_mul (-C)
      have h2 := h1.exp
      simpa [mul_comm] using h2
    have hd_g : HasDerivAt g (deriv g s) s :=
      (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    have hd_mul : HasDerivAt h (-C * Real.exp (-C * s) * g s + Real.exp (-C * s) * deriv g s) s :=
      hd_exp.mul hd_g
    rw [hd_mul.deriv]
    have hfact : -C * Real.exp (-C * s) * g s + Real.exp (-C * s) * deriv g s =
        Real.exp (-C * s) * (deriv g s - C * g s) := by ring
    rw [hfact]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr (hderiv s hs))
  have hanti : AntitoneOn h (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont_h
      (fun s hs => by
        have hs' : s ∈ Set.Ioo a b := by simpa [interior_Icc] using hs
        have hd_exp : DifferentiableAt ℝ (fun x : ℝ => Real.exp (-C * x)) s :=
          (Real.differentiableAt_exp (x := -C * s)).comp s (differentiableAt_id.const_mul (-C))
        exact (hd_exp.mul (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hs'))).differentiableWithinAt)
      (fun s hs => hderiv_h s (by simpa [interior_Icc] using hs))
  intro s hs
  have hle : h s ≤ h a := hanti (Set.left_mem_Icc.mpr hab) hs hs.1
  have hha : h a = 0 := by simp [h, ha]
  have hnn_s : 0 ≤ h s := mul_nonneg (le_of_lt (Real.exp_pos _)) (hnn s hs)
  have hhs0 : h s = 0 := le_antisymm (by linarith) hnn_s
  exact (mul_eq_zero.mp hhs0).resolve_left (Real.exp_pos _).ne'

/-! ### Part 4: Lemma 4.3 Column-Attachment Positive-Definite Splitting (`TeX 2248–2260`) -/

/-- **Lemma 4.3 Column-Attachment Splitting (`TeX 2248–2260`):**
For any `m × m` block matrix `A` (with `q × q` blocks, indexed by `Fin m × Fin q`), attached
column blocks `C : Fin m → Matrix (Fin q) (Fin q) ℝ`, `δ > 0`, and `u : ℝ`:
1. The attached matrix `[[A, C_col], [C_colᵀ, u I_q]]` equals
   `diag(A - δ I, u I_q - δ⁻¹ ∑_i C_iᵀ C_i) + ∑_i V_i V_iᵀ`, where `V_i` has `√δ I_q` in block `i`
   and `C_iᵀ / √δ` in the attached vertex block.
2. Each summand `V_i V_iᵀ` is positive semidefinite.
3. If `A` satisfies `λ₀ ‖x‖² ≤ xᵀ A x` (`λ₀ > 0`), then for any `0 < δ < λ₀` and
   `u > δ⁻¹ ∑_i ∑_{r,s} (C_i r s)²`, BOTH the diagonal block remainder AND the full attached matrix
   are strictly positive definite (`∀ w ≠ 0, 0 < wᵀ M w`). -/
theorem lem_schur_column_attachment_split {m q : ℕ}
    (A : Matrix (Fin m × Fin q) (Fin m × Fin q) ℝ)
    (C : Fin m → Matrix (Fin q) (Fin q) ℝ) (δ u : ℝ) (hδ : 0 < δ) :
    let C_col : Matrix (Fin m × Fin q) (Fin q) ℝ := Matrix.of fun p j => C p.1 p.2 j
    let V : Fin m → Matrix ((Fin m × Fin q) ⊕ Fin q) (Fin q) ℝ := fun i =>
      Matrix.of fun row k =>
        match row with
        | Sum.inl p => if p.1 = i ∧ p.2 = k then Real.sqrt δ else 0
        | Sum.inr r => C i k r / Real.sqrt δ
    let diagRem : Matrix ((Fin m × Fin q) ⊕ Fin q) ((Fin m × Fin q) ⊕ Fin q) ℝ :=
      Matrix.fromBlocks (A - δ • 1) 0 0 (u • 1 - δ⁻¹ • ∑ i : Fin m, (C i)ᵀ * C i)
    -- (1) Exact matrix decomposition
    Matrix.fromBlocks A C_col C_colᵀ (u • 1) = diagRem + ∑ i : Fin m, V i * (V i)ᵀ ∧
    -- (2) Every V_i V_iᵀ is positive semidefinite
    (∀ (i : Fin m) (w : (Fin m × Fin q) ⊕ Fin q → ℝ),
      0 ≤ dotProduct w ((V i * (V i)ᵀ).mulVec w)) ∧
    -- (3) Strict positive definiteness for 0 < δ < lam₀ and sufficiently large u
    (∀ lam₀ : ℝ, (∀ x : Fin m × Fin q → ℝ, lam₀ * dotProduct x x ≤ dotProduct x (A.mulVec x)) →
      δ < lam₀ →
      δ⁻¹ * ∑ i : Fin m, ∑ r : Fin q, ∑ s : Fin q, (C i r s) ^ 2 < u →
      ∀ w : (Fin m × Fin q) ⊕ Fin q → ℝ, w ≠ 0 →
        0 < dotProduct w (diagRem.mulVec w) ∧
        0 < dotProduct w ((Matrix.fromBlocks A C_col C_colᵀ (u • 1)).mulVec w)) := by
  dsimp only
  let C_col : Matrix (Fin m × Fin q) (Fin q) ℝ := Matrix.of fun p j => C p.1 p.2 j
  let V : Fin m → Matrix ((Fin m × Fin q) ⊕ Fin q) (Fin q) ℝ := fun i =>
    Matrix.of fun row k =>
      match row with
      | Sum.inl p => if p.1 = i ∧ p.2 = k then Real.sqrt δ else 0
      | Sum.inr r => C i k r / Real.sqrt δ
  let diagRem : Matrix ((Fin m × Fin q) ⊕ Fin q) ((Fin m × Fin q) ⊕ Fin q) ℝ :=
    Matrix.fromBlocks (A - δ • 1) 0 0 (u • 1 - δ⁻¹ • ∑ i : Fin m, (C i)ᵀ * C i)
  have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt (le_of_lt hδ)
  have hsqrt_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hdecomp : Matrix.fromBlocks A C_col C_colᵀ (u • 1) = diagRem + ∑ i : Fin m, V i * (V i)ᵀ := by
    ext row col
    cases row with
    | inl p =>
      cases col with
      | inl p' =>
        simp only [Matrix.fromBlocks_apply₁₁, diagRem, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply,
          Matrix.transpose_apply, V, Matrix.of_apply]
        have hsum : (∑ i : Fin m, ∑ k : Fin q,
            (if p.1 = i ∧ p.2 = k then Real.sqrt δ else 0) *
            (if p'.1 = i ∧ p'.2 = k then Real.sqrt δ else 0)) =
            if p = p' then δ else 0 := by
          rw [Finset.sum_eq_single p.1]
          · rw [Finset.sum_eq_single p.2]
            · by_cases hp : p = p'
              · subst hp; simp [hsq]
              · have hne : ¬(p'.1 = p.1 ∧ p'.2 = p.2) := fun h => hp (Prod.ext h.1.symm h.2.symm)
                simp [hp, hne]
            · intro k _ hk; simp [hk.symm]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          · intro i _ hi
            refine Finset.sum_eq_zero fun k _ => by simp [hi.symm]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        rw [hsum]
        split_ifs <;> ring
      | inr s =>
        simp only [Matrix.fromBlocks_apply₁₂, diagRem, Matrix.add_apply, Matrix.zero_apply,
          zero_add, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply,
          C_col]
        rw [Finset.sum_eq_single p.1]
        · rw [Finset.sum_eq_single p.2]
          · simp [mul_div_cancel₀ _ hsqrt_ne]
          · intro k _ hk; simp [hk.symm]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        · intro i _ hi
          refine Finset.sum_eq_zero fun k _ => by simp [hi.symm]
        · intro hi; exact (hi (Finset.mem_univ _)).elim
    | inr r =>
      cases col with
      | inl p' =>
        simp only [Matrix.fromBlocks_apply₂₁, diagRem, Matrix.add_apply, Matrix.zero_apply,
          zero_add, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply,
          C_col]
        rw [Finset.sum_eq_single p'.1]
        · rw [Finset.sum_eq_single p'.2]
          · simp [div_mul_cancel₀ _ hsqrt_ne]
          · intro k _ hk; simp [hk.symm]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        · intro i _ hi
          refine Finset.sum_eq_zero fun k _ => by simp [hi.symm]
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      | inr s =>
        simp only [Matrix.fromBlocks_apply₂₂, diagRem, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply,
          Matrix.transpose_apply, V, Matrix.of_apply]
        have hsum : (∑ i : Fin m, ∑ k : Fin q, (C i k r / Real.sqrt δ) * (C i k s / Real.sqrt δ)) =
            δ⁻¹ * ∑ i : Fin m, ∑ k : Fin q, C i k r * C i k s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [div_mul_div_comm, hsq, div_eq_inv_mul]
        rw [hsum]
        ring
  have hpsd : ∀ (i : Fin m) (w : (Fin m × Fin q) ⊕ Fin q → ℝ),
      0 ≤ dotProduct w ((V i * (V i)ᵀ).mulVec w) := by
    intro i w
    have heq : dotProduct w ((V i * (V i)ᵀ).mulVec w) =
        dotProduct ((V i)ᵀ.mulVec w) ((V i)ᵀ.mulVec w) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [heq]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  refine ⟨hdecomp, hpsd, ?_⟩
  intro lam₀ hA hδlt hu w hw
  let x : Fin m × Fin q → ℝ := fun p => w (Sum.inl p)
  let y : Fin q → ℝ := fun r => w (Sum.inr r)
  have hsplit_quad : dotProduct w (diagRem.mulVec w) =
      (dotProduct x (A.mulVec x) - δ * dotProduct x x) +
      (u * dotProduct y y - δ⁻¹ * ∑ i : Fin m, dotProduct ((C i).mulVec y) ((C i).mulVec y)) := by
    have hdiag_apply : dotProduct w (diagRem.mulVec w) =
        dotProduct x ((A - δ • 1).mulVec x) +
        dotProduct y ((u • 1 - δ⁻¹ • ∑ i : Fin m, (C i)ᵀ * C i).mulVec y) := by
      simp only [diagRem, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, x, y]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
      · refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    rw [hdiag_apply]
    have htop : dotProduct x ((A - δ • 1).mulVec x) =
        dotProduct x (A.mulVec x) - δ * dotProduct x x := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    have hbot : dotProduct y ((u • 1 - δ⁻¹ • ∑ i : Fin m, (C i)ᵀ * C i).mulVec y) =
        u * dotProduct y y - δ⁻¹ * ∑ i : Fin m, dotProduct ((C i).mulVec y) ((C i).mulVec y) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      have hsum_mv : (∑ i : Fin m, (C i)ᵀ * C i).mulVec y = ∑ i : Fin m, ((C i)ᵀ * C i).mulVec y := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
        rw [Finset.sum_comm]
      rw [hsum_mv, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [htop, hbot]
  have htop_nn : (lam₀ - δ) * dotProduct x x ≤ dotProduct x (A.mulVec x) - δ * dotProduct x x := by
    linarith [hA x]
  -- Bound ∑ i, ‖C i *ᵥ y‖² ≤ (∑ i, ∑ r, ∑ s, (C i r s)²) * ‖y‖² via Cauchy-Schwarz
  have hcs_mat : ∀ i : Fin m,
      dotProduct ((C i).mulVec y) ((C i).mulVec y) ≤
        (∑ r : Fin q, ∑ s : Fin q, (C i r s) ^ 2) * dotProduct y y := by
    intro i
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    change ((∑ s : Fin q, C i r s * y s) * (∑ s : Fin q, C i r s * y s)) ≤
      (∑ s : Fin q, (C i r s) ^ 2) * ∑ s : Fin q, y s * y s
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q)) (fun s => C i r s) y
    simpa [sq] using hcs
  have hbot_nn :
      (u - δ⁻¹ * ∑ i : Fin m, ∑ r : Fin q, ∑ s : Fin q, (C i r s) ^ 2) * dotProduct y y ≤
      u * dotProduct y y - δ⁻¹ * ∑ i : Fin m, dotProduct ((C i).mulVec y) ((C i).mulVec y) := by
    have hsum_le : ∑ i : Fin m, dotProduct ((C i).mulVec y) ((C i).mulVec y) ≤
        (∑ i : Fin m, ∑ r : Fin q, ∑ s : Fin q, (C i r s) ^ 2) * dotProduct y y := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hcs_mat i
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hδ))
    linarith
  have hx_nn : 0 ≤ dotProduct x x := Finset.sum_nonneg fun p _ => mul_self_nonneg _
  have hy_nn : 0 ≤ dotProduct y y := Finset.sum_nonneg fun r _ => mul_self_nonneg _
  have hdiag_pos : 0 < dotProduct w (diagRem.mulVec w) := by
    rw [hsplit_quad]
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hw
      ext row
      cases row with
      | inl p => exact congrFun hboth.1 p
      | inr r => exact congrFun hboth.2 r
    rcases hxy with hx0 | hy0
    · have hx_pos : 0 < dotProduct x x := by
        obtain ⟨p, hp⟩ := Function.ne_iff.mp hx0
        exact Finset.sum_pos' (fun p' _ => mul_self_nonneg _)
          ⟨p, Finset.mem_univ p, mul_self_pos.mpr hp⟩
      have h1 : 0 < (lam₀ - δ) * dotProduct x x := mul_pos (sub_pos.mpr hδlt) hx_pos
      have h2 : 0 ≤ (u - δ⁻¹ * ∑ i : Fin m, ∑ r : Fin q, ∑ s : Fin q, (C i r s) ^ 2) * dotProduct y y :=
        mul_nonneg (sub_nonneg.mpr (le_of_lt hu)) hy_nn
      linarith
    · have hy_pos : 0 < dotProduct y y := by
        obtain ⟨r, hr⟩ := Function.ne_iff.mp hy0
        exact Finset.sum_pos' (fun r' _ => mul_self_nonneg _)
          ⟨r, Finset.mem_univ r, mul_self_pos.mpr hr⟩
      have h1 : 0 ≤ (lam₀ - δ) * dotProduct x x := mul_nonneg (sub_nonneg.mpr (le_of_lt hδlt)) hx_nn
      have h2 : 0 < (u - δ⁻¹ * ∑ i : Fin m, ∑ r : Fin q, ∑ s : Fin q, (C i r s) ^ 2) * dotProduct y y :=
        mul_pos (sub_pos.mpr hu) hy_pos
      linarith
  have hfull_pos : 0 < dotProduct w ((Matrix.fromBlocks A C_col C_colᵀ (u • 1)).mulVec w) := by
    rw [hdecomp, Matrix.add_mulVec, dotProduct_add]
    have hsum_nn : 0 ≤ dotProduct w ((∑ i : Fin m, V i * (V i)ᵀ).mulVec w) := by
      have hsum_mv : (∑ i : Fin m, V i * (V i)ᵀ).mulVec w = ∑ i : Fin m, (V i * (V i)ᵀ).mulVec w := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
        rw [Finset.sum_comm]
      rw [hsum_mv, dotProduct_sum]
      exact Finset.sum_nonneg fun i _ => hpsd i w
    linarith
  exact ⟨hdiag_pos, hfull_pos⟩

/-! ### Part 5: Lemma 4.5 Two-Presentation Limit & Collected Residual (`TeX 2453–2456`, `2515–2526`) -/

/-- **Lemma 4.5 Two-Presentation Schur Limit (`TeX 2453–2456`):**
If `R_j * R_jᵀ = 1 - X_inv`, then `1 - (2 / (1 + s)) • (R_j * R_jᵀ) = X_inv + ((s - 1)/(1 + s)) • (1 - X_inv)`
for every `s ≠ -1`, converging entrywise to `X_inv` as `s → 1`. -/
theorem lem_probe_two_presentation_limit {n k : ℕ}
    (R_j : Matrix (Fin n) (Fin k) ℝ) (X_inv : Matrix (Fin n) (Fin n) ℝ)
    (hR : R_j * R_jᵀ = 1 - X_inv) :
    (∀ s : ℝ, 1 + s ≠ 0 →
      (1 : Matrix (Fin n) (Fin n) ℝ) - (2 / (1 + s)) • (R_j * R_jᵀ) =
        X_inv + ((s - 1) / (1 + s)) • (1 - X_inv)) ∧
    (∀ a b : Fin n,
      Filter.Tendsto (fun s : ℝ =>
        ((1 : Matrix (Fin n) (Fin n) ℝ) - (2 / (1 + s)) • (R_j * R_jᵀ)) a b)
        (nhds 1) (nhds (X_inv a b))) := by
  have hid : ∀ s : ℝ, 1 + s ≠ 0 →
      (1 : Matrix (Fin n) (Fin n) ℝ) - (2 / (1 + s)) • (R_j * R_jᵀ) =
        X_inv + ((s - 1) / (1 + s)) • (1 - X_inv) := by
    intro s hs
    rw [hR]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hs]
    ring
  refine ⟨hid, fun a b => ?_⟩
  have hcont : ContinuousAt (fun s : ℝ =>
      (1 : Matrix (Fin n) (Fin n) ℝ) a b - (2 / (1 + s)) * (R_j * R_jᵀ) a b) 1 := by
    refine continuousAt_const.sub ((continuousAt_const.div
      (continuousAt_const.add continuousAt_id) (by norm_num)).mul continuousAt_const)
  have hlim : Filter.Tendsto (fun s : ℝ =>
      (1 : Matrix (Fin n) (Fin n) ℝ) a b - (2 / (1 + s)) * (R_j * R_jᵀ) a b)
      (nhds 1) (nhds ((1 : Matrix (Fin n) (Fin n) ℝ) a b - (2 / (1 + (1 : ℝ))) * (R_j * R_jᵀ) a b)) :=
    hcont.tendsto
  have hval : (1 : Matrix (Fin n) (Fin n) ℝ) a b - (2 / (1 + (1 : ℝ))) * (R_j * R_jᵀ) a b =
      X_inv a b := by
    rw [hR]
    simp only [Matrix.sub_apply]
    ring
  simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hval] using hlim

/-- **Lemma 4.5 Collected-Residual Algebra (`TeX 2515–2526`):**
For `ε = δ² > 0` and `r' = 1 - ε > 0`, on the collected residual matrix `!![r', r'; r', r' + ε]`:
1. Eliminating the first entry yields Schur complement `ε`, and eliminating the second entry yields
   the conditional pivot `r' ε / (r' + ε)`.
2. For any link matrix `C : Matrix (Fin p) (Fin q) ℝ` and repeating isometry `U_N : Matrix (Fin q) (Fin q) ℝ`,
   eliminating the first entry cancels the cross term `C U_Nᵀ + C (-r' U_Nᵀ) / r' = 0` and adds
   `r'⁻¹ • (C * Cᵀ)` to covariance.
3. For positive `q`, `b`, `d`, the determinant scaling factor satisfies
   `((det (r' • (1 : Matrix (Fin q) (Fin q) ℝ))) ^ ((b : ℝ) / q)) ^ (-(d : ℝ)) = r' ^ (-(b * d : ℝ))`. -/
theorem lem_probe_collected_residual {p q : ℕ} (hq : 0 < q) (b d : ℕ)
    (δ : ℝ) (hδ_ne : δ ≠ 0) (hr'_pos : 0 < 1 - δ ^ 2)
    (C : Matrix (Fin p) (Fin q) ℝ) (U_N : Matrix (Fin q) (Fin q) ℝ) :
    let ε : ℝ := δ ^ 2
    let r' : ℝ := 1 - ε
    -- (1) Schur complements & conditional pivot
    (r' + ε) - r' * r'⁻¹ * r' = ε ∧
    r' - r' * (r' + ε)⁻¹ * r' = r' * ε / (r' + ε) ∧
    -- (2) Cross-term cancellation and covariance increment
    C * U_Nᵀ + (r'⁻¹ : ℝ) • (C * ((-r') • U_Nᵀ)) = 0 ∧
    C * (r'⁻¹ • (1 : Matrix (Fin q) (Fin q) ℝ)) * Cᵀ = r'⁻¹ • (C * Cᵀ) ∧
    -- (3) Determinant scaling factor (r')^{-(b d)}
    ((Matrix.det (r' • (1 : Matrix (Fin q) (Fin q) ℝ))) ^ ((b : ℝ) / (q : ℝ))) ^ (-(d : ℝ)) =
      r' ^ (-((b : ℝ) * (d : ℝ))) := by
  dsimp only
  set ε : ℝ := δ ^ 2
  set r' : ℝ := 1 - ε
  have hε_pos : 0 < ε := sq_pos_of_ne_zero hδ_ne
  have hr'_ne : r' ≠ 0 := hr'_pos.ne'
  have hsum_ne : r' + ε ≠ 0 := by linarith
  have h1 : (r' + ε) - r' * r'⁻¹ * r' = ε := by field_simp [hr'_ne]; ring
  have h2 : r' - r' * (r' + ε)⁻¹ * r' = r' * ε / (r' + ε) := by field_simp [hsum_ne]; ring
  have h3 : C * U_Nᵀ + (r'⁻¹ : ℝ) • (C * ((-r') • U_Nᵀ)) = 0 := by
    rw [Matrix.mul_smul, smul_smul, mul_neg, inv_mul_cancel₀ hr'_ne, neg_one_smul, add_neg_cancel]
  have h4 : C * (r'⁻¹ • (1 : Matrix (Fin q) (Fin q) ℝ)) * Cᵀ = r'⁻¹ • (C * Cᵀ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have h5 : ((Matrix.det (r' • (1 : Matrix (Fin q) (Fin q) ℝ))) ^ ((b : ℝ) / (q : ℝ))) ^ (-(d : ℝ)) =
      r' ^ (-((b : ℝ) * (d : ℝ))) := by
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hdet : Matrix.det (r' • (1 : Matrix (Fin q) (Fin q) ℝ)) = r' ^ q := by
      simp
    rw [hdet, ← Real.rpow_natCast r' q, ← Real.rpow_mul (le_of_lt hr'_pos),
      ← Real.rpow_mul (le_of_lt hr'_pos)]
    congr 1
    field_simp [hq_ne]
  exact ⟨h1, h2, h3, h4, h5⟩

end BSDArtinCMRM.Proofs
