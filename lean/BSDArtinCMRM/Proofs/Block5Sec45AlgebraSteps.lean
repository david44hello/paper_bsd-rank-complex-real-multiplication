-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.InnerProductSpace.Basic
public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.BlockEnergyDefs
public import BSDArtinCMRM.Proofs.RealBlockEnergyA

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Classical

/-! ### Block 5 Sections 4–5 Plain-Algebra & Real-Constants Steps (`Block5Sec45AlgebraSteps.lean`)

Proves the pure finite-group, linear-algebraic, and real-constant steps inside Sections 4–5:
1. **Step 4a (`TeX 2020–2035`):** `sec4_elem_real_idempotent_of_pi` — self-adjoint convolution
   idempotent `e = e* = e * e` and zero mean `∑_{k ∈ U} e(k) = 0` for `χ ∘ π`.
2. **Step 4b (`TeX 2800–2824`):**
   - `sec4_block_dim_ge_four_b_of_iso`: `4 * b_S ≤ finrank ℝ W_S` from `e₀ : ℝ^{4 b_S} ≃ₗᵢ V_S`;
   - `sec4_idempotent_trace_eq_finrank_range`: `trace W P = finrank ℝ (range P)` for any idempotent `P`;
   - `sec4_orth_proj_finset_sum_trace_eq_finrank_sum`: for idempotent block projections `P_s`
     summing to `P₁ + P₂` (`range P_i = W_i`), proves
     `∑ s, finrank ℝ (range (P_s)) = finrank ℝ W₁ + finrank ℝ W₂`!
3. **Step 4c (`TeX 3317–3355` — Proposition 5.4 "Tracking the Constants"):**
   - `sec5_prop54_tracking_constants`: from the paper's exact stage parameter formulas (`s`, `T_0`,
     `U_*`, `W_i`, `U_i`, `A_i`, `δ = c / (4 d)`, rounded `n`, `β = (a - b) / n`), proves
     `1 / b - 1 / a < N_0 * (1 / c - 1 / (c + δ))`, `40 / s < n`, `b / β < 1 / (20 d)`,
     `A'_i = ((1 + b / β) * (1 + δ / c)) ^ d ≤ (1 + 1 / (2 d)) ^ d`, and
     `B'_i = (∏ r_phys) ^ d ≤ (1 + 2 / d) ^ (2 g d)`.
4. **Step 4d (`TeX 2945–2956` — Auxiliary-Field Row Coset Decomposition & Index Bound):**
   - `sec5_row_coset_decomp_and_index`: proves `Ω_a = ⨆_{t ∈ 𝒯} J' t` with
     `|𝒯| = [ker π : J'] ≤ [J : J']` and `|Ω_a| = |𝒯| * |J'|`.
-/

/-! ### Step 4a: Elementary Real Idempotent & Zero Mean (`TeX 2020–2035`) -/

/-- **Section 4.3 Elementary Real Idempotent for Factored `χ ∘ π` (`TeX 2020–2035`):**
Proves `e = e* = e * e`, `∑_{k ∈ U} e(k) = 0`, and correlation `|U|⁻¹ ∑_k e(k) e(k c) = e(c)`. -/
theorem sec4_elem_real_idempotent_of_pi
    {U H : Type*} [Group U] [Fintype U] [Group H]
    (J : Subgroup U) (π : J →* H) (γ : J →* ℂˣ) (χ : H →* ℂˣ)
    (h1 : γ * χ.comp π ≠ (γ * χ.comp π)⁻¹)
    (h2 : γ * (χ.comp π)⁻¹ ≠ (γ * (χ.comp π)⁻¹)⁻¹)
    (h3 : γ ≠ γ⁻¹) :
    letI := Classical.decEq (J →* ℂˣ)
    let d : ℕ := if χ.comp π = (χ.comp π)⁻¹ then 1 else 2
    let e : U → ℝ := elemRealProj J γ (χ.comp π) d
    groupStar e = e ∧
    groupConv e e = e ∧
    ∑ k : U, e k = 0 ∧
    (∀ c : U, ((Fintype.card U : ℝ)⁻¹) * ∑ k : U, e k * e (k * c) = e c) := by
  have h := sec4_elem_real_idempotent J γ (χ.comp π) h1 h2 h3
  exact ⟨h.1, h.2.1, by simpa using h.2.2.1 1 1, h.2.2.2⟩

/-! ### Step 4b: Block Dimension Bound & Idempotent Trace = Rank (`TeX 2800–2824`) -/

/-- **Derived `4 * b_S ≤ finrank ℝ W_S` from Radical-Quotient Compression Isometry (`TeX 2816`):**
Eliminates raw `hdim` in `Block5Sec4Bundle`. -/
theorem sec4_block_dim_ge_four_b_of_iso
    {W_S : Type*} [NormedAddCommGroup W_S] [InnerProductSpace ℝ W_S] [FiniteDimensional ℝ W_S]
    {b_S : ℕ} (V_S : Submodule ℝ W_S)
    (e₀ : EuclideanSpace ℝ (Fin (4 * b_S)) ≃ₗᵢ[ℝ] V_S) :
    4 * b_S ≤ Module.finrank ℝ W_S := by
  have hV_dim : Module.finrank ℝ V_S = 4 * b_S := by
    rw [← e₀.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  calc 4 * b_S = Module.finrank ℝ V_S := hV_dim.symm
    _ ≤ Module.finrank ℝ W_S := Submodule.finrank_le V_S

/-- **Idempotent Trace Equals Range Dimension (`TeX 2800–2824`):**
For ANY linear projection `P : W →ₗ[ℝ] W` (`P ∘ₗ P = P`) on finite-dimensional `W`,
`LinearMap.trace ℝ W P = (Module.finrank ℝ (LinearMap.range P) : ℝ)`. -/
theorem sec4_idempotent_trace_eq_finrank_range
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (P : W →ₗ[ℝ] W) (hP : P ∘ₗ P = P) :
    LinearMap.trace ℝ W P = (Module.finrank ℝ (LinearMap.range P) : ℝ) := by
  have hP_apply : ∀ w : W, P (P w) = P w := fun w => LinearMap.congr_fun hP w
  let bR := Module.finBasis ℝ (LinearMap.range P)
  let bK := Module.finBasis ℝ (LinearMap.ker P)
  let eSplit : (LinearMap.range P × LinearMap.ker P) ≃ₗ[ℝ] W :=
    { toFun := fun p => (p.1 : W) + (p.2 : W)
      invFun := fun w => (⟨P w, ⟨w, rfl⟩⟩, ⟨w - P w, by rw [LinearMap.mem_ker, map_sub, hP_apply w, sub_self]⟩)
      map_add' := fun p q => by simp; abel
      map_smul' := fun c p => by simp [smul_add]
      left_inv := fun ⟨⟨u, ⟨z, hz⟩⟩, ⟨v, hv⟩⟩ => by
        subst hz
        have hPv : P v = 0 := hv
        apply Prod.ext <;> apply Subtype.ext <;> simp [map_add, hP_apply, hPv]
      right_inv := fun w => by simp }
  let bW := (bR.prod bK).map eSplit
  rw [LinearMap.trace_eq_matrix_trace ℝ bW P, Matrix.trace, Fintype.sum_sum_type]
  have hR_diag : ∀ i : Fin (Module.finrank ℝ (LinearMap.range P)),
      LinearMap.toMatrix bW bW P (Sum.inl i) (Sum.inl i) = 1 := fun i => by
    have hPi : P (bW (Sum.inl i)) = bW (Sum.inl i) := by
      have hmem : bW (Sum.inl i) ∈ LinearMap.range P := by
        have hb : bW (Sum.inl i) = (bR i : W) := by
          simp [bW, eSplit]
        rw [hb]; exact (bR i).2
      rcases hmem with ⟨z, hz⟩; rw [← hz, hP_apply z]
    rw [LinearMap.toMatrix_apply, hPi, bW.repr_self, Finsupp.single_eq_same]
  have hK_diag : ∀ j : Fin (Module.finrank ℝ (LinearMap.ker P)),
      LinearMap.toMatrix bW bW P (Sum.inr j) (Sum.inr j) = 0 := fun j => by
    have hPj : P (bW (Sum.inr j)) = 0 := by
      have hb : bW (Sum.inr j) = (bK j : W) := by
        simp [bW, eSplit]
      rw [hb]; exact (bK j).2
    rw [LinearMap.toMatrix_apply, hPj, map_zero, Finsupp.zero_apply]
  simp [Matrix.diag, hR_diag, hK_diag]

/-- **Block Projection Sum Trace = `finrank ℝ W₁ + finrank ℝ W₂` (`TeX 2822–2824`):**
For finite idempotent block projections `P : ι → (W →ₗ[ℝ] W)` summing to `P₁ + P₂`
(with `P₁, P₂` idempotent and `range P₁ = W₁`, `range P₂ = W₂`), proves
`∑ s : ι, Module.finrank ℝ (LinearMap.range (P s)) = Module.finrank ℝ W₁ + Module.finrank ℝ W₂`
(eliminating raw `hsummand` in `Block5Sec4Bundle`!). -/
theorem sec4_orth_proj_finset_sum_trace_eq_finrank_sum
    {W ι : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [Fintype ι]
    (W₁ W₂ : Submodule ℝ W) (P : ι → (W →ₗ[ℝ] W)) (P₁ P₂ : W →ₗ[ℝ] W)
    (hP : ∀ s : ι, P s ∘ₗ P s = P s)
    (hP₁ : P₁ ∘ₗ P₁ = P₁) (hP₂ : P₂ ∘ₗ P₂ = P₂)
    (hR₁ : LinearMap.range P₁ = W₁) (hR₂ : LinearMap.range P₂ = W₂)
    (hsum : ∑ s : ι, P s = P₁ + P₂) :
    ∑ s : ι, Module.finrank ℝ (LinearMap.range (P s)) =
      Module.finrank ℝ W₁ + Module.finrank ℝ W₂ := by
  have htr := congrArg (LinearMap.trace ℝ W) hsum
  rw [map_sum, map_add, sec4_idempotent_trace_eq_finrank_range P₁ hP₁,
    sec4_idempotent_trace_eq_finrank_range P₂ hP₂, hR₁, hR₂] at htr
  have hL : ∑ s : ι, LinearMap.trace ℝ W (P s) =
      ((∑ s : ι, Module.finrank ℝ (LinearMap.range (P s)) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun s _ => sec4_idempotent_trace_eq_finrank_range (P s) (hP s)
  rw [hL] at htr
  exact_mod_cast htr

/-! ### Step 4c: Proposition 5.4 "Tracking the Constants" (`TeX 3317–3355`) -/

/-- **Proposition 5.4 "Tracking the Constants" (`TeX 3317–3355`):**
From the paper's exact stage parameter formulas (`s = 1/(100 g d)`, `T_0 = 40(1+g) d A_*/N_0`,
`U_* = 1000(1+g) d² A_*/N_0`, `W / U_* ≥ 100 / s`, `W_i = W(1 + 4(g-i)s)`, `U_i = U_*(1 - 4is)`,
`A_i = A_*(1 + (g-i)/d)`, `δ = c/(4d)`, nearest integer `n`, `β = (a - b)/n`), **PROVES**:
1. `T_0 / U_* = 1 / (25 * d)`;
2. Strict Lemma 5.2 condition `(4 d + 1) c < N_0 b` and `1/b - 1/a < N_0 (1/c - 1/(c + δ))`;
3. `40 / s < n`, `0 < β`, and `b / β < 1 / (20 * d)`;
4. `((1 + b / β) * (1 + δ / c)) ^ d ≤ (1 + 1 / (2 * d)) ^ d` (discharging `hA`!);
5. `(∏ k : Fin (2 * g), r_phys k) ^ d ≤ (1 + 2 / d) ^ (2 * g * d)` (discharging `hB`!). -/
theorem sec5_prop54_tracking_constants
    (g d i : ℕ) (hg : 1 ≤ g) (hd : g ≤ d) (hi : i ≤ g)
    (A_star N_0 W Q_i a b c s T_0 U_star W_i U_i A_i : ℝ)
    (hA_pos : 0 < A_star) (hN0_pos : 0 < N_0) (hQ_pos : 0 < Q_i)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hs_def : s = 1 / (100 * (g : ℝ) * (d : ℝ)))
    (hT0_def : T_0 = 40 * (1 + (g : ℝ)) * (d : ℝ) * A_star / N_0)
    (hU_def : U_star = 1000 * (1 + (g : ℝ)) * (d : ℝ) ^ 2 * A_star / N_0)
    (hWi_def : W_i = W * (1 + 4 * ((g - i : ℕ) : ℝ) * s))
    (hUi_def : U_i = U_star * (1 - 4 * (i : ℝ) * s))
    (hAi_def : A_i = A_star * (1 + ((g - i : ℕ) : ℝ) / (d : ℝ)))
    (hW_ge : 100 * U_star / s ≤ W)
    (hb_lo : (1 - s / 10) * T_0 ≤ Q_i * b)
    (hb_hi : Q_i * b ≤ (1 + s / 10) * T_0)
    (ha_lo : (1 - s / 10) * W_i ≤ Q_i * a)
    (hc_hi : Q_i * c ≤ (1 + s / 10) * A_i)
    (n : ℕ) (hn_round : |(n : ℝ) - (Q_i * a - Q_i * b) / (U_i - Q_i * b)| ≤ 1 / 2)
    (r_phys : Fin (2 * g) → ℝ)
    (hr_phys : ∀ k : Fin (2 * g), 0 ≤ r_phys k ∧ r_phys k ≤ 1 + 2 / (d : ℝ)) :
    let δ : ℝ := c / (4 * (d : ℝ))
    let β : ℝ := (a - b) / (n : ℝ)
    T_0 / U_star = 1 / (25 * (d : ℝ)) ∧
    (4 * (d : ℝ) + 1) * c < N_0 * b ∧
    1 / b - 1 / a < N_0 * (1 / c - 1 / (c + δ)) ∧
    40 / s < (n : ℝ) ∧
    0 < β ∧
    b / β < 1 / (20 * (d : ℝ)) ∧
    ((1 + b / β) * (1 + δ / c)) ^ d ≤ (1 + 1 / (2 * (d : ℝ))) ^ d ∧
    (∏ k : Fin (2 * g), r_phys k) ^ d ≤ (1 + 2 / (d : ℝ)) ^ (2 * g * d) := by
  intro δ β
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_trans hg hd)
  have hgd : (g : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hi_le : (i : ℝ) ≤ (g : ℝ) := by exact_mod_cast hi
  have hgi_le : ((g - i : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.sub_le g i
  have hg_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hs_pos : 0 < s := by rw [hs_def]; positivity
  have hs_le : s ≤ 1 / 100 := by
    rw [hs_def, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hinv_s : 100 ≤ 1 / s := by rw [le_div_iff₀ hs_pos]; linarith
  have hT0_pos : 0 < T_0 := by rw [hT0_def]; positivity
  have hU_pos : 0 < U_star := by rw [hU_def]; positivity
  -- (1) Exact ratio `T_0 / U_* = 1 / (25 d)`
  have hratio : T_0 / U_star = 1 / (25 * (d : ℝ)) := by
    rw [hT0_def, hU_def]
    field_simp [hA_pos.ne', hN0_pos.ne', hd_pos.ne', (show (1 + (g : ℝ)) ≠ 0 by linarith)]
    ring
  -- (2) Strict Lemma 5.2 condition `N_0 b > (4 d + 1) c`
  have hNb_gt : (4 * (d : ℝ) + 1) * c < N_0 * b := by
    have hA_i_nn : 0 ≤ A_i := by rw [hAi_def]; positivity
    have hA_i_le : A_i ≤ 2 * A_star := by
      rw [hAi_def]
      have hdiv : ((g - i : ℕ) : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by linarith only [hgi_le, hgd])
      nlinarith only [hA_pos, hdiv]
    have hQc_le : Q_i * c ≤ 21 / 10 * A_star := by
      have h1 := mul_le_mul (by linarith only [hs_le] : 1 + s / 10 ≤ 21 / 20) hA_i_le hA_i_nn (by norm_num)
      linarith only [hc_hi, h1]
    have hQ4c : Q_i * ((4 * (d : ℝ) + 1) * c) ≤ 11 * (d : ℝ) * A_star := by
      have h1 := mul_le_mul (by linarith only [hd1] : 4 * (d : ℝ) + 1 ≤ 5 * (d : ℝ)) hQc_le
        (mul_pos hQ_pos hc_pos).le (by positivity)
      have hcomm : Q_i * ((4 * (d : ℝ) + 1) * c) = (4 * (d : ℝ) + 1) * (Q_i * c) := by ring
      have hdA : 0 < (d : ℝ) * A_star := mul_pos hd_pos hA_pos
      linarith only [h1, hcomm, hdA]
    have hQNb_ge : 78 * (d : ℝ) * A_star ≤ Q_i * (N_0 * b) := by
      have h2 : (39 / 40 : ℝ) * T_0 ≤ Q_i * b :=
        (mul_le_mul_of_nonneg_right (by linarith only [hs_le] : (39 / 40 : ℝ) ≤ 1 - s / 10) hT0_pos.le).trans hb_lo
      have h3 : N_0 * T_0 = 40 * (1 + (g : ℝ)) * (d : ℝ) * A_star := by
        rw [hT0_def]; field_simp [hN0_pos.ne']
      have h4 := mul_le_mul_of_nonneg_left h2 hN0_pos.le
      have h4' : 39 * (1 + (g : ℝ)) * (d : ℝ) * A_star ≤ Q_i * (N_0 * b) := by
        have hLHS : N_0 * ((39 / 40 : ℝ) * T_0) = 39 * (1 + (g : ℝ)) * (d : ℝ) * A_star := by
          calc N_0 * ((39 / 40 : ℝ) * T_0) = (39 / 40 : ℝ) * (N_0 * T_0) := by ring
            _ = 39 * (1 + (g : ℝ)) * (d : ℝ) * A_star := by rw [h3]; ring
        have hcomm : N_0 * (Q_i * b) = Q_i * (N_0 * b) := by ring
        linarith only [h4, hLHS, hcomm]
      have h2g : 78 * (d : ℝ) * A_star ≤ 39 * (1 + (g : ℝ)) * (d : ℝ) * A_star := by
        have hmul := mul_le_mul_of_nonneg_right (by linarith only [hg1] : (2 : ℝ) ≤ 1 + (g : ℝ))
          (mul_pos hd_pos hA_pos).le
        linarith only [hmul]
      linarith only [h4', h2g]
    have hdA : 0 < (d : ℝ) * A_star := mul_pos hd_pos hA_pos
    exact lt_of_mul_lt_mul_left (by linarith only [hQ4c, hQNb_ge, hdA] :
      Q_i * ((4 * (d : ℝ) + 1) * c) < Q_i * (N_0 * b)) hQ_pos.le
  have hcalib_strict : 1 / b - 1 / a < N_0 * (1 / c - 1 / (c + δ)) := by
    have hdiff : 1 / c - 1 / (c + δ) = 1 / ((4 * (d : ℝ) + 1) * c) := by
      dsimp only [δ]
      have h4d : 4 * (d : ℝ) ≠ 0 := by linarith only [hd_pos]
      have h4d1 : 4 * (d : ℝ) + 1 ≠ 0 := by linarith only [hd_pos]
      have hcd : c + c / (4 * (d : ℝ)) ≠ 0 := by positivity
      field_simp [hc_pos.ne', h4d, h4d1, hcd]; ring
    rw [hdiff]
    have hlt1 : 1 / b < N_0 * (1 / ((4 * (d : ℝ) + 1) * c)) := by
      rw [mul_one_div, div_lt_div_iff₀ hb_pos (by positivity)]
      linarith only [hNb_gt]
    linarith only [hlt1, one_div_pos.mpr ha_pos]
  -- (3) `n > 40 / s`, `0 < β`, and `b / β < 1 / (20 d)`
  have h4is : 4 * (i : ℝ) * s ≤ 1 / 25 := by
    rw [hs_def]
    have hnum : 4 * (i : ℝ) ≤ 4 * (g : ℝ) := by linarith only [hi_le]
    have hden : 100 * (g : ℝ) ≤ 100 * (g : ℝ) * (d : ℝ) := by nlinarith only [hg_pos, hd1]
    have h1 : 4 * (i : ℝ) / (100 * (g : ℝ) * (d : ℝ)) ≤ 4 * (g : ℝ) / (100 * (g : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul hnum hden (by positivity) (by positivity)
    have h2 : 4 * (g : ℝ) / (100 * (g : ℝ)) = 1 / 25 := by field_simp [hg_pos.ne']; ring
    have h3 : 4 * (i : ℝ) * (1 / (100 * (g : ℝ) * (d : ℝ))) = 4 * (i : ℝ) / (100 * (g : ℝ) * (d : ℝ)) := by ring
    linarith only [h1, h2, h3]
  have hUi_ge : (24 / 25 : ℝ) * U_star ≤ U_i := by rw [hUi_def]; nlinarith only [hU_pos, h4is]
  have hUi_le : U_i ≤ U_star := by
    rw [hUi_def]; have hnn : 0 ≤ 4 * (i : ℝ) * s := by positivity
    exact mul_le_of_le_one_right hU_pos.le (by linarith only [hnn])
  have hT0_eq : T_0 = U_star / (25 * (d : ℝ)) := by
    have h1 := (div_eq_iff hU_pos.ne').mp hratio
    have h2 : 1 / (25 * (d : ℝ)) * U_star = U_star / (25 * (d : ℝ)) := by ring
    linarith only [h1, h2]
  have hQb_le_U : Q_i * b ≤ (101 / 2500 : ℝ) * U_star := by
    have hT0_25 : T_0 ≤ U_star / 25 := by
      rw [hT0_eq]; exact div_le_div_of_nonneg_left hU_pos.le (by norm_num) (by linarith only [hd1])
    have h1 := mul_le_mul (by linarith only [hs_le] : 1 + s / 10 ≤ 101 / 100) hT0_25 hT0_pos.le (by norm_num)
    linarith only [hb_hi, h1]
  have hdenom_pos : 0 < U_i - Q_i * b := by linarith only [hUi_ge, hQb_le_U, hU_pos]
  have hdenom_le : U_i - Q_i * b ≤ U_star := by linarith only [hUi_le, mul_pos hQ_pos hb_pos]
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity : 0 < 100 * U_star / s) hW_ge
  have hQa_ge : (99 / s) * U_star ≤ Q_i * a := by
    have hW1 : W ≤ W_i := by
      rw [hWi_def]; have hnn : 0 ≤ 4 * ((g - i : ℕ) : ℝ) * s := by positivity
      exact le_mul_of_one_le_right hW_pos.le (by linarith only [hnn])
    have h2 := (mul_le_mul (by linarith only [hs_le] : (99 / 100 : ℝ) ≤ 1 - s / 10) hW1 hW_pos.le
      (by linarith only [hs_le] : 0 ≤ 1 - s / 10)).trans ha_lo
    have h3 : (99 / s) * U_star = (99 / 100 : ℝ) * (100 * U_star / s) := by ring
    have h4 := mul_le_mul_of_nonneg_left hW_ge (by norm_num : (0 : ℝ) ≤ 99 / 100)
    linarith only [h2, h3, h4]
  set r_ex : ℝ := (Q_i * a - Q_i * b) / (U_i - Q_i * b)
  have hrex_ge : 98 / s ≤ r_ex := by
    dsimp only [r_ex]; rw [le_div_iff₀ hdenom_pos]
    have h1 := mul_le_mul_of_nonneg_left hdenom_le (by positivity : 0 ≤ 98 / s)
    have h2 : 100 * U_star ≤ (1 / s) * U_star := mul_le_mul_of_nonneg_right hinv_s hU_pos.le
    have h3 : (99 / s) * U_star = (98 / s) * U_star + (1 / s) * U_star := by ring
    linarith only [h1, h2, h3, hQa_ge, hQb_le_U, hU_pos]
  have hn_lo : r_ex - 1 / 2 ≤ (n : ℝ) := by linarith only [(abs_le.mp hn_round).1]
  have hn_hi : (n : ℝ) ≤ r_ex + 1 / 2 := by linarith only [(abs_le.mp hn_round).2]
  have hn_gt : 40 / s < (n : ℝ) := by
    have h1 : 58 * (1 / s) = 58 / s := by ring
    have h2 : 98 / s = 40 / s + 58 / s := by ring
    linarith only [hrex_ge, hn_lo, hinv_s, h1, h2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn_gt
  have ha_gt_b : b < a := by
    have h1 : 100 * U_star ≤ (1 / s) * U_star := mul_le_mul_of_nonneg_right hinv_s hU_pos.le
    have h99 : (99 / s) * U_star = 99 * ((1 / s) * U_star) := by ring
    exact lt_of_mul_lt_mul_left (by linarith only [h1, h99, hQa_ge, hQb_le_U, hU_pos] : Q_i * b < Q_i * a) hQ_pos.le
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr ha_gt_b) hn_pos
  have hb_div_β : b / β < 1 / (20 * (d : ℝ)) := by
    have hQβ_ge : (9 / 10 : ℝ) * U_star ≤ Q_i * β := by
      have h1 : Q_i * β = (Q_i * a - Q_i * b) / (n : ℝ) := by dsimp [β]; ring
      rw [h1, le_div_iff₀ hn_pos]
      have hrex_mul : r_ex * (U_i - Q_i * b) = Q_i * a - Q_i * b := div_mul_cancel₀ _ hdenom_pos.ne'
      have h2 := mul_le_mul_of_nonneg_left hn_hi (by positivity : 0 ≤ (9 / 10 : ℝ) * U_star)
      have h3 : (91 / 100 : ℝ) * U_star ≤ U_i - Q_i * b := by linarith only [hUi_ge, hQb_le_U, hU_pos]
      have hrex_big : 9800 ≤ r_ex := by
        have h98 : 98 / s = 98 * (1 / s) := by ring
        linarith only [hrex_ge, hinv_s, h98]
      have h4 : (9 / 10 : ℝ) * U_star * (r_ex + 1 / 2) ≤ r_ex * ((91 / 100 : ℝ) * U_star) := by
        have hcoeff : (9 / 10 : ℝ) * (r_ex + 1 / 2) ≤ r_ex * (91 / 100 : ℝ) := by linarith only [hrex_big]
        have hmul := mul_le_mul_of_nonneg_right hcoeff hU_pos.le
        linarith only [hmul]
      have h5 := mul_le_mul_of_nonneg_left h3 (by linarith only [hrex_big] : 0 ≤ r_ex)
      linarith only [h2, h4, h5, hrex_mul]
    have hQb_d : Q_i * b ≤ (101 / 2500 : ℝ) * (U_star / (d : ℝ)) := by
      have h1 := mul_le_mul (by linarith only [hs_le] : 1 + s / 10 ≤ 101 / 100) (le_of_eq hT0_eq) hT0_pos.le (by norm_num)
      have h2 : (101 / 100 : ℝ) * (U_star / (25 * (d : ℝ))) = (101 / 2500 : ℝ) * (U_star / (d : ℝ)) := by ring
      linarith only [hb_hi, h1, h2]
    rw [div_lt_div_iff₀ hβ_pos (by positivity)]
    have hLHS : Q_i * (b * (20 * (d : ℝ))) ≤ (2020 / 2500 : ℝ) * U_star := by
      have h1 := mul_le_mul_of_nonneg_right hQb_d (by positivity : (0 : ℝ) ≤ 20 * (d : ℝ))
      have h2 : (101 / 2500 : ℝ) * (U_star / (d : ℝ)) * (20 * (d : ℝ)) = (2020 / 2500 : ℝ) * U_star := by
        field_simp [hd_pos.ne']; ring
      have hcomm : Q_i * (b * (20 * (d : ℝ))) = (Q_i * b) * (20 * (d : ℝ)) := by ring
      linarith only [h1, h2, hcomm]
    exact lt_of_mul_lt_mul_left (by linarith only [hLHS, hQβ_ge, hU_pos] :
      Q_i * (b * (20 * (d : ℝ))) < Q_i * (1 * β)) hQ_pos.le
  -- (4) `A'_i = ((1 + b / β) * (1 + δ / c)) ^ d ≤ (1 + 1 / (2 d)) ^ d`
  have hA'_le : ((1 + b / β) * (1 + δ / c)) ^ d ≤ (1 + 1 / (2 * (d : ℝ))) ^ d := by
    have hδc : δ / c = 1 / (4 * (d : ℝ)) := by dsimp only [δ]; field_simp [hc_pos.ne', hd_pos.ne']
    rw [hδc]
    have hbase : (1 + b / β) * (1 + 1 / (4 * (d : ℝ))) ≤ 1 + 1 / (2 * (d : ℝ)) := by
      have h1 : (1 + b / β) * (1 + 1 / (4 * (d : ℝ))) ≤
          (1 + 1 / (20 * (d : ℝ))) * (1 + 1 / (4 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith only [hb_div_β]) (by positivity)
      have hsq : 1 / ((d : ℝ) ^ 2) ≤ 1 / (d : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hd_pos (by nlinarith only [hd1])
      have hexp : (1 + 1 / (20 * (d : ℝ))) * (1 + 1 / (4 * (d : ℝ))) =
          1 + (3 / 10 : ℝ) * (1 / (d : ℝ)) + (1 / 80 : ℝ) * (1 / ((d : ℝ) ^ 2)) := by
        field_simp [hd_pos.ne']; ring
      have hrhs : 1 + 1 / (2 * (d : ℝ)) = 1 + (1 / 2 : ℝ) * (1 / (d : ℝ)) := by
        field_simp [hd_pos.ne']
      have hinvd : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
      linarith only [h1, hsq, hexp, hrhs, hinvd]
    exact pow_le_pow_left₀ (by positivity) hbase d
  -- (5) `B'_i ≤ (1 + 2 / d) ^ (2 g d)`
  have hB'_le : (∏ k : Fin (2 * g), r_phys k) ^ d ≤ (1 + 2 / (d : ℝ)) ^ (2 * g * d) := by
    have hprod_le : ∏ k : Fin (2 * g), r_phys k ≤ (1 + 2 / (d : ℝ)) ^ (2 * g) := by
      have hsub : ∀ S : Finset (Fin (2 * g)), ∏ k ∈ S, r_phys k ≤ (1 + 2 / (d : ℝ)) ^ S.card := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hr_phys a).2 ih
            (Finset.prod_nonneg fun k _ => (hr_phys k).1) (by positivity)
      simpa using hsub Finset.univ
    calc (∏ k : Fin (2 * g), r_phys k) ^ d
        ≤ ((1 + 2 / (d : ℝ)) ^ (2 * g)) ^ d :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun k _ => (hr_phys k).1) hprod_le d
      _ = (1 + 2 / (d : ℝ)) ^ (2 * g * d) := (pow_mul _ _ _).symm
  exact ⟨hratio, hNb_gt, hcalib_strict, hn_gt, hβ_pos, hb_div_β, hA'_le, hB'_le⟩

/-! ### Step 4d: Auxiliary-Field Row Coset Decomposition & Index Bound (`TeX 2945–2956`) -/

/-- **Row Right-Coset Decomposition, Index Bound, & Cardinality (`TeX 2945–2956`):**
For finite groups `J, H`, surjective `π : J →* H`, `J' ≤ π.ker`, and `a : H`:
1. `Fintype.card 𝒯 = (J'.subgroupOf π.ker).index ≤ J'.index`,
2. `{k : J | π k = a⁻¹} = ⨆_{t ∈ 𝒯} J' · rep t` (pairwise disjoint right cosets),
3. `(Finset.univ.filter fun k : J => π k = a⁻¹).card = Fintype.card 𝒯 * Fintype.card J'`. -/
theorem sec5_row_coset_decomp_and_index
    {J H : Type*} [Group J] [Fintype J] [Group H] [Fintype H]
    (π : J →* H) (hsurj : Function.Surjective π)
    (J' : Subgroup J) (hJ' : J' ≤ π.ker) (a : H) :
    let K : Subgroup J := π.ker
    let J'_K : Subgroup K := J'.subgroupOf K
    let 𝒯 := K ⧸ J'_K
    ∃ (rep : 𝒯 → J),
      Fintype.card 𝒯 = J'_K.index ∧
      Fintype.card 𝒯 ≤ J'.index ∧
      (∀ t : 𝒯, π (rep t) = a⁻¹) ∧
      (Pairwise fun t₁ t₂ : 𝒯 =>
        Disjoint (Set.range fun x : J' => (x : J) * rep t₁)
          (Set.range fun x : J' => (x : J) * rep t₂)) ∧
      ({k : J | π k = a⁻¹} : Set J) =
        ⋃ t : 𝒯, Set.range (fun x : J' => (x : J) * rep t) ∧
      (Finset.univ.filter fun k : J => π k = a⁻¹).card = Fintype.card 𝒯 * Fintype.card J' := by
  intro K J'_K 𝒯
  obtain ⟨k₀, hk₀⟩ := hsurj a⁻¹
  let rep : 𝒯 → J := fun t => ((Quotient.out t : K) : J)⁻¹ * k₀
  have hcard_eq : Fintype.card 𝒯 = J'_K.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  have hcard_le : Fintype.card 𝒯 ≤ J'.index := by
    rw [hcard_eq]
    have hmul : J'_K.index * K.index = J'.index := by
      have h1 : J'.relIndex K * K.index = J'.index := Subgroup.relIndex_mul_index hJ'
      rwa [Subgroup.relIndex] at h1
    have hK_pos : 0 < K.index := Subgroup.index_ne_zero_of_finite.bot_lt
    calc J'_K.index = J'_K.index * 1 := (mul_one _).symm
      _ ≤ J'_K.index * K.index := Nat.mul_le_mul_left _ hK_pos
      _ = J'.index := hmul
  have hπ_rep : ∀ t : 𝒯, π (rep t) = a⁻¹ := fun t => by
    have hm : ((Quotient.out t : K) : J) ∈ π.ker := (Quotient.out t).2
    simp only [rep, map_mul, map_inv, MonoidHom.mem_ker.mp hm, inv_one, one_mul, hk₀]
  have hdisj : Pairwise fun t₁ t₂ : 𝒯 =>
      Disjoint (Set.range fun x : J' => (x : J) * rep t₁)
        (Set.range fun x : J' => (x : J) * rep t₂) := by
    intro t₁ t₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
    apply hne
    have h1 : (x₁ : J) * ((Quotient.out t₁ : K) : J)⁻¹ =
        (x₂ : J) * ((Quotient.out t₂ : K) : J)⁻¹ := by
      have hmul : (x₁ : J) * ((Quotient.out t₁ : K) : J)⁻¹ * k₀ =
          (x₂ : J) * ((Quotient.out t₂ : K) : J)⁻¹ * k₀ := by
        simpa [rep, mul_assoc] using hx₂.symm
      exact mul_right_cancel hmul
    have h2 : ((Quotient.out t₁ : K) : J)⁻¹ * ((Quotient.out t₂ : K) : J) ∈ J' := by
      have h3 : ((Quotient.out t₁ : K) : J)⁻¹ * ((Quotient.out t₂ : K) : J) = (x₁ : J)⁻¹ * (x₂ : J) := by
        calc ((Quotient.out t₁ : K) : J)⁻¹ * ((Quotient.out t₂ : K) : J)
            = (x₁ : J)⁻¹ * ((x₁ : J) * ((Quotient.out t₁ : K) : J)⁻¹) * ((Quotient.out t₂ : K) : J) := by group
          _ = (x₁ : J)⁻¹ * ((x₂ : J) * ((Quotient.out t₂ : K) : J)⁻¹) * ((Quotient.out t₂ : K) : J) := by rw [h1]
          _ = (x₁ : J)⁻¹ * (x₂ : J) := by group
      rw [h3]; exact J'.mul_mem (J'.inv_mem x₁.2) x₂.2
    have hmk : (QuotientGroup.mk (s := J'_K) (Quotient.out t₁) : 𝒯) =
        (QuotientGroup.mk (s := J'_K) (Quotient.out t₂) : 𝒯) := QuotientGroup.eq.mpr h2
    simpa only [Quotient.out_eq] using hmk
  have hunion : ({k : J | π k = a⁻¹} : Set J) =
      ⋃ t : 𝒯, Set.range (fun x : J' => (x : J) * rep t) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range]
    constructor
    · intro hk
      have hmemK : k₀ * k⁻¹ ∈ K := by
        change π (k₀ * k⁻¹) = 1; rw [map_mul, map_inv, hk₀, hk, mul_inv_cancel]
      let gK : K := ⟨k₀ * k⁻¹, hmemK⟩
      let t : 𝒯 := QuotientGroup.mk gK
      have hsame : (Quotient.out t : K)⁻¹ * gK ∈ J'_K := QuotientGroup.eq.mp (Quotient.out_eq t)
      have hx_mem : (gK : J)⁻¹ * ((Quotient.out t : K) : J) ∈ J' := by
        have hinv : gK⁻¹ * Quotient.out t ∈ J'_K := by
          have h0 := J'_K.inv_mem hsame
          simpa [mul_inv_rev] using h0
        exact hinv
      refine ⟨t, ⟨(gK : J)⁻¹ * ((Quotient.out t : K) : J), hx_mem⟩, ?_⟩
      change ((k₀ * k⁻¹)⁻¹ * ((Quotient.out t : K) : J)) * (((Quotient.out t : K) : J)⁻¹ * k₀) = k
      group
    · rintro ⟨t, x, rfl⟩
      rw [map_mul, MonoidHom.mem_ker.mp (hJ' x.2), one_mul, hπ_rep t]
  have hcard_row : (Finset.univ.filter fun k : J => π k = a⁻¹).card =
      Fintype.card 𝒯 * Fintype.card J' := by
    let e : (𝒯 × J') ≃ {k : J // k ∈ Finset.univ.filter (fun k : J => π k = a⁻¹)} :=
      Equiv.ofBijective
        (fun p => ⟨(p.2 : J) * rep p.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [map_mul, MonoidHom.mem_ker.mp (hJ' p.2.2), one_mul, hπ_rep p.1]⟩⟩)
        ⟨by
          intro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ heq
          have hval : (x₁ : J) * rep t₁ = (x₂ : J) * rep t₂ := congrArg Subtype.val heq
          have ht : t₁ = t₂ := by
            by_contra hne
            exact (Set.disjoint_left.mp (hdisj hne) ⟨x₁, rfl⟩ ⟨x₂, hval.symm⟩)
          subst ht
          have hx : (x₁ : J) = (x₂ : J) := mul_right_cancel hval
          exact Prod.ext rfl (Subtype.ext hx),
         by
          intro ⟨k, hk⟩
          have hmem : k ∈ ({k : J | π k = a⁻¹} : Set J) := (Finset.mem_filter.mp hk).2
          rw [hunion, Set.mem_iUnion] at hmem
          obtain ⟨t, x, hx⟩ := hmem
          exact ⟨(t, x), Subtype.ext hx⟩⟩
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr e).symm.trans (Fintype.card_prod 𝒯 J')
  exact ⟨rep, hcard_eq, hcard_le, hπ_rep, hdisj, hunion, hcard_row⟩

end BSDArtinCMRM.Proofs
