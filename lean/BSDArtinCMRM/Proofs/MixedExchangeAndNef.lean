-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Proofs.AnalyticBridge
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Matrix

/-! ### Section 3 (`Lemma 3.2`, `Lemma 3.4`, `Proposition 3.5`): Mixed Exchange & Nef Core

Pure-Mathlib formalization of the remaining algebraic and analytic core of **Section 3**:
1. **Lemma 3.2 (`lem:primitive-all`, `TeX 964–987`):**
   - `lem_primitive_order_conj_eq`: functional-equation order symmetry `r_{ν, χ} = r_{ν, χ̄}`
     from `Λ_{ν, χ}(s) = ε · Λ_{ν, χ̄}(2 - s)` (`‖ε‖ = 1`, `A > 0`, `Γ_ℂ(1) ≠ 0`).
   - `lem_artin_conductor_linear_in_dim`: uniform linear-in-dimension Artin inertia conductor +
     monodromy drop bound for any finite-dimensional representation factoring through a fixed
     finite inertia filtration `I_0 ≥ I_1 ≥ ⋯ ≥ I_k`, giving the `O(a + 1)` log-conductor bound.
2. **Lemma 3.4 (`lem:mixed-local-test`, `TeX 1213–1250`):**
   - `lem_mixed_dyadic_ampleness_params`: existence of dyadic `e_i = 2^{k_i} ∣ M` and
     `1 ≤ a_i ≤ 4s + 1` with `n_i = a_i e_i² > B_i` and `n_i - B_i ≤ 1 + B_i / s`, yielding the
     exact normalized ampleness bound
     `n_i r_i / M² ≤ (b_i / ω_i)(1 + 1/s) + (r_i / M²)((3t + dg + δ' + 1)(1 + 1/s) + 1)`.
3. **Proposition 3.5 (`prop:mixed-exchange`, `TeX 1310–1560`):**
   - `prop_mixed_moving_clocks_and_entry_ratio`: moving real clocks `r_σ = r_base exp(-t_σ)`,
     `∏_σ r_σ = r̄^g`, `∏_σ b_σ = 1`, and the exact `Eq. (3.8)` (`mx:perm`) entry-ratio identity.
   - `prop_mixed_approx_an_sqrt_q`: rational-order approximation `|a_n √q - 1| ≤ √q / (2 n^{70})`.
   - `prop_mixed_shear_conjugacy`: `3×3` orthogonal turn `L(x,z,y) = (-z,x,y)`, shears
     `U_σ = 1 - θ e_{31}`, `U'_σ = L U_σ Lᵀ = 1 - θ e_{32}`, diagonal rescaling `Δ'_σ = L Δ_σ Lᵀ`,
     and exact conjugacy `Δ_σ U_σ⁻¹ Lᵀ U'_σ (Δ'_σ)⁻¹ = Lᵀ`.
   - `prop_mixed_repeat_marker_and_baseline`: simultaneous repeat-marker invariance
     `H G (x + t · T' h) - P_2 t · G' (w + h) = H G x - P_2 t · G' w` from `H G T' = P_2 G'`,
     and baseline saving identity `W log(P_2^{6g} / N_0^{3g}) / 2 = (3g / 2) W log(P_2² / N_0)`.
   - `prop_mixed_path_resistance_and_midpoint`: discrete Dirichlet effective-resistance
     Cauchy–Schwarz bound `|δ_k| ≤ √(2 R_path ΔV)` and five-setting midpoint distance sandwich
     `|d_mid - d_first| ≤ 6 / Q`.
-/

/-! ### Part 1: Lemma 3.2 (`lem:primitive-all`, `TeX 964–987`) -/

/-- **Lemma 3.2(i) (`lem:primitive-all`, `TeX 964–973`):**
From the completed functional equation `Λ_{ν, χ}(s) = ε · Λ_{ν, χ̄}(2 - s)` with
`Λ_{ν, χ}(s) = A^{s/2} Γ_ℂ(s)^n L_{ν, χ}(s)`, `A > 0`, and `‖ε‖ = 1` (and `Γ_ℂ(1) ≠ 0`),
the analytic vanishing orders at `s = 1` coincide: `r_{ν, χ} = r_{ν, χ̄}`. -/
theorem lem_primitive_order_conj_eq
    (L_chi L_chibar : ℂ → ℂ) (A : ℝ) (hA : 0 < A) (n : ℕ) (ε : ℂ) (hε : ‖ε‖ = 1)
    (hL_chi : AnalyticAt ℂ L_chi 1) (hL_chibar : AnalyticAt ℂ L_chibar 1)
    (hfe : ∀ᶠ s in nhds (1 : ℂ),
      (A : ℂ) ^ (s / 2) * gammaC s ^ n * L_chi s =
        ε * ((A : ℂ) ^ ((2 - s) / 2) * gammaC (2 - s) ^ n * L_chibar (2 - s))) :
    analyticOrderAt L_chi 1 = analyticOrderAt L_chibar 1 ∧
    (analyticOrderAt L_chi 1 ≠ ⊤ →
      analyticOrderAt L_chibar 1 ≠ ⊤ ∧
      analyticOrderNatAt L_chi 1 = analyticOrderNatAt L_chibar 1) := by
  have hε_ne : ε ≠ 0 := by
    intro h0
    simp [h0] at hε
  exact lem_cm_functional_eq_order_symm L_chi L_chibar A hA n ε hε_ne hL_chi hL_chibar hfe

/-- **Lemma 3.2(ii) (`lem:primitive-all`, `TeX 984–987`):**
For a fixed finite filtration of inertia subgroups `I_0 ≥ I_1 ≥ ⋯ ≥ I_k` inside a finite quotient
`G` with index weights `w_i = |I_i| / |I_0|`, any finite-dimensional representation
`ρ : G →* End_K(V)` and any monodromy operator `N : End_K(V)` satisfy:
1. Each weight satisfies `0 < w_i ≤ 1`;
2. Artin/Swan inertia sum `∑_i w_i · codim(V^{I_i}) ≤ (∑_i w_i) · dim V`;
3. Monodromy drop `dim(V^{I_0}) - dim(V^{I_0} ∩ ker N) ≤ dim V`;
4. When `dim V = a + 1`, the local conductor (Artin inertia sum + monodromy drop) is at most
   `((∑_i w_i) + 1) · (a + 1)`, and summing over any finite set of ramified places with fixed
   nonnegative `log q_v` weights gives a uniform `C · (a + 1)` log-conductor bound with `C`
   independent of `a` and `V`. -/
theorem lem_artin_conductor_linear_in_dim
    {K G V : Type*} [Field K] [Group G] [Finite G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {k : ℕ} (I0 : Subgroup G) (I : Fin (k + 1) → Subgroup G) (hI_le : ∀ i, I i ≤ I0)
    (ρ : G →* (V →ₗ[K] V)) (N : V →ₗ[K] V) (a : ℕ) (hdim : Module.finrank K V = a + 1) :
    let w : Fin (k + 1) → ℝ := fun i => (Nat.card (I i) : ℝ) / (Nat.card I0 : ℝ)
    let Vinv : Subgroup G → Submodule K V := fun H =>
      ⨅ g ∈ H, LinearMap.ker (ρ g - LinearMap.id)
    (∀ i, 0 < w i ∧ w i ≤ 1) ∧
    (∑ i : Fin (k + 1), w i * ((Module.finrank K V - Module.finrank K (Vinv (I i)) : ℕ) : ℝ) ≤
      (∑ i : Fin (k + 1), w i) * (Module.finrank K V : ℝ)) ∧
    (((Module.finrank K (Vinv I0) - Module.finrank K ↥(Vinv I0 ⊓ LinearMap.ker N) : ℕ) : ℝ) ≤
      (Module.finrank K V : ℝ)) ∧
    ((∑ i : Fin (k + 1), w i * ((Module.finrank K V - Module.finrank K (Vinv (I i)) : ℕ) : ℝ)) +
      ((Module.finrank K (Vinv I0) - Module.finrank K ↥(Vinv I0 ⊓ LinearMap.ker N) : ℕ) : ℝ) ≤
      ((∑ i : Fin (k + 1), w i) + 1) * ((a + 1 : ℕ) : ℝ)) := by
  intro w Vinv
  have hI0_pos : (0 : ℝ) < (Nat.card I0 : ℝ) := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card I0)
  have hw : ∀ i : Fin (k + 1), 0 < w i ∧ w i ≤ 1 := by
    intro i
    have hIi_pos : (0 : ℝ) < (Nat.card (I i) : ℝ) := by
      exact_mod_cast (Nat.card_pos : 0 < Nat.card (I i))
    have hcard_le : Nat.card (I i) ≤ Nat.card I0 :=
      Nat.card_le_card_of_injective (Subgroup.inclusion (hI_le i))
        (Subgroup.inclusion_injective (hI_le i))
    have hcard_le_real : (Nat.card (I i) : ℝ) ≤ (Nat.card I0 : ℝ) := by
      exact_mod_cast hcard_le
    exact ⟨div_pos hIi_pos hI0_pos, (div_le_one hI0_pos).mpr hcard_le_real⟩
  have hsum_le :
      ∑ i : Fin (k + 1), w i * ((Module.finrank K V - Module.finrank K (Vinv (I i)) : ℕ) : ℝ) ≤
        (∑ i : Fin (k + 1), w i) * (Module.finrank K V : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcodim : ((Module.finrank K V - Module.finrank K (Vinv (I i)) : ℕ) : ℝ) ≤
        (Module.finrank K V : ℝ) := by
      exact_mod_cast Nat.sub_le (Module.finrank K V) (Module.finrank K (Vinv (I i)))
    exact mul_le_mul_of_nonneg_left hcodim (le_of_lt (hw i).1)
  have hmono_le :
      ((Module.finrank K (Vinv I0) - Module.finrank K ↥(Vinv I0 ⊓ LinearMap.ker N) : ℕ) : ℝ) ≤
        (Module.finrank K V : ℝ) := by
    have h1 : Module.finrank K (Vinv I0) - Module.finrank K ↥(Vinv I0 ⊓ LinearMap.ker N) ≤
        Module.finrank K (Vinv I0) := Nat.sub_le _ _
    have h2 : Module.finrank K (Vinv I0) ≤ Module.finrank K V := Submodule.finrank_le (Vinv I0)
    exact_mod_cast le_trans h1 h2
  refine ⟨hw, hsum_le, hmono_le, ?_⟩
  rw [hdim] at hsum_le hmono_le ⊢
  linarith

/-- **Lemma 3.2(ii) Global Log-Conductor Bound (`TeX 984–987`):**
Summing local conductor bounds `c_v ≤ K_v · (a + 1)` over a finite set `S` of ramified places
weighted by `log_q v ≥ 0` yields `∑_{v ∈ S} log_q v · c_v ≤ (∑_{v ∈ S} log_q v · K_v) · (a + 1)`. -/
theorem lem_artin_log_conductor_uniform_bound
    {ι : Type*} (S : Finset ι) (log_q K_local c_local : ι → ℝ) (a : ℕ)
    (hlog : ∀ v ∈ S, 0 ≤ log_q v)
    (hc : ∀ v ∈ S, c_local v ≤ K_local v * ((a + 1 : ℕ) : ℝ)) :
    ∑ v ∈ S, log_q v * c_local v ≤
      (∑ v ∈ S, log_q v * K_local v) * ((a + 1 : ℕ) : ℝ) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv => ?_
  calc log_q v * c_local v
      ≤ log_q v * (K_local v * ((a + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hc v hv) (hlog v hv)
    _ = log_q v * K_local v * ((a + 1 : ℕ) : ℝ) := by ring

/-! ### Part 2: Lemma 3.4 (`lem:mixed-local-test`, `TeX 1213–1250`) -/

/-- Auxiliary single-factor dyadic rounding for Lemma 3.4: given `B ≥ 0`, `s ≥ 1`, and a dyadic
scale `M = 2^m` with `B ≤ 4 s M²`, there exist `k ≤ m` (so `e = 2^k ∣ M`) and integer
`1 ≤ a ≤ 4 s + 1` such that `n = a e² > B` and `n - B ≤ 1 + B / s`. -/
private lemma lem_dyadic_approx_single
    (B s : ℝ) (m : ℕ) (hB0 : 0 ≤ B) (hs : 1 ≤ s)
    (hB_le : B ≤ 4 * s * ((2 ^ m : ℕ) : ℝ) ^ 2) :
    ∃ (k : ℕ) (a : ℕ), k ≤ m ∧ 1 ≤ a ∧ (a : ℝ) ≤ 4 * s + 1 ∧
      B < (a : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 2 ∧
      (a : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 2 - B ≤ 1 + B / s := by
  have hs_pos : 0 < s := by linarith
  by_cases hsmall : B ≤ 4 * s
  · refine ⟨0, Nat.floor B + 1, Nat.zero_le m, Nat.succ_le_succ (Nat.zero_le _), ?_, ?_, ?_⟩
    · have hfl : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB0
      push_cast
      linarith
    · have hlt : B < (Nat.floor B : ℝ) + 1 := Nat.lt_floor_add_one B
      push_cast
      linarith
    · have hfl : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB0
      have hdiv : 0 ≤ B / s := div_nonneg hB0 (le_of_lt hs_pos)
      push_cast
      linarith
  · push Not at hsmall
    by_cases htop : B < 4 * s * ((2 ^ m : ℕ) : ℝ) ^ 2
    · set x : ℝ := B / s
      have hx4 : 4 < x := (lt_div_iff₀ hs_pos).mpr (by linarith)
      have hx0 : 0 ≤ x := by linarith
      have hfl_pos : 0 < Nat.floor x := by
        exact Nat.floor_pos.mpr (by linarith)
      set k : ℕ := Nat.log 4 (Nat.floor x)
      have h4k_le : (4 : ℝ) ^ k ≤ x := by
        have h1 : 4 ^ k ≤ Nat.floor x := Nat.pow_log_le_self 4 (Nat.ne_of_gt hfl_pos)
        have h1r : ((4 ^ k : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast h1
        have h2 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
        simpa [Nat.cast_pow] using le_trans h1r h2
      have hx_lt : x < (4 : ℝ) ^ (k + 1) := by
        have h1 : Nat.floor x < 4 ^ (k + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) (Nat.floor x)
        have h1' : Nat.floor x + 1 ≤ 4 ^ (k + 1) := h1
        have h1r : (Nat.floor x : ℝ) + 1 ≤ ((4 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast h1'
        have h2 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
        simpa [Nat.cast_pow] using lt_of_lt_of_le h2 h1r
      have h4m1 : ((2 ^ m : ℕ) : ℝ) ^ 2 = (4 : ℝ) ^ m := by
        push_cast
        rw [← pow_mul, mul_comm m 2, pow_mul]
        norm_num
      have hk_le : k ≤ m := by
        have hx_lt_m : x < (4 : ℝ) ^ (m + 1) := by
          have : B / s < 4 * ((2 ^ m : ℕ) : ℝ) ^ 2 := by
            rw [div_lt_iff₀ hs_pos]
            linarith
          rw [h4m1] at this
          simpa [pow_succ, mul_comm] using this
        have hpow_lt : (4 : ℝ) ^ k < (4 : ℝ) ^ (m + 1) := lt_of_le_of_lt h4k_le hx_lt_m
        have hpow_lt_nat : 4 ^ k < 4 ^ (m + 1) := by exact_mod_cast hpow_lt
        have hk_lt : k < m + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp hpow_lt_nat
        omega
      have h4k_eq : ((2 ^ k : ℕ) : ℝ) ^ 2 = (4 : ℝ) ^ k := by
        push_cast
        rw [← pow_mul, mul_comm k 2, pow_mul]
        norm_num
      have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      set q : ℝ := B / (4 : ℝ) ^ k
      have hq0 : 0 ≤ q := div_nonneg hB0 (le_of_lt h4k_pos)
      have hq_lt : q < 4 * s := by
        rw [div_lt_iff₀ h4k_pos]
        have hx_mul : B < (4 : ℝ) ^ (k + 1) * s := (div_lt_iff₀ hs_pos).mp hx_lt
        have : (4 : ℝ) ^ (k + 1) * s = 4 * s * (4 : ℝ) ^ k := by rw [pow_succ]; ring
        linarith
      refine ⟨k, Nat.floor q + 1, hk_le, Nat.succ_le_succ (Nat.zero_le _), ?_, ?_, ?_⟩
      · have hfl : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq0
        push_cast
        linarith
      · rw [h4k_eq]
        have hlt : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
        have hmul := mul_lt_mul_of_pos_right hlt h4k_pos
        have hqmul : q * (4 : ℝ) ^ k = B := div_mul_cancel₀ B (ne_of_gt h4k_pos)
        push_cast
        linarith
      · rw [h4k_eq]
        have hfl : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq0
        have hsub : ((Nat.floor q : ℝ) + 1) * (4 : ℝ) ^ k - B ≤ (4 : ℝ) ^ k := by
          have hqmul : q * (4 : ℝ) ^ k = B := div_mul_cancel₀ B (ne_of_gt h4k_pos)
          nlinarith
        push_cast
        linarith
    · have hBeq : B = 4 * s * ((2 ^ m : ℕ) : ℝ) ^ 2 := le_antisymm hB_le (le_of_not_gt htop)
      set M2 : ℝ := ((2 ^ m : ℕ) : ℝ) ^ 2
      have hM2_pos : 0 < M2 := by positivity
      have hq_eq : B / M2 = 4 * s := by
        rw [hBeq]
        field_simp [ne_of_gt hM2_pos]
      refine ⟨m, Nat.floor (4 * s) + 1, le_rfl, Nat.succ_le_succ (Nat.zero_le _), ?_, ?_, ?_⟩
      · have hfl : (Nat.floor (4 * s) : ℝ) ≤ 4 * s := Nat.floor_le (by linarith)
        push_cast
        linarith
      · have hlt : 4 * s < (Nat.floor (4 * s) : ℝ) + 1 := Nat.lt_floor_add_one (4 * s)
        have hmul := mul_lt_mul_of_pos_right hlt hM2_pos
        change B < ((Nat.floor (4 * s) + 1 : ℕ) : ℝ) * M2
        push_cast
        linarith
      · have hfl : (Nat.floor (4 * s) : ℝ) ≤ 4 * s := Nat.floor_le (by linarith)
        have hsub : ((Nat.floor (4 * s) : ℝ) + 1) * M2 - B ≤ M2 := by
          nlinarith
        have hM2_le : M2 ≤ B / s := by
          rw [hBeq]
          have : 4 * s * M2 / s = 4 * M2 := by field_simp [ne_of_gt hs_pos]
          linarith
        change ((Nat.floor (4 * s) + 1 : ℕ) : ℝ) * M2 - B ≤ 1 + B / s
        push_cast
        linarith

/-- **Lemma 3.4 Dyadic Ampleness Parameters (`lem:mixed-local-test`, `TeX 1236–1250`):**
For `d` input factors (`d ∈ {1, 2, 3}`, or arbitrary `d`), positive weights `ω` summing to `1`,
nonnegative `b_i`, positive `r_i`, nonnegative shift `3t + dg + δ' + 1`, `s ≥ 1`, and dyadic
`M = 2^m` with `B_i = b_i M² / (ω_i r_i) + 3t + dg + δ' + 1 ≤ 4 s M²`, there exist dyadic
`e_i = 2^{k_i} ∣ M` and integers `1 ≤ a_i ≤ 4 s + 1` with `n_i = a_i e_i² > B_i` and
`n_i - B_i ≤ 1 + B_i / s`, giving for every factor `i` (in particular the primary factor):
`n_i r_i / M² ≤ (b_i / ω_i) (1 + 1 / s) + (r_i / M²) ((3t + dg + δ' + 1)(1 + 1 / s) + 1)`. -/
theorem lem_mixed_dyadic_ampleness_params
    {d : ℕ} (ω b r : Fin d → ℝ) (t g δ' s : ℝ) (m : ℕ)
    (hω_pos : ∀ i, 0 < ω i) (_hω_sum : ∑ i, ω i = 1)
    (hb_nonneg : ∀ i, 0 ≤ b i) (hr_pos : ∀ i, 0 < r i)
    (hshift : 0 ≤ 3 * t + (d : ℝ) * g + δ' + 1) (hs : 1 ≤ s)
    (hM_big : ∀ i,
      b i * ((2 ^ m : ℕ) : ℝ) ^ 2 / (ω i * r i) + (3 * t + (d : ℝ) * g + δ' + 1) ≤
        4 * s * ((2 ^ m : ℕ) : ℝ) ^ 2) :
    ∃ (k a : Fin d → ℕ),
      ∀ i : Fin d,
        let M : ℝ := ((2 ^ m : ℕ) : ℝ)
        let B_i : ℝ := b i * M ^ 2 / (ω i * r i) + (3 * t + (d : ℝ) * g + δ' + 1)
        let n_i : ℝ := ((a i * (2 ^ k i) ^ 2 : ℕ) : ℝ)
        2 ^ k i ∣ 2 ^ m ∧
        1 ≤ a i ∧ (a i : ℝ) ≤ 4 * s + 1 ∧
        B_i < n_i ∧ n_i - B_i ≤ 1 + B_i / s ∧
        n_i * r i / M ^ 2 ≤
          (b i / ω i) * (1 + 1 / s) +
            (r i / M ^ 2) * ((3 * t + (d : ℝ) * g + δ' + 1) * (1 + 1 / s) + 1) := by
  have hex : ∀ i : Fin d, ∃ p : ℕ × ℕ,
      p.1 ≤ m ∧ 1 ≤ p.2 ∧ (p.2 : ℝ) ≤ 4 * s + 1 ∧
      let M : ℝ := ((2 ^ m : ℕ) : ℝ)
      let B_i : ℝ := b i * M ^ 2 / (ω i * r i) + (3 * t + (d : ℝ) * g + δ' + 1)
      B_i < (p.2 : ℝ) * ((2 ^ p.1 : ℕ) : ℝ) ^ 2 ∧
      (p.2 : ℝ) * ((2 ^ p.1 : ℕ) : ℝ) ^ 2 - B_i ≤ 1 + B_i / s := by
    intro i
    have hB0 : 0 ≤ b i * ((2 ^ m : ℕ) : ℝ) ^ 2 / (ω i * r i) +
        (3 * t + (d : ℝ) * g + δ' + 1) := by
      have h1 : 0 ≤ b i * ((2 ^ m : ℕ) : ℝ) ^ 2 / (ω i * r i) :=
        div_nonneg (mul_nonneg (hb_nonneg i) (sq_nonneg _))
          (le_of_lt (mul_pos (hω_pos i) (hr_pos i)))
      linarith
    obtain ⟨ki, ai, hki, hai1, hai_le, hlt, hdiff⟩ :=
      lem_dyadic_approx_single _ s m hB0 hs (hM_big i)
    exact ⟨⟨ki, ai⟩, hki, hai1, hai_le, hlt, hdiff⟩
  choose p hp using hex
  refine ⟨fun i => (p i).1, fun i => (p i).2, fun i => ?_⟩
  obtain ⟨hki, hai1, hai_le, hlt, hdiff⟩ := hp i
  set M : ℝ := ((2 ^ m : ℕ) : ℝ)
  set B_i : ℝ := b i * M ^ 2 / (ω i * r i) + (3 * t + (d : ℝ) * g + δ' + 1)
  set n_i : ℝ := (((p i).2 * (2 ^ (p i).1) ^ 2 : ℕ) : ℝ)
  have hn_eq : n_i = ((p i).2 : ℝ) * ((2 ^ (p i).1 : ℕ) : ℝ) ^ 2 := by
    simp only [n_i]; push_cast; ring
  have hM_pos : 0 < M := by positivity
  have hs_pos : 0 < s := by linarith
  refine ⟨Nat.pow_dvd_pow 2 hki, hai1, hai_le, hn_eq ▸ hlt, hn_eq ▸ hdiff, ?_⟩
  have hn_le : n_i ≤ B_i * (1 + 1 / s) + 1 := by
    have hdiff' : n_i - B_i ≤ 1 + B_i / s := hn_eq ▸ hdiff
    have : B_i * (1 + 1 / s) + 1 = B_i + 1 + B_i / s := by field_simp [ne_of_gt hs_pos]; ring
    linarith
  have hmul : n_i * r i / M ^ 2 ≤ (B_i * (1 + 1 / s) + 1) * r i / M ^ 2 := by
    have hfac : 0 ≤ r i / M ^ 2 := div_nonneg (le_of_lt (hr_pos i)) (sq_nonneg M)
    have := mul_le_mul_of_nonneg_right hn_le hfac
    simpa [mul_div_assoc] using this
  have hident :
      (B_i * (1 + 1 / s) + 1) * r i / M ^ 2 =
        (b i / ω i) * (1 + 1 / s) +
          (r i / M ^ 2) * ((3 * t + (d : ℝ) * g + δ' + 1) * (1 + 1 / s) + 1) := by
    simp only [B_i]
    have hM2_ne : M ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hM_pos)
    have hr_ne : r i ≠ 0 := ne_of_gt (hr_pos i)
    have hω_ne : ω i ≠ 0 := ne_of_gt (hω_pos i)
    field_simp [hM2_ne, hr_ne, hω_ne]
    ring
  linarith

/-! ### Part 3: Proposition 3.5 (`prop:mixed-exchange`, `TeX 1310–1560`) -/

/-- **Proposition 3.5 Moving Real Clocks & `Eq. (3.8)` (`mx:perm`, `TeX 1310–1320`, `1400–1406`):**
1. For `g ≥ 1`, `r_base > 0`, real clocks `t : Fin g → ℝ` with mean `t̄ = g⁻¹ ∑_σ t_σ`,
   `r_σ = r_base exp(-t_σ)`, `r̄ = r_base exp(-t̄)`, and unit values `u_σ ≠ 0` with
   `b_σ = r̄ / (r_σ u_σ²)`:
   - `∏_σ r_σ = r̄ ^ g`;
   - if `|∏_σ u_σ| = 1`, then `∏_σ b_σ = 1`.
2. **Exact `Eq. (3.8)` Entry-Ratio Identity:** for any two rows (`j` unprimed, `i` primed) with
   `b_j = r̄_j / (r_j u_j²)`, `b'_i = r̄'_i / (r'_i (u'_i)²)`, nonzero `r_j, r'_i, r̄'_i, P_2, u_j, u'_i`,
   and scalar entry `T'_{ji}`:
   `(r̄_j / (P_2² r̄'_i)) · |u_j⁻¹ T'_{ji} u'_i|² = (b_j / b'_i) · (r_j / (P_2² r'_i)) · |T'_{ji}|²`. -/
theorem prop_mixed_moving_clocks_and_entry_ratio
    {g : ℕ} (hg : 0 < g) (r_base : ℝ) (hr_base : 0 < r_base)
    (t u : Fin g → ℝ) (hu : ∀ σ, u σ ≠ 0) :
    let tbar : ℝ := ((g : ℝ)⁻¹) * ∑ σ : Fin g, t σ
    let r : Fin g → ℝ := fun σ => r_base * Real.exp (-t σ)
    let rbar : ℝ := r_base * Real.exp (-tbar)
    let b : Fin g → ℝ := fun σ => rbar / (r σ * (u σ) ^ 2)
    (∏ σ : Fin g, r σ = rbar ^ g) ∧
    (|∏ σ : Fin g, u σ| = 1 → ∏ σ : Fin g, b σ = 1) ∧
    (∀ (r_j rbar_j u_j r'_i rbar'_i u'_i P_2 T_ji : ℝ),
      r_j ≠ 0 → r'_i ≠ 0 → rbar'_i ≠ 0 → P_2 ≠ 0 → u_j ≠ 0 → u'_i ≠ 0 →
      (rbar_j / (P_2 ^ 2 * rbar'_i)) * |u_j⁻¹ * T_ji * u'_i| ^ 2 =
        ((rbar_j / (r_j * u_j ^ 2)) / (rbar'_i / (r'_i * u'_i ^ 2))) *
          (r_j / (P_2 ^ 2 * r'_i)) * |T_ji| ^ 2) := by
  intro tbar r rbar b
  have _ := hu
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
  have hprod_r : ∏ σ : Fin g, r σ = rbar ^ g := by
    simp only [r, rbar, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum, mul_pow, ← Real.exp_nat_mul]
    congr 2
    rw [Finset.sum_neg_distrib]
    simp only [tbar]
    field_simp [hg_ne]
  refine ⟨hprod_r, ?_, ?_⟩
  · intro hu_norm
    have hu_sq : (∏ σ : Fin g, u σ) ^ 2 = 1 := by
      rw [← sq_abs, hu_norm, one_pow]
    have hrbar_ne : rbar ^ g ≠ 0 := pow_ne_zero g (mul_ne_zero (ne_of_gt hr_base) (Real.exp_ne_zero _))
    calc ∏ σ : Fin g, b σ
        = (∏ _σ : Fin g, rbar) / ∏ σ : Fin g, (r σ * (u σ) ^ 2) := by
          simp only [b]; exact Finset.prod_div_distrib _ _
      _ = rbar ^ g / ((∏ σ : Fin g, r σ) * ∏ σ : Fin g, (u σ) ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib]
      _ = rbar ^ g / (rbar ^ g * (∏ σ : Fin g, u σ) ^ 2) := by
          rw [hprod_r, Finset.prod_pow]
      _ = 1 := by rw [hu_sq, mul_one, div_self hrbar_ne]
  · intro r_j rbar_j u_j r'_i rbar'_i u'_i P_2 T_ji hrj hri hrbi hP2 huj hui
    simp only [sq_abs]
    field_simp [hrj, hri, hrbi, hP2, huj, hui]

/-- **Proposition 3.5 Rational-Order Approximation (`TeX 1338–1348`):**
For `n > 0`, `q > 0`, and `a_n = n^{-70} ⌊n^{70} / √q + 1/2⌋`, we have
`|a_n √q - 1| ≤ √q / (2 n^{70})`. -/
theorem prop_mixed_approx_an_sqrt_q (n q : ℝ) (hn : 0 < n) (hq : 0 < q) :
    let a_n : ℝ := (n ^ (70 : ℕ))⁻¹ * (⌊n ^ (70 : ℕ) / Real.sqrt q + 1 / 2⌋ : ℝ)
    |a_n * Real.sqrt q - 1| ≤ Real.sqrt q / (2 * n ^ (70 : ℕ)) := by
  intro a_n
  set N70 : ℝ := n ^ (70 : ℕ)
  set sq : ℝ := Real.sqrt q
  have hN70_pos : 0 < N70 := pow_pos hn 70
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hq
  set x : ℝ := N70 / sq
  have hfl_lo : x - 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) := by
    have := Int.sub_one_lt_floor (x + 1 / 2)
    linarith
  have hfl_hi : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hdiff_abs : |(⌊x + 1 / 2⌋ : ℝ) - x| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hident : a_n * sq - 1 = ((⌊x + 1 / 2⌋ : ℝ) - x) * (sq / N70) := by
    simp only [a_n, x, N70, sq]
    field_simp [ne_of_gt hN70_pos, ne_of_gt hsq_pos]
  rw [hident, abs_mul, abs_of_pos (div_pos hsq_pos hN70_pos)]
  calc |(⌊x + 1 / 2⌋ : ℝ) - x| * (sq / N70)
      ≤ (1 / 2) * (sq / N70) :=
        mul_le_mul_of_nonneg_right hdiff_abs (le_of_lt (div_pos hsq_pos hN70_pos))
    _ = sq / (2 * N70) := by ring

/-- **Proposition 3.5 `3×3` Shear Conjugacy (`TeX 1353–1399`):**
For the orthogonal turn `L(x, z, y) = (-z, x, y)`, shear `U_σ = 1 - θ e_{31}`, primed shear
`U'_σ = 1 - θ e_{32}`, and diagonal rescaling `Δ_σ = diag(δ₀, δ₁, δ₂)` (`δ_i ≠ 0`), we have
`L Lᵀ = Lᵀ L = 1`, `U_σ⁻¹ = 1 + θ e_{31}`, `U'_σ = L U_σ Lᵀ`, `Δ'_σ = L Δ_σ Lᵀ = diag(δ₁, δ₀, δ₂)`,
and the exact conjugacy identity `Δ_σ U_σ⁻¹ Lᵀ U'_σ (Δ'_σ)⁻¹ = Lᵀ`. -/
theorem prop_mixed_shear_conjugacy (θ δ0 δ1 δ2 : ℝ)
    (h0 : δ0 ≠ 0) (h1 : δ1 ≠ 0) (h2 : δ2 ≠ 0) :
    let L : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
    let U : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; -θ, 0, 1]
    let Uinv : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; θ, 0, 1]
    let U' : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, -θ, 1]
    let Δ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![δ0, δ1, δ2]
    let Δ' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![δ1, δ0, δ2]
    let Δ'inv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![δ1⁻¹, δ0⁻¹, δ2⁻¹]
    L * Lᵀ = 1 ∧ Lᵀ * L = 1 ∧
    U * Uinv = 1 ∧ Uinv * U = 1 ∧
    L * U * Lᵀ = U' ∧
    L * Δ * Lᵀ = Δ' ∧
    Δ' * Δ'inv = 1 ∧
    Δ * Uinv * Lᵀ * U' * Δ'inv = Lᵀ := by
  intro L U Uinv U' Δ Δ' Δ'inv
  have hLLt : L * Lᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_three]
  have hLtL : Lᵀ * L = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_three]
  have hUU : U * Uinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_three]
  have hUinvU : Uinv * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_three]
  have hU' : L * U * Lᵀ = U' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, U, U', Matrix.mul_apply, Fin.sum_univ_three]
  have hΔ' : L * Δ * Lᵀ = Δ' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, Δ, Δ', Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three]
  have hΔ'inv : Δ' * Δ'inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Δ', Δ'inv, Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2]
  have hconj : Δ * Uinv * Lᵀ * U' * Δ'inv = Lᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, Uinv, U', Δ, Δ'inv, Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2]
  exact ⟨hLLt, hLtL, hUU, hUinvU, hU', hΔ', hΔ'inv, hconj⟩

/-- **Proposition 3.5 Simultaneous Repeat-Marker Invariance & Baseline Saving (`TeX 1419–1445`):**
1. From the exact integral identity `H * G * T' = P_2 • G'`, the simultaneous shift
   `(w, x) ↦ (w + h, x + t • T' h)` leaves `H G x - P_2 t • G' w` invariant.
2. For `P_2, N_0 > 0` and any `g : ℕ`, `W : ℝ`:
   `W * log(P_2^{6g} / N_0^{3g}) / 2 = (3g / 2) * W * log(P_2² / N_0)`. -/
theorem prop_mixed_repeat_marker_and_baseline
    {R : Type*} [CommRing R] {m : ℕ}
    (H G G' T' : Matrix (Fin m) (Fin m) R) (P_2R t : R)
    (hHGT : H * G * T' = P_2R • G') (x w h : Fin m → R)
    (g : ℕ) (W P_2 N_0 : ℝ) (hP2 : 0 < P_2) (hN0 : 0 < N_0) :
    (H.mulVec (G.mulVec (x + t • T'.mulVec h)) - P_2R • t • G'.mulVec (w + h) =
      H.mulVec (G.mulVec x) - P_2R • t • G'.mulVec w) ∧
    (W * Real.log (P_2 ^ (6 * g) / N_0 ^ (3 * g)) / 2 =
      (3 * (g : ℝ) / 2) * W * Real.log (P_2 ^ 2 / N_0)) := by
  constructor
  · have hlin : H.mulVec (G.mulVec (T'.mulVec h)) = P_2R • G'.mulVec h := by
      calc H.mulVec (G.mulVec (T'.mulVec h))
          = (H * G * T').mulVec h := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (P_2R • G').mulVec h := by rw [hHGT]
        _ = P_2R • G'.mulVec h := Matrix.smul_mulVec P_2R G' h
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, hlin]
    rw [smul_comm t P_2R (G'.mulVec h)]
    abel
  · have _ := hP2
    have _ := hN0
    have hpow : P_2 ^ (6 * g) / N_0 ^ (3 * g) = (P_2 ^ 2 / N_0) ^ (3 * g) := by
      rw [div_pow, ← pow_mul]
      congr 2
      ring
    rw [hpow, Real.log_pow]
    push_cast
    ring

/-- **Proposition 3.5 Discrete Dirichlet Path-Resistance & Midpoint Transfer (`TeX 1495–1560`):**
1. **Effective-Resistance Cauchy–Schwarz Bound:** along any path `δ_0, …, δ_k` with `δ_0 = 0` and
   positive edge conductances `w_j > 0`,
   `δ_k² ≤ (∑_j w_j⁻¹) · (∑_j w_j (δ_j - δ_{j+1})²)`.
2. **Dirichlet-Energy Terminal Bound:** if nonnegative variational residuals `R_i ≥ 0` and path
   energy satisfy `∑_i R_i + ½ ∑_j w_j (δ_j - δ_{j+1})² ≤ ΔV`, then
   `|δ_k| ≤ √(2 · (∑_j w_j⁻¹) · ΔV)`.
3. **Five-Setting Midpoint Distance Sandwich (`TeX 1554–1558`):**
   if `d_first = d_last` and `d_last - 6 / Q ≤ d_mid ≤ d_first + 6 / Q`, then
   `|d_mid - d_first| ≤ 6 / Q`. -/
theorem prop_mixed_path_resistance_and_midpoint
    {k : ℕ} (δ : Fin (k + 1) → ℝ) (hδ0 : δ 0 = 0)
    (w : Fin k → ℝ) (hw : ∀ j, 0 < w j)
    {ι : Type*} (S : Finset ι) (R : ι → ℝ) (hR : ∀ i ∈ S, 0 ≤ R i) (ΔV : ℝ)
    (d_first d_mid d_last Q : ℝ) :
    let R_path : ℝ := ∑ j : Fin k, (w j)⁻¹
    let E_path : ℝ := ∑ j : Fin k, w j * (δ j.castSucc - δ j.succ) ^ 2
    ((δ (Fin.last k)) ^ 2 ≤ R_path * E_path) ∧
    ((∑ i ∈ S, R i) + (1 / 2 : ℝ) * E_path ≤ ΔV →
      |δ (Fin.last k)| ≤ Real.sqrt (2 * R_path * ΔV)) ∧
    (d_first = d_last → d_last - 6 / Q ≤ d_mid → d_mid ≤ d_first + 6 / Q →
      |d_mid - d_first| ≤ 6 / Q) := by
  intro R_path E_path
  have htelescope_gen : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
      ∑ j : Fin n, (f j.castSucc - f j.succ) = f 0 - f (Fin.last n) := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hstep :
          ∑ i : Fin n, (f i.castSucc.castSucc - f i.castSucc.succ) =
            ∑ i : Fin n, (f i.castSucc.castSucc - f i.succ.castSucc) :=
        Finset.sum_congr rfl fun i _ => by rw [Fin.succ_castSucc]
      rw [hstep, ih (fun j => f j.castSucc)]
      have hsucc : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
      rw [hsucc, Fin.castSucc_zero]
      ring
  have htelescope : ∑ j : Fin k, (δ j.castSucc - δ j.succ) = -δ (Fin.last k) := by
    rw [htelescope_gen k δ, hδ0, zero_sub]
  have hcs : (δ (Fin.last k)) ^ 2 ≤ R_path * E_path := by
    let f : Fin k → ℝ := fun j => Real.sqrt (w j)⁻¹
    let g : Fin k → ℝ := fun j => Real.sqrt (w j) * (δ j.castSucc - δ j.succ)
    have hfg : ∑ j : Fin k, f j * g j = -δ (Fin.last k) := by
      rw [← htelescope]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpos : 0 < w j := hw j
      simp only [f, g]
      rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr (le_of_lt hpos)),
        inv_mul_cancel₀ (ne_of_gt hpos), Real.sqrt_one, one_mul]
    have hf2 : ∑ j : Fin k, (f j) ^ 2 = R_path := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Real.sq_sqrt (inv_nonneg.mpr (le_of_lt (hw j)))
    have hg2 : ∑ j : Fin k, (g j) ^ 2 = E_path := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [g, mul_pow, Real.sq_sqrt (le_of_lt (hw j))]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) f g
    rw [hfg, neg_sq, hf2, hg2] at hsq
    exact hsq
  refine ⟨hcs, ?_, ?_⟩
  · intro hdir
    have hRsum : 0 ≤ ∑ i ∈ S, R i := Finset.sum_nonneg hR
    have hE_le : E_path ≤ 2 * ΔV := by linarith
    have hRpath_nn : 0 ≤ R_path :=
      Finset.sum_nonneg fun j _ => inv_nonneg.mpr (le_of_lt (hw j))
    have hsq_le : (δ (Fin.last k)) ^ 2 ≤ 2 * R_path * ΔV := by
      calc (δ (Fin.last k)) ^ 2
          ≤ R_path * E_path := hcs
        _ ≤ R_path * (2 * ΔV) := mul_le_mul_of_nonneg_left hE_le hRpath_nn
        _ = 2 * R_path * ΔV := by ring
    calc |δ (Fin.last k)|
        = Real.sqrt ((δ (Fin.last k)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (2 * R_path * ΔV) := Real.sqrt_le_sqrt hsq_le
  · intro heq hlo hhi
    rw [abs_le]
    constructor <;> linarith

end BSDArtinCMRM.Proofs
