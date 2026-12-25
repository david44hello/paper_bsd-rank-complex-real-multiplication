-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.Blocks345Defs
public import BSDArtinCMRM.Proofs.GeometricSupportArithmetic
public import BSDArtinCMRM.Proofs.AnalyticBridge
public import BSDArtinCMRM.Proofs.AnalyticBridgeExtra
public import BSDArtinCMRM.Proofs.Prop64EKernel
public import BSDArtinCMRM.Proofs.Block5Sec64AlgebraSteps
public import BSDArtinCMRM.Proofs.Block5List2FinalSteps

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Classical

/-! ### Block 5 Part 4 (`Block5Sec64SupportSlope.lean`): Guarded Section 6.4 Support, Finite-Field Local Kernel (`Steps 2a–2b`), Uniform Clearing (`Step 3a`), & Slope Wiring (`TeX 3745–3889`)

Causally wires Steps `2a`, `2b`, and `3a` (`Block5Sec64AlgebraSteps`) alongside the Section 6.4
cutoff/Cauchy–Schwarz and prefix/drift guards:
1. **`prop64_guarded_slope_to_relation_bound_nonreal` & `_real` (with Step `3a`):**
   Constructs uniform `C_max ≥ 0` and single clearing integers `d_N` via
   `sec64_uniform_archimedean_and_bad_prime_clearing`, sets `C_slope := C_max + C_fin`, discharges
   all three `TeX 3870–3873` guards via `prop64_relation_cutoff_and_cauchy_schwarz`, and proves
   Eq. `(6.6)` via `prop_lower_bound_relation_limit`!
2. **`prop64_guarded_support_to_deg_one` (with Steps `2a` & `2b`):**
   Discharges `7/16` prefix + positive drift, **PROVES** `1 < f w v → κ w v = 0` from finite-field
   Frobenius unit (`sec64_finite_field_frobenius_unit`) + local kernel vanishing
   (`sec64_prime_field_multiplier_kappa_zero`), and proves `d = 1` via
   `prop64_field_of_def_forces_d_eq_one`!
-/

/-! ### Part 1: Guarded Nonreal & Real `k²`-Scaling Slope Deduction with Step `3a` (`TeX 3862–3889`) -/

/-- **Nonreal Guarded Section 6.4 Slope → Eq. `(6.6)` with Steps `3a` & `3b-1`:**
From separated normed section-module division & generic-injection Arakelov degree estimates
(`deg_left ≤ deg_right + log(d_N * X_pull)`), **DERIVES** uniform `C_max ≥ 0`, denominator-cleared
pullback cost `≤ (C_max + C_fin) * h_rel`, the slope inequality, and Eq. `(6.6)`! -/
theorem prop64_guarded_slope_to_relation_bound_nonreal
    {E H ι_arch ι_bad : Type} [Field E] [NumberField E] [Group H] [Fintype H] [Fintype ι_arch]
    (g r : ℕ) (a2 R_star eN normSq : ℝ)
    (ha2 : 0 < a2) (_hR_pos : 0 < R_star) (heN : 0 < eN) (hnorm : 0 ≤ normSq)
    (C_arch : ι_arch → ℝ) (S_bad : Finset ι_bad) (p_bad : ι_bad → ℕ)
    (hp_bad : ∀ i ∈ S_bad, 2 ≤ p_bad i) (C_fin : ℝ)
    (v : Fin r × H → E)
    (hV_pos : 0 < ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a))| ^ 2)
    (hslope_guarded :
      let s0 : ℕ := r * Fintype.card H
      let C0 : ℕ := 4 * (g + 1) * (g + 2)
      let V : ℝ := ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a))| ^ 2
      ∀ k : ℕ, 1 ≤ k →
        ∃ M_seq : ℕ → ℝ, Filter.Tendsto M_seq Filter.atTop Filter.atTop ∧
          ∀ᶠ n : ℕ in Filter.atTop,
            let h_rel : ℝ := 2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ)
            (4 * (s0 : ℝ) * eN < h_rel ∧
             h_rel * (2 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V)) ≤ M_seq n ∧
             (∀ τ : E →+* ℝ,
               ∑ i : Fin r, ∑ a : H, |τ ((k : E) * v (i, a))| ≤
                 Real.sqrt (s0 : ℝ) * Real.sqrt ((k : ℝ) ^ 2 * V))) →
            ∃ (e_bad : ι_bad → ℕ) (σ₀ : ι_arch) (X_pull deg_left deg_right : ℝ),
              (∑ i ∈ S_bad, (e_bad i : ℝ) * Real.log (p_bad i : ℝ)) ≤ C_fin * h_rel ∧
              0 < X_pull ∧ Real.log X_pull ≤ C_arch σ₀ * h_rel ∧
              -2 * (s0 : ℝ) * R_star * M_seq n ≤ deg_left ∧
              deg_right ≤ -(1 / 2 : ℝ) * a2 * h_rel * ((k : ℝ) ^ 2 * normSq) ∧
              deg_left ≤ deg_right +
                Real.log (((∏ i ∈ S_bad, (p_bad i) ^ (e_bad i) : ℕ) : ℝ) * X_pull)) :
    normSq ≤ 8 * ((r * Fintype.card H : ℕ) : ℝ) * ((4 * (g + 1) * (g + 2) : ℕ) : ℝ) * R_star *
      (∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a))| ^ 2) := by
  obtain ⟨C_max, hCmax_nn, hCmax_ge, hclear⟩ :=
    sec64_uniform_archimedean_and_bad_prime_clearing C_arch S_bad p_bad hp_bad C_fin
  set s0 : ℕ := r * Fintype.card H
  set C0 : ℕ := 4 * (g + 1) * (g + 2)
  set V : ℝ := ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a))| ^ 2
  have hC0_pos : 0 < C0 := by positivity
  refine (prop_lower_bound_relation_limit s0 C0 a2 R_star V normSq (C_max + C_fin)
    ha2 hV_pos hC0_pos hnorm).2 ?_
  intro k hk
  obtain ⟨M_seq, hM_top, hM_ev⟩ := hslope_guarded k hk
  refine ⟨M_seq, hM_top, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk2V_pos : 0 < (k : ℝ) ^ 2 * V := mul_pos (pow_pos hk_pos 2) hV_pos
  have hcard_eq : Fintype.card (Fin r × H) = s0 := by simp only [Fintype.card_prod, Fintype.card_fin, s0]
  let eIdx : Fin s0 ≃ Fin r × H := (Fintype.equivFinOfCardEq hcard_eq).symm
  let vk : (E →+* ℝ) → Fin s0 → ℝ := fun τ idx => τ ((k : E) * v (eIdx idx))
  have hcut := prop64_relation_cutoff_and_cauchy_schwarz g s0 a2 ((k : ℝ) ^ 2 * V) eN
    ha2 hk2V_pos heN vk
  have hV_eq : (k : ℝ) ^ 2 * V = ∑ τ' : E →+* ℝ, ∑ idx : Fin s0, (vk τ' idx) ^ 2 := by
    have hswap : V = ∑ τ' : E →+* ℝ, ∑ i : Fin r, ∑ a : H, |τ' (v (i, a))| ^ 2 := by
      dsimp only [V]
      calc ∑ i : Fin r, ∑ a : H, ∑ τ' : E →+* ℝ, |τ' (v (i, a))| ^ 2
          = ∑ i : Fin r, ∑ τ' : E →+* ℝ, ∑ a : H, |τ' (v (i, a))| ^ 2 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ τ' : E →+* ℝ, ∑ i : Fin r, ∑ a : H, |τ' (v (i, a))| ^ 2 := Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    have hprod_sum : ∑ idx : Fin s0, (vk τ' idx) ^ 2 =
        ∑ p : Fin r × H, (τ' ((k : E) * v p)) ^ 2 := Fintype.sum_equiv eIdx _ _ fun _ => rfl
    rw [hprod_sum, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [map_mul, map_natCast, sq_abs]; ring
  have hcs_all : ∀ τ : E →+* ℝ,
      ∑ i : Fin r, ∑ a : H, |τ ((k : E) * v (i, a))| ≤
        Real.sqrt (s0 : ℝ) * Real.sqrt ((k : ℝ) ^ 2 * V) := fun τ => by
    have h1 := hcut.2.2.2.2 hV_eq τ
    have hsum_eq : ∑ idx : Fin s0, |vk τ idx| = ∑ i : Fin r, ∑ a : H, |τ ((k : E) * v (i, a))| := by
      calc ∑ idx : Fin s0, |vk τ idx|
          = ∑ p : Fin r × H, |τ ((k : E) * v p)| := Fintype.sum_equiv eIdx _ _ fun _ => rfl
        _ = ∑ i : Fin r, ∑ a : H, |τ ((k : E) * v (i, a))| := Fintype.sum_prod_type _
    rwa [← hsum_eq]
  have hM_large : ∀ᶠ n : ℕ in Filter.atTop,
      4 * (s0 : ℝ) * eN < 2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ) :=
    hM_top.eventually hcut.2.1
  filter_upwards [hM_ev, hM_large] with n hn hgt
  obtain ⟨e_bad, σ₀, X_pull, deg_left, deg_right, he_bad, hX_pos, hX_log, hleft, hright, hdeg_le⟩ :=
    hn ⟨hgt, hcut.2.2.1 (M_seq n), hcs_all⟩
  have hh_nn : 0 ≤ 2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ) := by
    have h4 : (0 : ℝ) ≤ 4 * (s0 : ℝ) * eN := by positivity
    linarith
  have hpull_cost :=
    (hclear _ hh_nn e_bad he_bad).2.2.2 σ₀ X_pull hX_pos hX_log
  linarith

/-- **Real-Character Guarded Section 6.4 Slope → Eq. `(6.6)` with Steps `3a` & `3b-1`.** -/
theorem prop64_guarded_slope_to_relation_bound_real
    {E ι_arch ι_bad : Type} [Field E] [NumberField E] [Fintype ι_arch]
    (g r : ℕ) (a2 R_star eN normSq : ℝ)
    (ha2 : 0 < a2) (_hR_pos : 0 < R_star) (heN : 0 < eN) (hnorm : 0 ≤ normSq)
    (C_arch : ι_arch → ℝ) (S_bad : Finset ι_bad) (p_bad : ι_bad → ℕ)
    (hp_bad : ∀ i ∈ S_bad, 2 ≤ p_bad i) (C_fin : ℝ)
    (v : Fin r → E)
    (hV_pos : 0 < ∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i)| ^ 2)
    (hslope_guarded :
      let C0 : ℕ := 4 * (g + 1) * (g + 2)
      let V : ℝ := ∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i)| ^ 2
      ∀ k : ℕ, 1 ≤ k →
        ∃ M_seq : ℕ → ℝ, Filter.Tendsto M_seq Filter.atTop Filter.atTop ∧
          ∀ᶠ n : ℕ in Filter.atTop,
            let h_rel : ℝ := 2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ)
            (4 * (r : ℝ) * eN < h_rel ∧
             h_rel * (2 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V)) ≤ M_seq n ∧
             (∀ τ : E →+* ℝ,
               ∑ i : Fin r, |τ ((k : E) * v i)| ≤
                 Real.sqrt (r : ℝ) * Real.sqrt ((k : ℝ) ^ 2 * V))) →
            ∃ (e_bad : ι_bad → ℕ) (σ₀ : ι_arch) (X_pull deg_left deg_right : ℝ),
              (∑ i ∈ S_bad, (e_bad i : ℝ) * Real.log (p_bad i : ℝ)) ≤ C_fin * h_rel ∧
              0 < X_pull ∧ Real.log X_pull ≤ C_arch σ₀ * h_rel ∧
              -2 * (r : ℝ) * R_star * M_seq n ≤ deg_left ∧
              deg_right ≤ -(1 / 2 : ℝ) * a2 * h_rel * ((k : ℝ) ^ 2 * normSq) ∧
              deg_left ≤ deg_right +
                Real.log (((∏ i ∈ S_bad, (p_bad i) ^ (e_bad i) : ℕ) : ℝ) * X_pull)) :
    normSq ≤ 8 * (r : ℝ) * ((4 * (g + 1) * (g + 2) : ℕ) : ℝ) * R_star *
      (∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i)| ^ 2) := by
  obtain ⟨C_max, hCmax_nn, hCmax_ge, hclear⟩ :=
    sec64_uniform_archimedean_and_bad_prime_clearing C_arch S_bad p_bad hp_bad C_fin
  set C0 : ℕ := 4 * (g + 1) * (g + 2)
  set V : ℝ := ∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i)| ^ 2
  have hC0_pos : 0 < C0 := by positivity
  refine (prop_lower_bound_relation_limit r C0 a2 R_star V normSq (C_max + C_fin)
    ha2 hV_pos hC0_pos hnorm).2 ?_
  intro k hk
  obtain ⟨M_seq, hM_top, hM_ev⟩ := hslope_guarded k hk
  refine ⟨M_seq, hM_top, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk2V_pos : 0 < (k : ℝ) ^ 2 * V := mul_pos (pow_pos hk_pos 2) hV_pos
  let vk : (E →+* ℝ) → Fin r → ℝ := fun τ i => τ ((k : E) * v i)
  have hcut := prop64_relation_cutoff_and_cauchy_schwarz g r a2 ((k : ℝ) ^ 2 * V) eN
    ha2 hk2V_pos heN vk
  have hV_eq : (k : ℝ) ^ 2 * V = ∑ τ' : E →+* ℝ, ∑ i : Fin r, (vk τ' i) ^ 2 := by
    have hswap : V = ∑ τ' : E →+* ℝ, ∑ i : Fin r, |τ' (v i)| ^ 2 := Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [vk]; rw [map_mul, map_natCast, sq_abs]; ring
  have hcs_all : ∀ τ : E →+* ℝ,
      ∑ i : Fin r, |τ ((k : E) * v i)| ≤ Real.sqrt (r : ℝ) * Real.sqrt ((k : ℝ) ^ 2 * V) :=
    hcut.2.2.2.2 hV_eq
  have hM_large : ∀ᶠ n : ℕ in Filter.atTop,
      4 * (r : ℝ) * eN < 2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ) :=
    hM_top.eventually hcut.2.1
  filter_upwards [hM_ev, hM_large] with n hn hgt
  obtain ⟨e_bad, σ₀, X_pull, deg_left, deg_right, he_bad, hX_pos, hX_log, hleft, hright, hdeg_le⟩ :=
    hn ⟨hgt, hcut.2.2.1 (M_seq n), hcs_all⟩
  have hh_nn : 0 ≤ 2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ) := by
    have h4 : (0 : ℝ) ≤ 4 * (r : ℝ) * eN := by positivity
    linarith
  have hpull_cost :=
    (hclear _ hh_nn e_bad he_bad).2.2.2 σ₀ X_pull hX_pos hX_log
  linarith

/-! ### Part 2: Guarded Section 6.4 Support & Finite-Field Local Kernel Vanishing (`Steps 2a–2b`, `TeX 3745–3850`) -/

/-- **Guarded Section 6.4 Support + Steps `2a`–`2b` (`prop64_guarded_support_to_deg_one`):**
Discharges `7/16` prefix rank + positive binary-form drift, **PROVES** `1 < f w v → κ w v = 0`
from finite-field Frobenius unit (`sec64_finite_field_frobenius_unit`) + local kernel vanishing
(`sec64_prime_field_multiplier_kappa_zero`), and proves **`d = 1`**! -/
theorem prop64_guarded_support_to_deg_one
    {α γ β : Type}
    (T : Finset α) (hT : T.Nonempty) (s : α → ℝ) (hs_le : ∀ i ∈ T, s i ≤ 0)
    (β_p D1 b_p ε_p : ℝ) (hβ : 0 < β_p) (hD1 : 0 < D1) (hb : 0 < b_p) (hε : 0 ≤ ε_p)
    (hε_small : ε_p + 4 * ε_p / β_p ≤ β_p / 4)
    (havg : -(2 * β_p + ε_p + 4 * ε_p / β_p) * D1 * b_p ≤ ((T.card : ℝ)⁻¹) * ∑ i ∈ T, s i)
    (a1 N_dr ρ_dr : ℝ) (ha1 : 0 < a1) (hN_dr : 1 ≤ N_dr) (hρ_dr : 0 < ρ_dr)
    (Q_seq : ℕ → Finset ℕ)
    (hQ_top : Filter.Tendsto (fun n => ∑ q ∈ Q_seq n, Real.log (q : ℝ) / (q : ℝ))
      Filter.atTop Filter.atTop)
    (h d : ℕ) (hh : 1 ≤ h) (hd : 1 ≤ d)
    (π_P π_Pa : ℝ → ℝ) (C_excl : ℝ) (hC_nn : 0 ≤ C_excl)
    (hπ_top : Filter.Tendsto π_P Filter.atTop Filter.atTop)
    (hratio : Filter.Tendsto (fun x => π_Pa x / π_P x) Filter.atTop (nhds 1))
    (hlocal_guarded :
      let S_pref := T.filter (fun i => -(4 * β_p * D1 * b_p) ≤ s i)
      let b' : ℝ := (Nat.ceil (10 * N_dr / ρ_dr) : ℝ)
      let drift : ℝ := (98 / 100 : ℝ) * ρ_dr / (a1 * b' * N_dr) - 2 / (a1 * b' ^ 2)
      ((7 / 16 : ℝ) * (T.card : ℝ) ≤ (S_pref.card : ℝ) ∧
       0 < drift ∧
       (∀ Thr : ℝ, ∃ n : ℕ, Thr < drift * ∑ q ∈ Q_seq n, Real.log (q : ℝ) / (q : ℝ))) →
      ∀ᶠ x in Filter.atTop,
        ∃ (W_x : Finset γ) (P_w : γ → Finset β) (f : γ → β → ℕ) (κ : γ → β → ℝ),
          (∀ w ∈ W_x,
            (∀ v ∈ P_w w, 1 ≤ f w v) ∧
            (∑ v ∈ P_w w, f w v = h * d) ∧
            (∀ v ∈ P_w w, 0 ≤ κ w v ∧ κ w v ≤ 1) ∧
            (∀ v ∈ P_w w, 1 < f w v →
              ∃ (k_res K_res V_loc M_v : Type) (_ : Field k_res) (_ : Fintype k_res)
                (_ : Field K_res) (_ : Algebra k_res K_res) (_ : FiniteDimensional k_res K_res)
                (_ : AddCommGroup V_loc) (_ : Module K_res V_loc) (_ : FiniteDimensional K_res V_loc)
                (_ : AddCommGroup M_v) (_ : Module K_res M_v)
                (α_bar : K_res) (ι_v : V_loc →ₗ[K_res] M_v),
                Module.finrank k_res K_res = f w v ∧
                Algebra.adjoin k_res ({α_bar} : Set K_res) = ⊤ ∧
                Function.Injective ι_v ∧
                κ w v = (Module.finrank K_res
                  (LinearMap.ker ((LinearMap.lsmul K_res M_v
                    (α_bar ^ Fintype.card k_res - α_bar)).comp ι_v)) : ℝ) /
                  (Module.finrank K_res V_loc : ℝ)) ∧
            (98 / 100 : ℝ) ≤ (((h * d : ℕ) : ℝ)⁻¹) * ∑ v ∈ P_w w, (f w v : ℝ) * κ w v) ∧
          π_P x ≤ (h : ℝ) * (W_x.card : ℝ) + C_excl ∧
          (∑ w ∈ W_x, (((P_w w).filter (fun v => f w v = 1)).card : ℝ)) ≤ π_Pa x) :
    d = 1 := by
  have hpref := prop64_prefix_cut_rank_bound T hT s hs_le β_p D1 b_p ε_p hβ hD1 hb hε hε_small havg
  have hdrift := prop64_binary_form_prime_sum_positivity a1 N_dr ρ_dr ha1 hN_dr hρ_dr
  have hlocal_raw := hlocal_guarded ⟨hpref.1, hdrift.2.1, hdrift.2.2 Q_seq hQ_top⟩
  refine prop64_field_of_def_forces_d_eq_one (γ := γ) (β := β) h d hh hd π_P π_Pa C_excl hC_nn hπ_top hratio ?_
  filter_upwards [hlocal_raw] with x hx
  obtain ⟨W_x, P_w, f, κ, hw_all, hπ_le, hsum_le⟩ := hx
  refine ⟨W_x, P_w, f, κ, fun w hw => ?_, hπ_le, hsum_le⟩
  obtain ⟨hf_ge1, hf_sum, hκ_bd, hκ_res, h98⟩ := hw_all w hw
  refine ⟨hf_ge1, hf_sum, hκ_bd, fun v hv hfv => ?_, h98⟩
  obtain ⟨k_res, K_res, V_loc, M_v, _, _, _, _, _, _, _, _, _, _, α_bar, ι_v,
    hdeg_eq, hgen, hι_inj, hκ_eq⟩ := hκ_res v hv hfv
  have hu : IsUnit (α_bar ^ Fintype.card k_res - α_bar) :=
    (sec64_finite_field_frobenius_unit (hdeg_eq.symm ▸ hfv) α_bar hgen).2
  have hzero := (sec64_prime_field_multiplier_kappa_zero _ hu ι_v hι_inj).2
  exact hκ_eq.trans hzero

/-- **Actual Coordinate-Ratio Field Descent for `Q` (`Step 2c-2`, `TeX 3826–3848`):**
Links `Y : Fin l₀ → K_alg` (`Y j₀ ≠ 0`) directly to the field extension degrees
`[P_base(Y j / Y j₀) : P_base]` (`j ≠ j₀`), proves every degree equals `1` from guarded support +
good-reduction Frobenius-unit local kernel vanishing + prime counts, and deduces actual field
descent `∀ j, ∃ c : P_base, algebraMap P_base K_alg c = Y j / Y j₀` via `step_2c1`! -/
theorem prop64_guarded_support_to_field_descent
    {α γ β P_base K_alg : Type} [Field P_base] [Field K_alg] [Algebra P_base K_alg]
    {l₀ : ℕ} (Y : Fin l₀ → K_alg) (j₀ : Fin l₀) (hj₀ : Y j₀ ≠ 0)
    (hfin : ∀ j : Fin l₀,
      FiniteDimensional P_base (IntermediateField.adjoin P_base ({Y j / Y j₀} : Set K_alg)))
    (T : Finset α) (hT : T.Nonempty) (s : α → ℝ) (hs_le : ∀ i ∈ T, s i ≤ 0)
    (β_p D1 b_p ε_p : ℝ) (hβ : 0 < β_p) (hD1 : 0 < D1) (hb : 0 < b_p) (hε : 0 ≤ ε_p)
    (hε_small : ε_p + 4 * ε_p / β_p ≤ β_p / 4)
    (havg : -(2 * β_p + ε_p + 4 * ε_p / β_p) * D1 * b_p ≤ ((T.card : ℝ)⁻¹) * ∑ i ∈ T, s i)
    (a1 N_dr ρ_dr : ℝ) (ha1 : 0 < a1) (hN_dr : 1 ≤ N_dr) (hρ_dr : 0 < ρ_dr)
    (Q_seq : ℕ → Finset ℕ)
    (hQ_top : Filter.Tendsto (fun n => ∑ q ∈ Q_seq n, Real.log (q : ℝ) / (q : ℝ))
      Filter.atTop Filter.atTop)
    (h : ℕ) (hh : 1 ≤ h)
    (π_P : ℝ → ℝ) (π_Pa : Fin l₀ → ℝ → ℝ) (C_excl : Fin l₀ → ℝ) (hC_nn : ∀ j, 0 ≤ C_excl j)
    (hπ_top : Filter.Tendsto π_P Filter.atTop Filter.atTop)
    (hratio : ∀ j, Filter.Tendsto (fun x => π_Pa j x / π_P x) Filter.atTop (nhds 1))
    (hlocal_guarded : ∀ j : Fin l₀, j ≠ j₀ →
      let d_j : ℕ :=
        Module.finrank P_base (IntermediateField.adjoin P_base ({Y j / Y j₀} : Set K_alg))
      let S_pref := T.filter (fun i => -(4 * β_p * D1 * b_p) ≤ s i)
      let b' : ℝ := (Nat.ceil (10 * N_dr / ρ_dr) : ℝ)
      let drift : ℝ := (98 / 100 : ℝ) * ρ_dr / (a1 * b' * N_dr) - 2 / (a1 * b' ^ 2)
      ((7 / 16 : ℝ) * (T.card : ℝ) ≤ (S_pref.card : ℝ) ∧
       0 < drift ∧
       (∀ Thr : ℝ, ∃ n : ℕ, Thr < drift * ∑ q ∈ Q_seq n, Real.log (q : ℝ) / (q : ℝ))) →
      ∀ᶠ x in Filter.atTop,
        ∃ (W_x : Finset γ) (P_w : γ → Finset β) (f : γ → β → ℕ) (κ : γ → β → ℝ),
          (∀ w ∈ W_x,
            (∀ v ∈ P_w w, 1 ≤ f w v) ∧
            (∑ v ∈ P_w w, f w v = h * d_j) ∧
            (∀ v ∈ P_w w, 0 ≤ κ w v ∧ κ w v ≤ 1) ∧
            (∀ v ∈ P_w w, 1 < f w v →
              ∃ (k_res K_res V_loc M_v : Type) (_ : Field k_res) (_ : Fintype k_res)
                (_ : Field K_res) (_ : Algebra k_res K_res) (_ : FiniteDimensional k_res K_res)
                (_ : AddCommGroup V_loc) (_ : Module K_res V_loc) (_ : FiniteDimensional K_res V_loc)
                (_ : AddCommGroup M_v) (_ : Module K_res M_v)
                (α_bar : K_res) (ι_v : V_loc →ₗ[K_res] M_v),
                Module.finrank k_res K_res = f w v ∧
                Algebra.adjoin k_res ({α_bar} : Set K_res) = ⊤ ∧
                Function.Injective ι_v ∧
                κ w v = (Module.finrank K_res
                  (LinearMap.ker ((LinearMap.lsmul K_res M_v
                    (α_bar ^ Fintype.card k_res - α_bar)).comp ι_v)) : ℝ) /
                  (Module.finrank K_res V_loc : ℝ)) ∧
            (98 / 100 : ℝ) ≤ (((h * d_j : ℕ) : ℝ)⁻¹) * ∑ v ∈ P_w w, (f w v : ℝ) * κ w v) ∧
          π_P x ≤ (h : ℝ) * (W_x.card : ℝ) + C_excl j ∧
          (∑ w ∈ W_x, (((P_w w).filter (fun v => f w v = 1)).card : ℝ)) ≤ π_Pa j x) :
    ∀ j : Fin l₀, ∃ c : P_base, algebraMap P_base K_alg c = Y j / Y j₀ := by
  have hdeg_one : ∀ j : Fin l₀, j ≠ j₀ →
      Module.finrank P_base (IntermediateField.adjoin P_base ({Y j / Y j₀} : Set K_alg)) = 1 := by
    intro j hj
    have : FiniteDimensional P_base (IntermediateField.adjoin P_base ({Y j / Y j₀} : Set K_alg)) :=
      hfin j
    have hd_pos : 1 ≤ Module.finrank P_base (IntermediateField.adjoin P_base ({Y j / Y j₀} : Set K_alg)) :=
      Module.finrank_pos
    exact prop64_guarded_support_to_deg_one T hT s hs_le β_p D1 b_p ε_p hβ hD1 hb hε hε_small havg
      a1 N_dr ρ_dr ha1 hN_dr hρ_dr Q_seq hQ_top h _ hh hd_pos π_P (π_Pa j) (C_excl j) (hC_nn j)
      hπ_top (hratio j) (hlocal_guarded j hj)
  exact step_2c1_power_margin_pencil_minor_field_descent.{0, 0, 0, 0}.2.2 Y j₀ hj₀ hdeg_one

end BSDArtinCMRM.Proofs
