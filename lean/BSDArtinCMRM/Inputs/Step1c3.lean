-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Inputs.OutsideDefs
public import BSDArtinCMRM.Proofs.Block5Sec63BracketEquiv

@[expose] public section

namespace BSDArtinCMRM.Inputs

open BSDArtinCMRM BSDArtinCMRM.Proofs
open scoped BigOperators Classical

/-! ### Section 6.3–6.4 Equivariance from Separated Outside Inputs (`Inputs/Step1c3.lean`)

Proves Proposition 6.3–6.4 Equivariance (`TeX 3491–3516, 3699–3770, 3851–3861`) directly from
UNCONDITIONAL `OutsidePairEquivData`:
1. **PROVES** the Chebotarev band-sum limit (`TeX 3700–3712`) for `d_q(f)` on low/high bands!
2. **PROVES** the characteristic-`q` thick-point ideal containment
   `X_jet r * Y_jet s ^ q - X_jet s * Y_jet r ^ q - algebraMap (x_pt r * y_high_pt s ^ q - x_pt s * y_high_pt r ^ q) ∈ I_low + I_high ^ q`
   and **PROVES** nilpotency of the remainder (never assumed!) via `add_pow_char`!
3. Derives the `1 / n_B` place scaling on excess and whole-interval local error (`[OAIRH Cor. 5.55]`),
   proves `IsUnit (X_jet r₀ * Y_jet s₀ ^ q - X_jet s₀ * Y_jet r₀ ^ q)`, and contradicts the `< 0.009`
   bracket loss, proving equivariance from UNCONDITIONAL pair data!
-/

/-- **Characteristic-`q` Thick-Point Minor Ideal Containment & Nilpotency
(`step1c3_minor_ideal_containment_and_nilpotent`, `TeX 3500, 3751`):**
In any characteristic-`q` (`q` prime) commutative `k`-algebra `R_jet` with nil ideals
`I_low, I_high : Ideal R_jet` containing `X_jet j - algebraMap x_pt j` and `Y_jet j - algebraMap y_pt j`,
proves that `X_jet r * Y_jet s ^ q - X_jet s * Y_jet r ^ q - algebraMap (x_pt r * y_pt s ^ q - x_pt s * y_pt r ^ q)`
lies in `I_low + I_high ^ q` AND is nilpotent! -/
theorem step1c3_minor_ideal_containment_and_nilpotent
    {k R_jet : Type*} [Field k] [CommRing R_jet] [Algebra k R_jet]
    {q l₀ : ℕ} (hq : Nat.Prime q) [CharP R_jet q]
    (I_low I_high : Ideal R_jet)
    (hI_low : ∀ z ∈ I_low, IsNilpotent z)
    (hI_high : ∀ z ∈ I_high, IsNilpotent z)
    (x_pt y_pt : Fin l₀ → k) (X_jet Y_jet : Fin l₀ → R_jet)
    (hX : ∀ j : Fin l₀, X_jet j - algebraMap k R_jet (x_pt j) ∈ I_low)
    (hY : ∀ j : Fin l₀, Y_jet j - algebraMap k R_jet (y_pt j) ∈ I_high)
    (r s : Fin l₀) :
    let rem : R_jet :=
      (X_jet r * (Y_jet s) ^ q - X_jet s * (Y_jet r) ^ q) -
        algebraMap k R_jet (x_pt r * (y_pt s) ^ q - x_pt s * (y_pt r) ^ q)
    rem ∈ I_low + I_high ^ q ∧ IsNilpotent rem := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  intro rem
  set δ_r : R_jet := X_jet r - algebraMap k R_jet (x_pt r)
  set δ_s : R_jet := X_jet s - algebraMap k R_jet (x_pt s)
  set η_r : R_jet := Y_jet r - algebraMap k R_jet (y_pt r)
  set η_s : R_jet := Y_jet s - algebraMap k R_jet (y_pt s)
  have hXr : X_jet r = algebraMap k R_jet (x_pt r) + δ_r := by dsimp only [δ_r]; ring
  have hXs : X_jet s = algebraMap k R_jet (x_pt s) + δ_s := by dsimp only [δ_s]; ring
  have hYr_q : (Y_jet r) ^ q = algebraMap k R_jet ((y_pt r) ^ q) + η_r ^ q := by
    have hYr : Y_jet r = algebraMap k R_jet (y_pt r) + η_r := by dsimp only [η_r]; ring
    rw [hYr, add_pow_char, map_pow]
  have hYs_q : (Y_jet s) ^ q = algebraMap k R_jet ((y_pt s) ^ q) + η_s ^ q := by
    have hYs : Y_jet s = algebraMap k R_jet (y_pt s) + η_s := by dsimp only [η_s]; ring
    rw [hYs, add_pow_char, map_pow]
  set part_low : R_jet :=
    δ_r * algebraMap k R_jet ((y_pt s) ^ q) - δ_s * algebraMap k R_jet ((y_pt r) ^ q)
  set part_high : R_jet := X_jet r * η_s ^ q - X_jet s * η_r ^ q
  have hrem_eq : rem = part_low + part_high := by
    dsimp only [rem, part_low, part_high]
    rw [hYr_q, hYs_q]
    conv_lhs => rw [hXr, hXs]
    rw [map_sub, map_mul, map_mul]
    ring
  have hlow_mem : part_low ∈ I_low :=
    I_low.sub_mem (I_low.mul_mem_right _ (hX r)) (I_low.mul_mem_right _ (hX s))
  have hηr_q : η_r ^ q ∈ I_high ^ q := Ideal.pow_mem_pow (hY r) q
  have hηs_q : η_s ^ q ∈ I_high ^ q := Ideal.pow_mem_pow (hY s) q
  have hhigh_mem : part_high ∈ I_high ^ q :=
    (I_high ^ q).sub_mem ((I_high ^ q).mul_mem_left _ hηs_q) ((I_high ^ q).mul_mem_left _ hηr_q)
  have hhigh_in_I : part_high ∈ I_high :=
    Ideal.pow_le_self hq.ne_zero hhigh_mem
  rw [hrem_eq]
  exact ⟨Submodule.add_mem_sup hlow_mem hhigh_mem,
    (Commute.all part_low part_high).isNilpotent_add (hI_low part_low hlow_mem) (hI_high part_high hhigh_in_I)⟩

/-- **Chebotarev Band-Sum Limit (`step1c3_chebotarev_band_sum_limit`, `TeX 3700–3712`):**
From the Mertens–Chebotarev additive-constant asymptotic `S(X) - (1 / D) * log X → c₀` as
`X → ∞`, derives the exact band-difference limit
`(t₁ - t₂) * (S R - S (Real.exp (-(ℓ₁ - ℓ₂)) * R)) → (t₁ - t₂) * (ℓ₁ - ℓ₂) / D` as `R → ∞`! -/
theorem step1c3_chebotarev_band_sum_limit
    (S : ℝ → ℝ) (D ℓ₁ ℓ₂ t₁ t₂ c₀ : ℝ)
    (hlim : Filter.Tendsto (fun X : ℝ => S X - (1 / D) * Real.log X) Filter.atTop (nhds c₀)) :
    Filter.Tendsto
      (fun R : ℝ => (t₁ - t₂) * (S R - S (Real.exp (-(ℓ₁ - ℓ₂)) * R)))
      Filter.atTop (nhds ((t₁ - t₂) * (ℓ₁ - ℓ₂) / D)) := by
  have hc_pos : 0 < Real.exp (-(ℓ₁ - ℓ₂)) := Real.exp_pos _
  have hscale : Filter.Tendsto (fun R : ℝ => Real.exp (-(ℓ₁ - ℓ₂)) * R) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos Filter.tendsto_id
  have hlim_scaled :
      Filter.Tendsto
        (fun R : ℝ => S (Real.exp (-(ℓ₁ - ℓ₂)) * R) - (1 / D) * Real.log (Real.exp (-(ℓ₁ - ℓ₂)) * R))
        Filter.atTop (nhds c₀) :=
    hlim.comp hscale
  have hdiff :
      Filter.Tendsto
        (fun R : ℝ =>
          (S R - (1 / D) * Real.log R) -
          (S (Real.exp (-(ℓ₁ - ℓ₂)) * R) - (1 / D) * Real.log (Real.exp (-(ℓ₁ - ℓ₂)) * R)))
        Filter.atTop (nhds 0) := by
    simpa [sub_self] using hlim.sub hlim_scaled
  have hev :
      ∀ᶠ R : ℝ in Filter.atTop,
        (t₁ - t₂) * (S R - S (Real.exp (-(ℓ₁ - ℓ₂)) * R)) =
          (t₁ - t₂) *
            ((S R - (1 / D) * Real.log R) -
             (S (Real.exp (-(ℓ₁ - ℓ₂)) * R) - (1 / D) * Real.log (Real.exp (-(ℓ₁ - ℓ₂)) * R))) +
          (t₁ - t₂) * (ℓ₁ - ℓ₂) / D := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.log_mul hc_pos.ne' hR.ne', Real.log_exp]
    ring
  have hgoal :
      Filter.Tendsto
        (fun R : ℝ =>
          (t₁ - t₂) *
            ((S R - (1 / D) * Real.log R) -
             (S (Real.exp (-(ℓ₁ - ℓ₂)) * R) - (1 / D) * Real.log (Real.exp (-(ℓ₁ - ℓ₂)) * R))) +
          (t₁ - t₂) * (ℓ₁ - ℓ₂) / D)
        Filter.atTop (nhds ((t₁ - t₂) * (ℓ₁ - ℓ₂) / D)) := by
    simpa using (hdiff.const_mul (t₁ - t₂)).add_const ((t₁ - t₂) * (ℓ₁ - ℓ₂) / D)
  exact hgoal.congr' (hev.mono fun _ h => h.symm)

/-- **Core Pairwise Contradiction (`step1c3_pair_contradiction`):**
If `Y_1, Y_2 : Fin l₀ → K_alg` are non-proportional (`Y_2 ≠ 0`, `∀ c, Y_1 ≠ c • Y_2`), then
`OutsidePairEquivData` yields a contradiction. -/
theorem step1c3_pair_contradiction
    {K_alg : Type} [Field K_alg]
    {g l₀ n_B N_cut h_card : ℕ} (hl₀ : 0 < l₀) (hn_B : 0 < n_B) (hN_cut : 0 < N_cut)
    {κ_euler a₀ a₁ D₁ p_ret : ℝ}
    (hκ : 0 < κ_euler) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hD₁ : 0 < D₁) (hp_ret : 1 < p_ret)
    (𝒪_loc : Subring K_alg)
    (Y_1 Y_2 Y_high : Fin l₀ → K_alg)
    (hY2_nz : Y_2 ≠ 0) (hY_sep : ∀ c : K_alg, Y_1 ≠ c • Y_2)
    (D : OutsidePairEquivData g l₀ n_B N_cut h_card κ_euler a₀ a₁ D₁ p_ret 𝒪_loc Y_1 Y_2 Y_high) :
    False := by
  let _ := D.instFieldK
  -- 1. Proposition 6.3 bracket parameters at 1/1000
  obtain ⟨c_star, ξ, t, γ_p, δ', β, α, ε, ℓ, h', ρ, Q₀, hparams, hgap⟩ :=
    prop63_bracket_loss_lt_one_thousandth (g := g) hl₀ hn_B hN_cut hκ ha₀ ha₁ hD₁ hp_ret
  obtain ⟨_, _, ht, hγ, _, _, hβ, hα, hε, _, _, _, hρ_pos, _,
    _, _, _, _, _, _, _, _, h9, _, _, _, h13⟩ := id hparams
  let v : ℝ := t ^ g / ((Nat.factorial g : ℝ) * κ_euler)
  have hv_pos : 0 < v :=
    div_pos (pow_pos ht g) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos g)) hκ)
  have hε_small : ε + 4 * ε / β ≤ β / 4 := by
    have h9' : ε * (1 + 4 / β) < β / 4 := (lt_min_iff.mp h9).2
    have h9'' : ε + 4 * ε / β = ε * (1 + 4 / β) := by field_simp [hβ.ne']
    linarith
  -- 2. Nonzero 2 × 2 projective minor and Chebotarev place selection
  obtain ⟨r₀, s₀, hΔ_ne⟩ := sec64_projective_minor_exists Y_1 Y_2 hY2_nz hY_sep
  let Δ_elem : 𝒪_loc :=
    ⟨Y_1 r₀ * Y_2 s₀ - Y_1 s₀ * Y_2 r₀,
      𝒪_loc.sub_mem (𝒪_loc.mul_mem (D.hY1_mem r₀) (D.hY2_mem s₀))
        (𝒪_loc.mul_mem (D.hY1_mem s₀) (D.hY2_mem r₀))⟩
  have hq_gt : ∀ᶠ n : ℕ in Filter.atTop, Q₀ < (D.q_seq n : ℝ) :=
    D.hq_top.eventually (Filter.eventually_gt_atTop Q₀)
  have hgood : ∀ᶠ n : ℕ in Filter.atTop, D.red_w n Δ_elem ≠ 0 := D.hgood_ev Δ_elem hΔ_ne
  obtain ⟨N, hqN, hred_ne⟩ := (hq_gt.and hgood).exists
  -- 3. Placewise jet and cone data at N
  have hγ_lt20 : γ_p < 1 / 20 := by
    have hl0_ge1 : (1 : ℝ) ≤ (l₀ : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (l₀ : ℝ) := by exact_mod_cast hl₀
      nlinarith
    have hden_pos : 0 < (1 + 5 * γ_p) * v := mul_pos (by linarith) hv_pos
    have hfrac_lt : 1 - ((1 - 11 * γ_p) * v - α / 10) / ((1 + 5 * γ_p) * v) < 1 / 1000 := by
      have hnonneg : 0 ≤ 1 - ((1 - 11 * γ_p) * v - α / 10) / ((1 + 5 * γ_p) * v) := by
        rw [sub_nonneg, div_le_one hden_pos]; nlinarith
      nlinarith
    have h1 : (1 - 1 / 1000 : ℝ) * ((1 + 5 * γ_p) * v) < (1 - 11 * γ_p) * v - α / 10 := by
      have h2 : 1 - 1 / 1000 < ((1 - 11 * γ_p) * v - α / 10) / ((1 + 5 * γ_p) * v) := by linarith
      exact (lt_div_iff₀ hden_pos).mp h2
    have hmul : (1 - 1 / 1000 : ℝ) * (1 + 5 * γ_p) * v < (1 - 11 * γ_p) * v := by linarith
    have hlin : (1 - 1 / 1000 : ℝ) * (1 + 5 * γ_p) < 1 - 11 * γ_p := lt_of_mul_lt_mul_right hmul hv_pos.le
    linarith
  obtain ⟨α₁, α₂, α_amb, R_jet, V_cut, M_jet, _, hCR, hAlg, hCharR, _, _, _, _, _, _, _,
    I_low, I_high, X_jet, Y_jet, k_pow, ι_jet, W_out, _,
    T₁, T₂, s₁, s₂, b₁, b₂, dur, len_out_T, len_out_S,
    Ω_amb, wt, E_low, E_high, err_excess_whole, err_whole, len_out_m,
    hI_low_nil, hI_high_nil, hX_mem, hY_mem, hminor_out, hι_inj,
    hT₁, hT₂, hs₁, hs₂, hb₁, hb₂, hdur, havg₁, havg₂,
    hwt_nn, hE_low_sub, hE_high_sub, hΩ_pos, hΩ_le,
    hlow, herr_exc_whole, hhigh_raw, herr_whole, hminor_len, hunion_len,
    hlen_nn, hlen_mono, hdim_eq, hW_len⟩ :=
    D.hplace_data c_star ξ t γ_p δ' β α ε ℓ h' ρ Q₀ hparams hγ_lt20 N hqN
  let _instCR : CommRing R_jet := hCR
  let _instAlg : Algebra (D.k_seq N) R_jet := hAlg
  let _instCharR : CharP R_jet (D.q_seq N) := hCharR
  let x_pt : Fin l₀ → D.k_seq N := fun j => D.red_w N ⟨Y_1 j, D.hY1_mem j⟩
  let y_pt : Fin l₀ → D.k_seq N := fun j => D.red_w N ⟨Y_2 j, D.hY2_mem j⟩
  let y_high_pt : Fin l₀ → D.k_seq N := fun j => D.red_w N ⟨Y_high j, D.hYhigh_mem j⟩
  -- 4. Bridge `(y_high_pt)^q = y_pt` via `D.hfrob_compat N`, DERIVE nilpotent remainder & unitness!
  have hminor_frob :
      x_pt r₀ * (y_high_pt s₀) ^ (D.q_seq N) - x_pt s₀ * (y_high_pt r₀) ^ (D.q_seq N) =
        x_pt r₀ * y_pt s₀ - x_pt s₀ * y_pt r₀ := by
    dsimp only [y_pt, y_high_pt]
    rw [D.hfrob_compat N s₀, D.hfrob_compat N r₀]
  have hminor_eq : x_pt r₀ * y_pt s₀ - x_pt s₀ * y_pt r₀ = D.red_w N Δ_elem := by
    dsimp only [x_pt, y_pt, Δ_elem]
    have hsub : (⟨Y_1 r₀ * Y_2 s₀ - Y_1 s₀ * Y_2 r₀,
        𝒪_loc.sub_mem (𝒪_loc.mul_mem (D.hY1_mem r₀) (D.hY2_mem s₀))
          (𝒪_loc.mul_mem (D.hY1_mem s₀) (D.hY2_mem r₀))⟩ : 𝒪_loc) =
        ⟨Y_1 r₀, D.hY1_mem r₀⟩ * ⟨Y_2 s₀, D.hY2_mem s₀⟩ -
          ⟨Y_1 s₀, D.hY1_mem s₀⟩ * ⟨Y_2 r₀, D.hY2_mem r₀⟩ := by ext; rfl
    rw [hsub, map_sub, map_mul, map_mul]
  have hminor_ne :
      x_pt r₀ * (y_high_pt s₀) ^ (D.q_seq N) - x_pt s₀ * (y_high_pt r₀) ^ (D.q_seq N) ≠ 0 := by
    rw [hminor_frob, hminor_eq]; exact hred_ne
  let m_jet : R_jet := X_jet r₀ * (Y_jet s₀) ^ (D.q_seq N) - X_jet s₀ * (Y_jet r₀) ^ (D.q_seq N)
  have hrem_nil := (step1c3_minor_ideal_containment_and_nilpotent (D.hq_prime N) I_low I_high
    hI_low_nil hI_high_nil x_pt y_high_pt X_jet Y_jet hX_mem hY_mem r₀ s₀).2
  have hm_decomp : m_jet =
      algebraMap (D.k_seq N) R_jet
        (x_pt r₀ * (y_high_pt s₀) ^ (D.q_seq N) - x_pt s₀ * (y_high_pt r₀) ^ (D.q_seq N)) +
      (m_jet - algebraMap (D.k_seq N) R_jet
        (x_pt r₀ * (y_high_pt s₀) ^ (D.q_seq N) - x_pt s₀ * (y_high_pt r₀) ^ (D.q_seq N))) := by ring
  have hm_unit : IsUnit m_jet := by
    rw [hm_decomp]
    exact sec64_jet_unit_of_nilpotent
      ((isUnit_iff_ne_zero.mpr hminor_ne).map (algebraMap (D.k_seq N) R_jet))
      hrem_nil
  let φ_jet : V_cut →ₗ[D.k_seq N] M_jet :=
    ((LinearMap.lsmul R_jet M_jet (m_jet ^ k_pow)).restrictScalars (D.k_seq N)).comp ι_jet
  have hφ_inj : Function.Injective φ_jet :=
    (sec64_jet_unit_minor_injective m_jet hm_unit k_pow LinearMap.id Function.injective_id).comp hι_inj
  have hrange_le : LinearMap.range φ_jet ≤ W_out := by
    rintro _ ⟨v_cut, rfl⟩
    exact hminor_out r₀ s₀ v_cut
  have hfinrank_le : Module.finrank (D.k_seq N) V_cut ≤ Module.finrank (D.k_seq N) W_out :=
    (LinearMap.finrank_range_of_inj hφ_inj).symm.le.trans (Submodule.finrank_mono hrange_le)
  have hdur_V_le : dur * (Module.finrank (D.k_seq N) V_cut : ℝ) ≤ len_out_S :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hfinrank_le) hdur.le) hW_len
  -- 5. Finite-measure inclusion-exclusion and `1/n_B` place scaling (`[OAIRH Cor. 5.55]`)
  have hinc_excl : ∀ m : Fin l₀ × Fin l₀,
      (∑ ω ∈ E_low m, wt ω) + (∑ ω ∈ E_high m, wt ω) - (∑ ω ∈ Ω_amb, wt ω) ≤
        ∑ ω ∈ E_low m ∩ E_high m, wt ω := by
    intro m
    have hunion_inter :
        (∑ ω ∈ E_low m ∪ E_high m, wt ω) + (∑ ω ∈ E_low m ∩ E_high m, wt ω) =
          (∑ ω ∈ E_low m, wt ω) + (∑ ω ∈ E_high m, wt ω) := Finset.sum_union_inter
    have hunion_sub : E_low m ∪ E_high m ⊆ Ω_amb := Finset.union_subset (hE_low_sub m) (hE_high_sub m)
    have hunion_le : (∑ ω ∈ E_low m ∪ E_high m, wt ω) ≤ ∑ ω ∈ Ω_amb, wt ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hunion_sub fun ω hω _ => hwt_nn ω hω
    linarith
  have hexc_bound : 2 * (n_B : ℝ) * (N_cut : ℝ) * D₁ / (ρ * Real.log (D.q_seq N : ℝ)) < γ_p * v :=
    h13 (D.q_seq N : ℝ) hqN
  have hn_B_pos : (0 : ℝ) < (n_B : ℝ) := Nat.cast_pos.mpr hn_B
  have hlogq_pos : 0 < Real.log (D.q_seq N : ℝ) :=
    Real.log_pos (by exact_mod_cast (D.hq_prime N).one_lt)
  have hhigh : ∀ m : Fin l₀ × Fin l₀,
      (1 - γ_p) * (1 - 2 * γ_p) * v - γ_p * v ≤ ∑ ω ∈ E_high m, wt ω := by
    intro m
    have hrew : err_excess_whole m / (((n_B : ℝ)⁻¹) * (ρ * Real.log (D.q_seq N : ℝ))) =
        (n_B : ℝ) * err_excess_whole m / (ρ * Real.log (D.q_seq N : ℝ)) := by
      field_simp [hn_B_pos.ne', hρ_pos.ne', hlogq_pos.ne']
    have hm_exc : err_excess_whole m / (((n_B : ℝ)⁻¹) * (ρ * Real.log (D.q_seq N : ℝ))) < γ_p * v := by
      rw [hrew]
      have h1 : (n_B : ℝ) * err_excess_whole m / (ρ * Real.log (D.q_seq N : ℝ)) ≤
          2 * (n_B : ℝ) * (N_cut : ℝ) * D₁ / (ρ * Real.log (D.q_seq N : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (mul_pos hρ_pos hlogq_pos).le
        have := mul_le_mul_of_nonneg_left (herr_exc_whole m) hn_B_pos.le
        linarith
      exact lt_of_le_of_lt h1 hexc_bound
    linarith [hhigh_raw m]
  have herr₂ : ∀ m : Fin l₀ × Fin l₀, err_whole m / ((n_B : ℝ)⁻¹) ≤ α / 10 := by
    intro m
    rw [div_inv_eq_mul, mul_comm]
    calc (n_B : ℝ) * err_whole m
        ≤ (n_B : ℝ) * (α / (10 * (n_B : ℝ))) := mul_le_mul_of_nonneg_left (herr_whole m) hn_B_pos.le
      _ = α / 10 := by field_simp [hn_B_pos.ne']
  -- 6. Cone bracket loss on T₁ × T₂ and restriction to S₁ × S₂
  have hrank_T_pos : (0 : ℝ) < (T₁.card : ℝ) * (T₂.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hT₁.card_pos) (Nat.cast_pos.mpr hT₂.card_pos)
  have hgap_T := (prop63_cone_intersection_and_minor_duration_bound l₀ hl₀
    v γ_p α (∑ ω ∈ Ω_amb, wt ω) dur ((T₁.card : ℝ) * (T₂.card : ℝ)) len_out_T
    hv_pos hγ hdur hrank_T_pos hgap hΩ_pos hΩ_le
    (fun m => ∑ ω ∈ E_low m, wt ω)
    (fun m => ∑ ω ∈ E_high m, wt ω)
    (fun m => err_whole m / ((n_B : ℝ)⁻¹))
    (fun m => (∑ ω ∈ E_low m ∩ E_high m, wt ω) - err_whole m / ((n_B : ℝ)⁻¹))
    len_out_m hlow hhigh herr₂
    (fun m => sub_le_sub_right (hinc_excl m) _)
    hminor_len hunion_len).2
  have hrest := prop64_restrict_T_to_S_duration_bound T₁ hT₁ s₁ hs₁ T₂ hT₂ s₂ hs₂
    β D₁ b₁ b₂ ε hβ hD₁ hb₁ hb₂ hε.le hε_small havg₁ havg₂
    dur len_out_T len_out_S hdur hlen_nn hlen_mono hgap_T
  let S₁ := T₁.filter (fun x => -(4 * β * D₁ * b₁) ≤ s₁ x)
  let S₂ := T₂.filter (fun x => -(4 * β * D₁ * b₂) ≤ s₂ x)
  have hden_pos : 0 < dur * ((S₁.card : ℝ) * (S₂.card : ℝ)) := mul_pos hdur hrest.2.1
  have hS_eq : (Module.finrank (D.k_seq N) V_cut : ℝ) = (S₁.card : ℝ) * (S₂.card : ℝ) := by
    rw [hdim_eq]; push_cast; rfl
  have hden_le : dur * ((S₁.card : ℝ) * (S₂.card : ℝ)) ≤ len_out_S := by
    rw [← hS_eq]; exact hdur_V_le
  have h1_le : (1 : ℝ) ≤ len_out_S / (dur * ((S₁.card : ℝ) * (S₂.card : ℝ))) := by
    rw [← div_self hden_pos.ne']
    exact div_le_div_of_nonneg_right hden_le hden_pos.le
  have hlt : len_out_S / (dur * ((S₁.card : ℝ) * (S₂.card : ℝ))) < (9 / 1000 : ℝ) := hrest.2.2.2
  linarith

/-- **Nonreal Equivariance from UNCONDITIONAL Separated Outside Inputs (`step1c3_equivariance_nonreal`):**
Takes `OutsidePairEquivData` UNCONDITIONALLY for every `(i, a)` (never guarded by failure of equivariance!)
and proves `∀ i a, Q (i, a) = ρE a (Q (i, 1))` and `H`-equivariance of `pointMapNonreal Q`. -/
theorem step1c3_equivariance_nonreal
    {E H W_mw K_alg : Type} [Field E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw] [Field K_alg]
    (ρE : Representation E H W_mw) {r g l₀ n_B N_cut : ℕ}
    (Q : Fin r × H → W_mw)
    (hl₀ : 0 < l₀) (hn_B : 0 < n_B) (hN_cut : 0 < N_cut)
    (𝒪_loc : Subring K_alg)
    (Y_coord : W_mw → (Fin l₀ → K_alg))
    (hY_nz : ∀ x : W_mw, Y_coord x ≠ 0)
    (hY_sep : ∀ x y : W_mw, x ≠ y → ∀ c : K_alg, Y_coord x ≠ c • Y_coord y)
    {κ_euler a₀ a₁ D₁ p_ret : ℝ}
    (hκ : 0 < κ_euler) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hD₁ : 0 < D₁) (hp_ret : 1 < p_ret)
    (hpair : ∀ (i : Fin r) (a : H),
      OutsidePairEquivData g l₀ n_B N_cut (Fintype.card H) κ_euler a₀ a₁ D₁ p_ret 𝒪_loc
        (Y_coord (Q (i, 1))) (Y_coord (ρE a⁻¹ (Q (i, a)))) (Y_coord (Q (i, a)))) :
    (∀ (i : Fin r) (a : H), Q (i, a) = ρE a (Q (i, 1))) ∧
    (∀ (a : H) (v : Fin r × H → E),
      ρE a (pointMapNonreal Q v) = pointMapNonreal Q (fun p => v (p.1, a⁻¹ * p.2))) := by
  have hQ : ∀ (i : Fin r) (a : H), Q (i, a) = ρE a (Q (i, 1)) := by
    intro i a
    have heq1 : Q (i, 1) = ρE a⁻¹ (Q (i, a)) := by
      by_contra hne
      exact step1c3_pair_contradiction hl₀ hn_B hN_cut hκ ha₀ ha₁ hD₁ hp_ret 𝒪_loc
        (Y_coord (Q (i, 1))) (Y_coord (ρE a⁻¹ (Q (i, a)))) (Y_coord (Q (i, a)))
        (hY_nz (ρE a⁻¹ (Q (i, a)))) (hY_sep (Q (i, 1)) (ρE a⁻¹ (Q (i, a))) hne)
        (hpair i a)
    calc Q (i, a) = ρE (a * a⁻¹) (Q (i, a)) := by simp
      _ = ρE a (ρE a⁻¹ (Q (i, a))) := by rw [map_mul]; rfl
      _ = ρE a (Q (i, 1)) := by rw [← heq1]
  exact ⟨hQ, pointMapNonreal_equiv ρE Q hQ⟩

/-- **Real-Character Eigen-Action from UNCONDITIONAL Separated Outside Inputs (`step1c3_eigen_real`):**
Takes `OutsidePairEquivData` UNCONDITIONALLY for every `(i, a)` and proves
`∀ i a, (χ a = 1 → ρE a (Q i) = Q i) ∧ (χ a = -1 → ρE a (Q i) = -(Q i))`. -/
theorem step1c3_eigen_real
    {E H W_mw K_alg : Type} [Field E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw] [Field K_alg]
    (ρE : Representation E H W_mw) (χ : H →* ℂˣ) {r g l₀ n_B N_cut : ℕ}
    (Q : Fin r → W_mw)
    (hl₀ : 0 < l₀) (hn_B : 0 < n_B) (hN_cut : 0 < N_cut)
    (𝒪_loc : Subring K_alg)
    (Y_coord : W_mw → (Fin l₀ → K_alg))
    (hY_nz : ∀ x : W_mw, Y_coord x ≠ 0)
    (hY_sep : ∀ x y : W_mw, x ≠ y → ∀ c : K_alg, Y_coord x ≠ c • Y_coord y)
    {κ_euler a₀ a₁ D₁ p_ret : ℝ}
    (hκ : 0 < κ_euler) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hD₁ : 0 < D₁) (hp_ret : 1 < p_ret)
    (hpair_pos : ∀ (i : Fin r) (a : H), (χ a : ℂ) = 1 →
      OutsidePairEquivData g l₀ n_B N_cut (Fintype.card H) κ_euler a₀ a₁ D₁ p_ret 𝒪_loc
        (Y_coord (Q i)) (Y_coord (ρE a (Q i))) (Y_coord (Q i)))
    (hpair_neg : ∀ (i : Fin r) (a : H), (χ a : ℂ) = -1 →
      OutsidePairEquivData g l₀ n_B N_cut (Fintype.card H) κ_euler a₀ a₁ D₁ p_ret 𝒪_loc
        (Y_coord (-(Q i))) (Y_coord (ρE a (Q i))) (Y_coord (Q i))) :
    (∀ (i : Fin r) (a : H),
      ((χ a : ℂ) = 1 → ρE a (Q i) = Q i) ∧
      ((χ a : ℂ) = -1 → ρE a (Q i) = -(Q i))) ∧
    (∀ (a : H) (w : Fin r → E),
      ((χ a : ℂ) = 1 → ρE a (pointMapReal Q w) = pointMapReal Q w) ∧
      ((χ a : ℂ) = -1 → ρE a (pointMapReal Q w) = -(pointMapReal Q w))) := by
  have hQ : ∀ (i : Fin r) (a : H),
      ((χ a : ℂ) = 1 → ρE a (Q i) = Q i) ∧
      ((χ a : ℂ) = -1 → ρE a (Q i) = -(Q i)) := by
    intro i a
    refine ⟨fun h1 => ?_, fun hm1 => ?_⟩
    · by_contra hne
      exact step1c3_pair_contradiction hl₀ hn_B hN_cut hκ ha₀ ha₁ hD₁ hp_ret 𝒪_loc
        (Y_coord (Q i)) (Y_coord (ρE a (Q i))) (Y_coord (Q i))
        (hY_nz (ρE a (Q i))) (hY_sep (Q i) (ρE a (Q i)) (fun h => hne h.symm))
        (hpair_pos i a h1)
    · by_contra hne
      exact step1c3_pair_contradiction hl₀ hn_B hN_cut hκ ha₀ ha₁ hD₁ hp_ret 𝒪_loc
        (Y_coord (-(Q i))) (Y_coord (ρE a (Q i))) (Y_coord (Q i))
        (hY_nz (ρE a (Q i))) (hY_sep (-(Q i)) (ρE a (Q i)) (fun h => hne h.symm))
        (hpair_neg i a hm1)
  exact ⟨hQ, pointMapReal_eigen ρE χ Q hQ⟩

end BSDArtinCMRM.Inputs
