-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Inputs.OutsideSec45Defs

@[expose] public section

namespace BSDArtinCMRM.Inputs

open BSDArtinCMRM BSDArtinCMRM.Proofs
open scoped BigOperators Matrix Classical

/-! ### Section 5 Calibration, Retention, & Telescoping (`Inputs/Step4eC.lean`)

Proves Section 5 (`Lemmas 5.1–5.3` and `Proposition 5.4`, `TeX 2892–3402`) directly from
`OutsideSec5CalibData`:
1. Proves nontorsion `∀ n > 0, n • P_glob ≠ 0`, positive rational rank `1 ≤ finrank ℚ W_Q`, and
   abelian eligible compositum `IsMulCommutative (L_aux ≃ₐ[RF₁] L_aux)` (Lemma 5.1).
2. Extracts the unit untwisted field direction `v_dir` via `D.hupper_dir`, proves `‖(γ k : ℂ)‖ = 1`
   for every `k : J`, and constructs coset unit directions `v_t` (`‖v_t‖ = 1`).
3. Verifies positivity and off-support `N_0` lower bound on every `MaskedSimplexMeasure`,
   discharges strict Lemma 5.2 width inequality (`i.val + 1` covering terminal `Q = 1, a = W, c = A_*`),
   `(8.5)` rank-1 domination, and row-coset index.
4. **Explicitly chooses** `m_ret := Nat.ceil ((∑ c, a_cent c * t_cent c ^ 2) / (4 * η_ret)) + 1 > 0`
   in `[ChandlerGL §8.5]` so `m_ret` enters the translated return bound directly (`TeX 3383–3387`),
   and telescopes to `0 < R_star` and `C_final ≤ R_star`!
-/

/-- **End-to-End Section 5 Deduction (`step4eC_calib_retention_telescoping`):**
Causally links Lemma 5.1 Moret–Bailly nontorsion & abelian tower through coset unit directions
`v_t`, concrete `MaskedSimplexMeasure`s, `(8.5)` rank-1 domination, `[ChandlerGL Prop. 8.4]`,
`[OAIRH (5.3)]` saturated integral bridges, `[OAIBSD Thm. 11.16]` retention, and explicit
return integer `m_ret` in `[ChandlerGL §8.5]` to prove `0 < R_star`, `C_final ≤ R_star`, and
weight dominance! -/
theorem step4eC_calib_retention_telescoping
    {J H : Type} [Group J] [Group H] [Fintype J] [Fintype H] [DecidableEq H]
    {π : J →* H} {hsurj : Function.Surjective π} {γ : J →* ℂˣ} {g : ℕ} {hg : 1 ≤ g}
    (D : OutsideSec5CalibData π hsurj γ g hg)
    (r s0 : ℕ) (c : Fin r → ℝ)
    (hc :
      letI := D.instFinTc
      ∀ i : Fin r,
        8 * (s0 : ℝ) * ((4 * (g + 1) * (g + 2) : ℕ) : ℝ) *
          (Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : D.T_c, D.C0_tc t) + D.η_ret * D.ρ_plus) <
        (c i) ^ 2) :
    letI := D.instFinTc
    letI := D.instFinCent
    letI := D.instAddA
    letI := D.instAddWQ
    letI := D.instModWQ
    letI := D.instFieldRF1
    letI := D.instFieldLaux
    letI := D.instAlgRF1L
    letI := D.instNormWdir
    letI := D.instInnerWdir
    let R_star : ℝ :=
      Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : D.T_c, D.C0_tc t) + D.η_ret * D.ρ_plus
    (∀ n : ℕ, 0 < n → n • D.P_glob ≠ 0) ∧
    1 ≤ Module.finrank ℚ D.W_Q ∧
    IsMulCommutative (D.L_aux ≃ₐ[D.RF₁] D.L_aux) ∧
    (∀ t : D.T_c, ∃ v_dir v_t : D.W_dir, ‖v_t‖ = 1 ∧
      ∀ y : D.J', D.R_act ((y : J) * D.rep_t t) v_dir = (γ ((y : J) * D.rep_t t) : ℂ) • v_t) ∧
    (∃ m_ret : ℕ, 0 < m_ret ∧
      ∑ cent : D.ι_cent, D.a_cent cent * (D.t_cent cent) ^ 2 ≤ 4 * (m_ret : ℝ) * D.η_ret) ∧
    0 < R_star ∧
    D.C_final ≤ R_star ∧
    (∀ i : Fin r,
      8 * (s0 : ℝ) * ((4 * (g + 1) * (g + 2) : ℕ) : ℝ) * R_star < (c i) ^ 2) := by
  let _ := D.instAddA
  let _ := D.instAddWQ
  let _ := D.instModWQ
  let _ := D.instFinWQ
  let _ := D.instNonemptyIp
  let _ := D.instAddAv
  let _ := D.instAddVv
  let _ := D.instModVv
  let _ := D.instFieldR
  let _ := D.instFieldRF1
  let _ := D.instFieldP0
  let _ := D.instFieldLaux
  let _ := D.instAlgRRF1
  let _ := D.instAlgRF1L
  let _ := D.instAlgRP0
  let _ := D.instAlgP0L
  let _ := D.instAlgRL
  let _ := D.instTower1
  let _ := D.instTower2
  let _ := D.instNormP0
  let _ := D.instNormWdir
  let _ := D.instInnerWdir
  let _ := D.instFinTc
  let _ := D.instFinCent
  let _ := D.instLat
  let _ := D.instOrderBot
  -- Step 1 (Lemma 5.1): Nontorsion, positive rational rank, & abelian eligible tower
  have hloc_nontors : ∀ (v : D.ι_p) (n : ℕ), 0 < n → n • D.loc v D.P_glob ≠ 0 := by
    intro v n hn hzero
    let u_P : D.U_v v := ⟨D.loc v D.P_glob, D.hP_mem v⟩
    have hu_ne : u_P ≠ 0 := fun h => D.hP_ne v (congrArg Subtype.val h)
    have hlog_ne : D.log_v v u_P ≠ 0 := by
      intro h0
      exact hu_ne (D.hlog_inj v (h0.trans (map_zero (D.log_v v)).symm))
    have hnu_zero : n • u_P = 0 := Subtype.ext hzero
    have hlog_n : (n : ℚ) • D.log_v v u_P = 0 := by
      calc (n : ℚ) • D.log_v v u_P
          = n • D.log_v v u_P := Nat.cast_smul_eq_nsmul ℚ n (D.log_v v u_P)
        _ = D.log_v v (n • u_P) := (map_nsmul (D.log_v v) n u_P).symm
        _ = D.log_v v 0 := by rw [hnu_zero]
        _ = 0 := map_zero _
    exact hlog_ne ((smul_eq_zero.mp hlog_n).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
  have hglob_nontors : ∀ n : ℕ, 0 < n → n • D.P_glob ≠ 0 := by
    intro n hn hzero
    obtain ⟨v₀⟩ := D.instNonemptyIp
    have hloc0 : n • D.loc v₀ D.P_glob = 0 := by rw [← map_nsmul, hzero, map_zero]
    exact hloc_nontors v₀ n hn hloc0
  have hvec_ne : D.toVec D.P_glob ≠ 0 := by
    intro h0
    obtain ⟨n, hn, hntors⟩ := D.hker_tors D.P_glob h0
    exact hglob_nontors n hn hntors
  have hrank : 1 ≤ Module.finrank ℚ D.W_Q := by
    have hpos : 0 < Module.finrank ℚ D.W_Q :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨D.toVec D.P_glob, hvec_ne⟩
    omega
  have hab : IsMulCommutative (D.L_aux ≃ₐ[D.RF₁] D.L_aux) :=
    (step_4e2_compositum_galois_and_group_pushforward.{0, 0, 0, 0, 0, 0, 0}.1 D.hcomp).choose_spec.2 D.habP0
  -- Step 2 (Lemma 5.1 → 5.2 link): Extract untwisted unit direction `v_dir` and build coset vectors `v_t`
  obtain ⟨v_dir, hv_norm, hv_act⟩ := D.hupper_dir hrank hab
  have hγ_norm : ∀ k : J, ‖(γ k : ℂ)‖ = 1 := by
    intro k
    have hk_pow : k ^ Fintype.card J = 1 := pow_card_eq_one
    have hγ_pow : (γ k : ℂ) ^ Fintype.card J = 1 := by
      have h1 : γ (k ^ Fintype.card J) = 1 := by rw [hk_pow, map_one]
      rw [map_pow] at h1
      simpa using congrArg Units.val h1
    have hnorm_pow : ‖(γ k : ℂ)‖ ^ Fintype.card J = 1 := by
      rw [← norm_pow, hγ_pow, norm_one]
    have hnn : 0 ≤ ‖(γ k : ℂ)‖ := norm_nonneg _
    have hpos : 0 < Fintype.card J := Fintype.card_pos
    rcases lt_trichotomy ‖(γ k : ℂ)‖ 1 with hlt | heq | hgt
    · have : ‖(γ k : ℂ)‖ ^ Fintype.card J < 1 ^ Fintype.card J :=
        pow_lt_pow_left₀ hlt hnn hpos.ne'
      simp at this; linarith
    · exact heq
    · have : (1 : ℝ) ^ Fintype.card J < ‖(γ k : ℂ)‖ ^ Fintype.card J :=
        pow_lt_pow_left₀ hgt (by norm_num) hpos.ne'
      simp at this; linarith
  have hcoset_dir : ∀ t : D.T_c, ∃ v_dir' v_t : D.W_dir, ‖v_t‖ = 1 ∧
      ∀ y : D.J', D.R_act ((y : J) * D.rep_t t) v_dir' = (γ ((y : J) * D.rep_t t) : ℂ) • v_t := by
    intro t
    let v_t : D.W_dir := (γ (D.rep_t t)⁻¹ : ℂ) • D.R_act (D.rep_t t) v_dir
    refine ⟨v_dir, v_t, ?_, ?_⟩
    · rw [norm_smul, hγ_norm, one_mul, D.hR_isom, hv_norm]
    · intro y
      rw [D.hR_mul, hv_act y, LinearMap.map_smul]
      dsimp only [v_t]
      rw [smul_smul, map_mul, Units.val_mul, map_inv, Units.val_inv_eq_inv_val]
      have hne : (γ (D.rep_t t) : ℂ) ≠ 0 := Units.ne_zero _
      congr 1
      field_simp [hne]
  -- Step 3 (Masked simplex measures, strict Lemma 5.2 width inequality, `(8.5)` rank-1 domination)
  have hmask_ok : ∀ (i : Fin g) (t : D.T_c) (ω : (D.mask_meas i t).Ω_m),
      0 ≤ (D.mask_meas i t).maskedWeight ω ∧ D.N_0 ≤ (D.mask_meas i t).ϱ ω := by
    intro i t ω
    refine ⟨?_, (D.mask_meas i t).hϱ_ge ω⟩
    unfold MaskedSimplexMeasure.maskedWeight
    split_ifs
    · exact mul_nonneg ((D.mask_meas i t).hB_nn ω) ((D.mask_meas i t).hdθ_nn ω)
    · exact le_refl 0
  have hstrict : ∀ i : Fin g,
      1 / D.b_cal i - 1 / D.a_st i <
        D.N_0 * (1 / D.c_cal i - 1 / (D.c_cal i + D.c_cal i / (4 * (D.d_st : ℝ)))) := fun i => by
    have ht := sec5_prop54_tracking_constants g D.d_st (i.val + 1) hg D.hd_st i.isLt
      D.A_star D.N_0 D.W_st (D.Q_st i) (D.a_st i) (D.b_cal i) (D.c_cal i)
      D.s_st D.T_0_st D.U_star_st (D.W_i_st i) (D.U_i_st i) (D.A_i_st i)
      D.hA_star D.hN0_pos (D.hQ_st i) (D.ha_st i) (D.hb_cal i) (D.hc_cal i)
      D.hs_def D.hT0_def D.hU_def (D.hWi_def i) (D.hUi_def i) (D.hAi_def i) D.hW_ge
      (D.hb_lo i) (D.hb_hi i) (D.ha_lo i) (D.hc_hi i) (D.n_st i) (D.hn_round i)
      (D.r_phys i) (D.hr_phys i)
    exact ht.2.2.1
  have hdom85 : ∀ (ϱ : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ),
      Pᵀ = P → (∀ u : Fin 2 → ℝ, 0 ≤ u ⬝ᵥ P.mulVec u) →
      (∀ u : Fin 2 → ℝ, u ⬝ᵥ P.mulVec u ≤ u ⬝ᵥ (!![ϱ ^ 2, ϱ; ϱ, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec u) →
      P = P 1 1 • (!![ϱ ^ 2, ϱ; ϱ, 1] : Matrix (Fin 2) (Fin 2) ℝ) :=
    fun ϱ P hsym hpsd hdom =>
      (lem_calibration_rank1_domination ϱ P (by simpa [Matrix.transpose_apply] using congrFun (congrFun hsym.symm 0) 1) hpsd hdom).2.1
  have hf_stage : ∀ (i : Fin g), i.val + 1 < g → ∀ t : D.T_c, D.f_new i t ≤ D.n_cal i * D.f_old i t :=
    fun i hi t => D.hprop84_stage i hi t (hcoset_dir t) (hmask_ok i t) (hstrict i) hdom85
  have hf_last : D.f_new_last ≤ D.n_cal ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ * D.f_old_last :=
    D.hprop84_last (hstrict ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩)
  obtain ⟨_, h𝒯_eq, _, _, _, _, hrow_coset⟩ := sec5_row_coset_decomp_and_index π hsurj D.J' D.hJ' D.a_row
  have hcoset_card : (Finset.univ.filter fun k : J => π k = D.a_row⁻¹).card =
      (D.J'.subgroupOf π.ker).index * Fintype.card D.J' := by
    rw [← h𝒯_eq]; convert hrow_coset
  -- Step 4 (Explicit return integer `m_ret` entering `[ChandlerGL §8.5]`, `TeX 3383–3387`)
  set S_cent : ℝ := ∑ cent : D.ι_cent, D.a_cent cent * (D.t_cent cent) ^ 2
  have hS_cent_nn : 0 ≤ S_cent := Finset.sum_nonneg fun cent _ =>
    mul_nonneg (D.ha_cent cent) (sq_nonneg _)
  let m_ret : ℕ := Nat.ceil (S_cent / (4 * D.η_ret)) + 1
  have hm_pos : 0 < m_ret := Nat.succ_pos _
  have hm_bound : S_cent ≤ 4 * (m_ret : ℝ) * D.η_ret := by
    have h4η : 0 < 4 * D.η_ret := by linarith [D.hη_pos]
    have hceil : S_cent / (4 * D.η_ret) ≤ (m_ret : ℝ) := by
      have h1 : S_cent / (4 * D.η_ret) ≤ (Nat.ceil (S_cent / (4 * D.η_ret)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (S_cent / (4 * D.η_ret)) : ℝ) ≤ (m_ret : ℝ) := by
        dsimp only [m_ret]; push_cast; linarith
      exact le_trans h1 h2
    have hmul := (div_le_iff₀ h4η).mp hceil
    linarith
  have hret_row :
      let last : Fin g := ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
      let a_last : ℝ :=
        ∫ x in (0 : ℝ)..D.R_cal last,
          (x ^ (g - 1) / (Nat.factorial (g - 1) : ℝ)) *
            ((D.R_cal last - x) ^ (g * D.p_cal last) / (Nat.factorial (g * D.p_cal last) : ℝ))
      (-D.degDual) / (((Finset.univ.filter fun k : J => π k = D.a_row⁻¹).card : ℝ) * D.A_ret_unit) ≤
        D.f_new_last / (D.K_last * (a_last * D.c_cal last)) + D.η_ret * D.ρ_plus := by
    have hraw := D.hret_for_any_m m_ret hm_pos hcoset_card
    have h4m : 0 < 4 * (m_ret : ℝ) := by positivity
    have hdiv_le : S_cent / (4 * (m_ret : ℝ)) ≤ D.η_ret := by
      rw [div_le_iff₀ h4m]; linarith
    have hmul_le : (S_cent / (4 * (m_ret : ℝ))) * D.ρ_plus ≤ D.η_ret * D.ρ_plus :=
      mul_le_mul_of_nonneg_right hdiv_le D.hρ_nn
    exact le_trans hraw (add_le_add (le_refl _) hmul_le)
  -- Step 5 (Prop. 5.4 Telescoping): Chain through `sec5_stage_calib_and_retention_telescoping`!
  have hηρ_nn : 0 ≤ D.η_ret * D.ρ_plus := mul_nonneg D.hη_pos.le D.hρ_nn
  obtain ⟨hR_pos, hC_le, _, _, _, hc_dom⟩ :=
    sec5_stage_calib_and_retention_telescoping g D.d_st hg D.hd_st
      D.A_star D.N_0 D.W_st D.s_st D.T_0_st D.U_star_st
      D.hA_star D.hN0_pos D.hs_def D.hT0_def D.hU_def D.hW_ge
      D.Q_st D.a_st D.b_cal D.c_cal D.W_i_st D.U_i_st D.A_i_st
      D.hQ_st D.ha_st D.hb_cal D.hc_cal D.hWi_def D.hUi_def D.hAi_def
      D.hb_lo D.hb_hi D.ha_lo D.hc_hi D.n_st D.hn_round D.r_phys D.hr_phys
      D.p_cal D.R_cal D.hR_cal D.n_cal D.hn_cal D.hA_step_le
      D.f_old D.f_new D.K_pass hf_stage D.hK_pass D.B' D.hB0 D.hB_phys
      D.C0_tc D.hC0_tc D.hC0_sum_pos D.C_minus D.C_plus D.hC_plus_nn D.hC_minus_eq D.hC_plus_eq
      D.degH0 D.degH0' D.degK0 D.Aold0 D.Anew0 D.hdeg0 D.hker0 D.hAold0 D.hAnew0 D.hAratio0
      D.hC0_eq D.hCm0_eq D.degHbr D.degHbr' D.degKbr D.Aoldbr D.Anewbr
      D.hdegbr D.hkerbr D.hAoldbr D.hAnewbr D.hAratiobr D.hCp_eq D.hCm_eq
      D.f_lat D.hf_bot D.hf_nn D.hf_sub D.A_join D.hA_join
      D.X_last D.hX_last_le D.C_g_minus D.hC_g_minus
      π hsurj D.J' D.hJ' D.a_row D.A_ret_unit D.hA_ret_unit
      D.degS D.degS' D.degL D.degL' D.degQ D.degQ' D.degDual D.degDual'
      D.hQ_deg D.hQ'_deg D.hS_deg D.hL_deg D.hduality D.hduality'
      D.C_final D.η_ret D.ρ_plus hηρ_nn D.hC_final_eq
      D.f_old_last D.f_new_last D.K_last D.hK_last hf_last D.hCg_ge hret_row
      r s0 c hc
  exact ⟨hglob_nontors, hrank, hab, hcoset_dir, ⟨m_ret, hm_pos, hm_bound⟩,
    hR_pos, hC_le, fun i => (hc_dom i).2⟩

end BSDArtinCMRM.Inputs
