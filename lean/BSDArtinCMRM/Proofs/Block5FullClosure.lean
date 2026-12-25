-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.Blocks345Defs
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Proofs.Prop64EKernel
public import BSDArtinCMRM.Proofs.Prop64GeometryWiring
public import BSDArtinCMRM.Proofs.EquivarianceAndIntegratedProp64
public import BSDArtinCMRM.Proofs.Block5Sec4Bundle
public import BSDArtinCMRM.Proofs.Block5Sec5CalibRetention
public import BSDArtinCMRM.Proofs.Block5Sec63BracketEquiv
public import BSDArtinCMRM.Proofs.Block5Sec64SupportSlope

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Classical

/-! ### Block 5 Unified Causal Assembly (`Block5FullClosure.lean`, `TeX 1835–3895`)

Causally chains all four Sections 4–6 modules AND all 9 plain-algebra / linear-algebra /
finite-field / real-constants / duration-restriction steps (`Steps 1a, 1b, 2a, 2b, 3a, 4a, 4b, 4c, 4d`)
on one `Prop64GeometricBundle`:
1. **Section 4 + Step `4b` (`Block5Sec4Bundle`):** derives `(W, W₁, W₂, L_i, L_j, R_U, I_op, ξ, χ_i, ζ)`,
   `4 * b_blk s ≤ finrank ℝ (range (P_blk s))`, `∑ s, finrank ℝ (range (P_blk s)) = finrank ℝ W₁ + finrank ℝ W₂`,
   and `4 * r ≤ finrank ℝ W₁ + finrank ℝ W₂` (`2 * r ≤ finrank ℝ W₁` real).
2. **Section 5 + Steps `4c` & `4d` (`Block5Sec5CalibRetention`):** derives strict Lemma 5.2 condition,
   `A' i ≤ (1 + 1/(2 d_st))^d_st`, `B' i ≤ (1 + 2/d_st)^(2 g d_st)`, `|Ω a_row| = [ker π : J'] * |J'|`,
   `hcalib`, `hjoin`, `hfinal`, **`0 < R_star`**, **`C_final ≤ R_star`**, and weight dominance.
3. **Section 6.3 + Steps `1a` & `1b` (`Block5Sec63BracketEquiv`):** proves `lam₀ = 1 / 1000`, `(1 - 11γ) v`
   cone inclusion–exclusion, duration-normalized `l₀²` union, `(7/16)²` cut restriction (`< 256/49000 < 9/1000`),
   nonzero `2×2` projective minor → nilpotent unit lift → injective shortening `φ_jet` →
   `Q (i, a) = ρE a (Q (i, 1))` and `pointMapNonreal_equiv` (or `pointMapReal_eigen`).
4. **Section 6.4 + Steps `2a`, `2b`, `3a` (`Block5Sec64SupportSlope` & `Prop64EKernel`):** discharges
   `7/16` prefix + positive drift + Frobenius unit local kernel vanishing (`1 < f w v → κ w v = 0`)
   → `deg_coord = 1`, constructs uniform `C_max` + clearing integers `d_N`, discharges all three
   `TeX 3870–3873` guards → Eq. `(6.6)` → `Prop64LowerBoundData` → `r ≤ homMultiplicity`!
-/

/-- **End-to-End Causal Nonreal Bundle Deduction (`prop64_from_geometric_bundle_nonreal`).** -/
theorem prop64_from_geometric_bundle_nonreal
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ)
    (B : Prop64GeometricBundleNonreal ρE ν χ r) :
    letI := B.instFinTc
    letI := B.instFieldP
    letI := B.instFieldK
    letI := B.instAlgPK
    let R_star : ℝ :=
      Real.exp ((B.g : ℝ) / 2 + 4 * (B.g : ℝ) ^ 2) * (∑ t : B.T_c, B.C0_tc t) + B.η_ret * B.ρ_plus
    (∀ (p : Fin r × H) (j : Fin B.l₀),
      ∃ c : B.P_base, algebraMap B.P_base B.K_alg c = B.Y_coord (B.Q p) j / B.Y_coord (B.Q p) (B.j₀ p)) ∧
    (∀ (i : Fin r) (a : H), B.Q (i, a) = ρE a (B.Q (i, 1))) ∧
    0 < R_star ∧
    B.C_final ≤ R_star ∧
    Prop64LowerBoundData ρE ν χ r ∧
    r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  let _ := B.instGroupU
  let _ := B.instFinU
  let _ := B.instGroupGfin
  let _ := B.instGroupJ
  let _ := B.instFinJ
  let _ := B.instFinBlk
  let _ := B.instFinTc
  let _ := B.instLat
  let _ := B.instOrderBot
  let _ := B.instFinArch
  let _ := B.instFieldP
  let _ := B.instFieldK
  let _ := B.instAlgPK
  set R_star : ℝ :=
    Real.exp ((B.g : ℝ) / 2 + 4 * (B.g : ℝ) ^ 2) * (∑ t : B.T_c, B.C0_tc t) + B.η_ret * B.ρ_plus
  -- Step 1 (Section 4 + Steps 4b, 4e-A, 4e-B)
  obtain ⟨W, _, _, _, _, _, L_i, _, R_U, ξ, χ_i, hLi_sq, _, _, _, hχ_i, hpos_ξ, hReq, hgram⟩ :=
    sec4_radical_quotient_direction_extraction_nonreal B.M B.hM_symm B.hM_psd B.hM_trans B.hM_one
      B.T_sub B.lam_T B.t_T B.t_neg1 B.hlam_t B.hlam_neg1 B.c_U
      B.coord B.hcoord_inj B.hcoord_T_fin B.hcoord_T_blk B.hcoord_c_fin B.hcoord_c_blk
      B.φ_J B.t_i B.π B.γ χ B.b_blk B.τe r B.hτ B.hsum B.hstruct
  -- Step 2 (Section 5 + Steps 4c, 4d, 4e-C)
  obtain ⟨hR_pos, hC_le, _, _, _, hc_dom⟩ :=
    sec5_stage_calib_and_retention_telescoping B.g B.d_st B.hg B.hd_st
      B.A_star B.N_0 B.W_st B.s_st B.T_0_st B.U_star_st
      B.hA_star B.hN0_pos B.hs_def B.hT0_def B.hU_def B.hW_ge
      B.Q_st B.a_st B.b_cal B.c_cal B.W_i_st B.U_i_st B.A_i_st
      B.hQ_st B.ha_st B.hb_cal B.hc_cal B.hWi_def B.hUi_def B.hAi_def
      B.hb_lo B.hb_hi B.ha_lo B.hc_hi B.n_st B.hn_round B.r_phys B.hr_phys
      B.p_cal B.R_cal B.hR_cal B.n_cal B.hn_cal B.hA_step_le
      B.f_old B.f_new B.K_pass B.hf_stage B.hK_pass B.B' B.hB0 B.hB_phys
      B.C0_tc B.hC0_tc B.hC0_sum_pos B.C_minus B.C_plus B.hC_plus_nn B.hC_minus_eq B.hC_plus_eq
      B.degH0 B.degH0' B.degK0 B.Aold0 B.Anew0 B.hdeg0 B.hker0 B.hAold0 B.hAnew0 B.hAratio0
      B.hC0_eq B.hCm0_eq B.degHbr B.degHbr' B.degKbr B.Aoldbr B.Anewbr
      B.hdegbr B.hkerbr B.hAoldbr B.hAnewbr B.hAratiobr B.hCp_eq B.hCm_eq
      B.f_lat B.hf_bot B.hf_nn B.hf_sub B.A_join B.hA_join
      B.X_last B.hX_last_le B.C_g_minus B.hC_g_minus
      B.π B.hπ_surj B.J' B.hJ' B.a_row B.A_ret_unit B.hA_ret_unit
      B.degS B.degS' B.degL B.degL' B.degQ B.degQ' B.degDual B.degDual'
      B.hQ_deg B.hQ'_deg B.hS_deg B.hL_deg B.hduality B.hduality'
      B.C_final B.η_ret B.ρ_plus B.hηρ_nn B.hC_final_eq
      B.f_old_last B.f_new_last B.K_last B.hK_last B.hf_last B.hCg_ge B.hret_row
      r (r * Fintype.card H) B.c B.hc
  -- Step 3 (Section 6.4 support + Steps 2a, 2b, 2c-2 → actual coordinate-ratio field descent for `Q`)
  have hdesc : ∀ (p : Fin r × H) (j : Fin B.l₀),
      ∃ c : B.P_base, algebraMap B.P_base B.K_alg c = B.Y_coord (B.Q p) j / B.Y_coord (B.Q p) (B.j₀ p) :=
    fun p =>
      prop64_guarded_support_to_field_descent (B.Y_coord (B.Q p)) (B.j₀ p) (B.hj₀ p) (B.hfin_ratio p)
        B.T_supp B.hT_supp B.s_supp B.hs_supp
        B.β_supp B.D1_supp B.b_supp B.ε_supp B.hβ_supp B.hD1_supp B.hb_supp B.hε_supp
        B.hε_supp_small B.havg_supp B.a1_dr B.N_dr B.ρ_dr B.ha1_dr B.hN_dr B.hρ_dr
        B.Q_dr_seq B.hQ_dr_top B.h_deg B.hh_deg
        B.π_P (B.π_Pa p) (B.C_excl p) (B.hC_excl p) B.hπ_top (B.hratio p) (B.hlocal_guarded p)
  -- Step 4 (Section 6.3–6.4 equivariance + Steps 1a, 1b, 1c-3)
  obtain ⟨hQ_eq, hequiv⟩ :=
    prop64_equivariance_of_duration_bracket ρE B.Q B.hl₀ B.hn_B B.hN_cut B.Y_coord
      B.hκ_euler B.ha₀ B.ha₁ B.hD₁ B.hp_ret B.hsep
  -- Step 5 (Section 6.4 guarded slope + Step 3a → Eq. (6.6) → `Prop64LowerBoundData` → `r ≤ homMultiplicity`)
  let ζ : Fin r × H → W := fun p => cSmulOfIsom L_i ((χ_i p.1 p.2 : ℂ)⁻¹) (ξ p.1)
  have hrel : ∀ v : Fin r × H → B.𝒪, pointMapNonreal B.Q (fun p => (v p : E)) = 0 →
      ‖∑ i : Fin r, ∑ a : H, (B.c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2 ≤
        (8 * ((r * Fintype.card H : ℕ) : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) * R_star) *
          ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2 := by
    intro v hv_ker
    set V : ℝ := ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases eq_or_lt_of_le hV_nn with hV0 | hVpos
    · have hall0 : ∀ (i : Fin r) (a : H), ν (v (i, a) : E) = 0 := by
        intro i a
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hV0.symm i (Finset.mem_univ i)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h1 a (Finset.mem_univ a)
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h2 ν (Finset.mem_univ ν)
        exact abs_eq_zero.mp (sq_eq_zero_iff.mp h3)
      have hnorm0 : ‖∑ i : Fin r, ∑ a : H, (B.c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2 = 0 := by
        simp [hall0]
      rw [hnorm0, ← hV0, mul_zero]
    · exact prop64_guarded_slope_to_relation_bound_nonreal B.g r B.a2 R_star B.eN
        (‖∑ i : Fin r, ∑ a : H, (B.c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2)
        B.ha2 hR_pos B.heN (sq_nonneg _) B.C_arch B.S_bad B.p_bad B.hp_bad B.C_fin
        (fun p => (v p : E)) hVpos
        (B.hslope_guarded W L_i R_U ξ χ_i hLi_sq hχ_i hpos_ξ hReq hgram v hv_ker hVpos)
  have hdat : Prop64LowerBoundData ρE ν χ r := by
    refine Or.inr ⟨W, inferInstance, inferInstance, pointMapNonreal B.Q, B.𝒪, ζ, B.c,
      8 * ((r * Fintype.card H : ℕ) : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) * R_star,
      hequiv, B.h𝒪_clear, hgram, fun i => (hc_dom i).2, ?_⟩
    intro v hv
    have huniv : @Finset.univ H (Fintype.ofFinite H) = @Finset.univ H inferInstance := by
      congr 1; exact Subsingleton.elim _ _
    rw [huniv]
    exact hrel v hv
  have hmult : r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) :=
    prop_lower_bound_ekernel_to_homMultiplicity ρE ν χ (pointMapNonreal B.Q) hequiv B.𝒪 B.h𝒪_clear
      ζ hgram B.c (8 * ((r * Fintype.card H : ℕ) : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) * R_star)
      (fun i => (hc_dom i).2) hrel
  exact ⟨hdesc, hQ_eq, hR_pos, hC_le, hdat, hmult⟩

/-- **End-to-End Causal Real-Character Bundle Deduction (`prop64_from_geometric_bundle_real`).** -/
theorem prop64_from_geometric_bundle_real
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ)
    (B : Prop64GeometricBundleReal ρE ν χ r) :
    letI := B.instFinTc
    letI := B.instFieldP
    letI := B.instFieldK
    letI := B.instAlgPK
    let R_star : ℝ :=
      Real.exp ((B.g : ℝ) / 2 + 4 * (B.g : ℝ) ^ 2) * (∑ t : B.T_c, B.C0_tc t) + B.η_ret * B.ρ_plus
    (∀ (i : Fin r) (j : Fin B.l₀),
      ∃ c : B.P_base, algebraMap B.P_base B.K_alg c = B.Y_coord (B.Q i) j / B.Y_coord (B.Q i) (B.j₀ i)) ∧
    (∀ (i : Fin r) (a : H), ((χ a : ℂ) = 1 → ρE a (B.Q i) = B.Q i) ∧
      ((χ a : ℂ) = -1 → ρE a (B.Q i) = -(B.Q i))) ∧
    0 < R_star ∧
    B.C_final ≤ R_star ∧
    Prop64LowerBoundData ρE ν χ r ∧
    r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  let _ := B.instGroupU
  let _ := B.instFinU
  let _ := B.instGroupGfin
  let _ := B.instGroupJ
  let _ := B.instFinJ
  let _ := B.instFinBlk
  let _ := B.instFinTc
  let _ := B.instLat
  let _ := B.instOrderBot
  let _ := B.instFinArch
  let _ := B.instFieldP
  let _ := B.instFieldK
  let _ := B.instAlgPK
  set R_star : ℝ :=
    Real.exp ((B.g : ℝ) / 2 + 4 * (B.g : ℝ) ^ 2) * (∑ t : B.T_c, B.C0_tc t) + B.η_ret * B.ρ_plus
  obtain ⟨W, _, _, _, _, L_i, _, R_U, ζ, hLi_sq, _, _, _, hpos_ζ, hReq, hgram⟩ :=
    sec4_radical_quotient_direction_extraction_real B.M B.hM_symm B.hM_psd B.hM_trans B.hM_one
      B.T_sub B.lam_T B.t_T B.t_neg1 B.hlam_t B.hlam_neg1 B.c_U
      B.coord B.hcoord_inj B.hcoord_T_fin B.hcoord_T_blk B.hcoord_c_fin B.hcoord_c_blk
      B.φ_J B.t_i B.π B.γ χ B.hreal B.b_blk B.τe r B.hτ B.hsum B.hstruct
  obtain ⟨hR_pos, hC_le, _, _, _, hc_dom⟩ :=
    sec5_stage_calib_and_retention_telescoping B.g B.d_st B.hg B.hd_st
      B.A_star B.N_0 B.W_st B.s_st B.T_0_st B.U_star_st
      B.hA_star B.hN0_pos B.hs_def B.hT0_def B.hU_def B.hW_ge
      B.Q_st B.a_st B.b_cal B.c_cal B.W_i_st B.U_i_st B.A_i_st
      B.hQ_st B.ha_st B.hb_cal B.hc_cal B.hWi_def B.hUi_def B.hAi_def
      B.hb_lo B.hb_hi B.ha_lo B.hc_hi B.n_st B.hn_round B.r_phys B.hr_phys
      B.p_cal B.R_cal B.hR_cal B.n_cal B.hn_cal B.hA_step_le
      B.f_old B.f_new B.K_pass B.hf_stage B.hK_pass B.B' B.hB0 B.hB_phys
      B.C0_tc B.hC0_tc B.hC0_sum_pos B.C_minus B.C_plus B.hC_plus_nn B.hC_minus_eq B.hC_plus_eq
      B.degH0 B.degH0' B.degK0 B.Aold0 B.Anew0 B.hdeg0 B.hker0 B.hAold0 B.hAnew0 B.hAratio0
      B.hC0_eq B.hCm0_eq B.degHbr B.degHbr' B.degKbr B.Aoldbr B.Anewbr
      B.hdegbr B.hkerbr B.hAoldbr B.hAnewbr B.hAratiobr B.hCp_eq B.hCm_eq
      B.f_lat B.hf_bot B.hf_nn B.hf_sub B.A_join B.hA_join
      B.X_last B.hX_last_le B.C_g_minus B.hC_g_minus
      B.π B.hπ_surj B.J' B.hJ' B.a_row B.A_ret_unit B.hA_ret_unit
      B.degS B.degS' B.degL B.degL' B.degQ B.degQ' B.degDual B.degDual'
      B.hQ_deg B.hQ'_deg B.hS_deg B.hL_deg B.hduality B.hduality'
      B.C_final B.η_ret B.ρ_plus B.hηρ_nn B.hC_final_eq
      B.f_old_last B.f_new_last B.K_last B.hK_last B.hf_last B.hCg_ge B.hret_row
      r r B.c B.hc
  have hdesc : ∀ (i : Fin r) (j : Fin B.l₀),
      ∃ c : B.P_base, algebraMap B.P_base B.K_alg c = B.Y_coord (B.Q i) j / B.Y_coord (B.Q i) (B.j₀ i) :=
    fun i =>
      prop64_guarded_support_to_field_descent (B.Y_coord (B.Q i)) (B.j₀ i) (B.hj₀ i) (B.hfin_ratio i)
        B.T_supp B.hT_supp B.s_supp B.hs_supp
        B.β_supp B.D1_supp B.b_supp B.ε_supp B.hβ_supp B.hD1_supp B.hb_supp B.hε_supp
        B.hε_supp_small B.havg_supp B.a1_dr B.N_dr B.ρ_dr B.ha1_dr B.hN_dr B.hρ_dr
        B.Q_dr_seq B.hQ_dr_top B.h_deg B.hh_deg
        B.π_P (B.π_Pa i) (B.C_excl i) (B.hC_excl i) B.hπ_top (B.hratio i) (B.hlocal_guarded i)
  obtain ⟨hQ_eig, heigen⟩ :=
    prop64_real_eigen_of_duration_bracket ρE χ B.Q B.hl₀ B.hn_B B.hN_cut B.Y_coord
      B.hκ_euler B.ha₀ B.ha₁ B.hD₁ B.hp_ret B.hsep_pos B.hsep_neg
  have hrel : ∀ v : Fin r → B.𝒪, pointMapReal B.Q (fun i => (v i : E)) = 0 →
      ‖∑ i : Fin r, (B.c i * ν (v i : E)) • ζ i‖ ^ 2 ≤
        (8 * (r : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) * R_star) *
          ∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i : E)| ^ 2 := by
    intro v hv_ker
    set V : ℝ := ∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i : E)| ^ 2
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases eq_or_lt_of_le hV_nn with hV0 | hVpos
    · have hall0 : ∀ i : Fin r, ν (v i : E) = 0 := by
        intro i
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hV0.symm i (Finset.mem_univ i)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 ν (Finset.mem_univ ν)
        exact abs_eq_zero.mp (sq_eq_zero_iff.mp h2)
      have hnorm0 : ‖∑ i : Fin r, (B.c i * ν (v i : E)) • ζ i‖ ^ 2 = 0 := by
        simp [hall0]
      rw [hnorm0, ← hV0, mul_zero]
    · exact prop64_guarded_slope_to_relation_bound_real B.g r B.a2 R_star B.eN
        (‖∑ i : Fin r, (B.c i * ν (v i : E)) • ζ i‖ ^ 2)
        B.ha2 hR_pos B.heN (sq_nonneg _) B.C_arch B.S_bad B.p_bad B.hp_bad B.C_fin
        (fun i => (v i : E)) hVpos
        (B.hslope_guarded W L_i R_U ζ hLi_sq hpos_ζ hReq hgram v hv_ker hVpos)
  have hdat : Prop64LowerBoundData ρE ν χ r :=
    Or.inl ⟨B.hreal, W, inferInstance, inferInstance, pointMapReal B.Q, B.𝒪, ζ, B.c,
      8 * (r : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) * R_star,
      heigen, B.h𝒪_clear, hgram, fun i => (hc_dom i).2, hrel⟩
  have hmult : r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) :=
    prop_lower_bound_real_char_rmark ρE ν χ B.hreal (pointMapReal B.Q) heigen B.𝒪 B.h𝒪_clear
      ζ hgram B.c (8 * (r : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) * R_star)
      (fun i => (hc_dom i).2) hrel
  exact ⟨hdesc, hQ_eig, hR_pos, hC_le, hdat, hmult⟩

/-- **Unified Block 5 Closure Theorem (`prop64_from_geometric_bundle`).** -/
theorem prop64_from_geometric_bundle
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Finite H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ)
    (hB : Prop64GeometricBundle ρE ν χ r) :
    Prop64LowerBoundData ρE ν χ r ∧
    r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  let _ : Fintype H := Fintype.ofFinite H
  rcases hB with hr0 | hBr | hBn
  · subst hr0; exact prop64_r_zero ρE ν χ
  · obtain ⟨Br⟩ := hBr
    have h := prop64_from_geometric_bundle_real ρE ν χ r Br
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · obtain ⟨Bn⟩ := hBn
    have h := prop64_from_geometric_bundle_nonreal ρE ν χ r Bn
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

end BSDArtinCMRM.Proofs
