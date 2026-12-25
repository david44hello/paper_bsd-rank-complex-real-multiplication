-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.Blocks345Defs
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Proofs.Prop64EKernel
public import BSDArtinCMRM.Proofs.Prop64GeometryWiring
public import BSDArtinCMRM.Proofs.Block5Sec4Bundle
public import BSDArtinCMRM.Inputs.SeparatedBundleDefs
public import BSDArtinCMRM.Inputs.Step1c3
public import BSDArtinCMRM.Inputs.Step2c2
public import BSDArtinCMRM.Inputs.Step3b1
public import BSDArtinCMRM.Inputs.Step4eA
public import BSDArtinCMRM.Inputs.Step4eB
public import BSDArtinCMRM.Inputs.Step4eC

@[expose] public section

namespace BSDArtinCMRM.Inputs

open BSDArtinCMRM BSDArtinCMRM.Proofs
open scoped BigOperators Matrix Classical

/-! ### Separated-Inputs Assembly (`Inputs/Assembly.lean`)

Assembles ALL SIX rewritten separated step modules end-to-end with ZERO black boxes and ZERO
circular guards:
- `Step4eA`: connected circle section from non-finite `K_grp` + `[GoelRM Prop. 2.1]` + Hecke
  uniqueness, 2-object CM period lift (`b_frame`) + wreath-product `BlockPermGrp`, 4-point Haar
  average, and justified finite quotient-subgroup reduction `(U_fin, T_fin ◁ U_fin, J_fin ≤ U_fin,
  π_fin, γ_fin, t_i_fin)` with central `t_i_fin`;
- `Step4eB`: Grönwall volume integrality (`V_vol = F_vol → b/q ∈ ℕ₊`), two-placement `Q = I`
  collapse, conditional-expectation trace cyclicity (`Tr(M_bar) = 4 b α`), common radical quotient
  `W = F_free ⧸ rad(M_joint)` + central idempotents `P_cent s` + Wedderburn trace + character
  isotypic projection `Q_ψ` extracting orthonormal directions `ξ, ζ` satisfying BOTH halves of
  `Eq. (4.6)` (ZERO `hblock_realization` black box!);
- `Step4eC`: Lemma 5.1 Moret–Bailly nontorsion & abelian eligible tower, coset unit direction `v_t`,
  `MaskedSimplexMeasure` (`[ChenRM Prop. D.4]`), `i.val + 1` stage tracking covering terminal
  `Q = 1, a = W, c = A_*`, `(8.5)` rank-1 domination, explicit return integer `m_ret > 0`, and
  Prop. 5.4 telescoping to `0 < R_star` and `C_final ≤ R_star`;
- `Step2c2`: explicit `phiQ`, `𝔽_q`-bilinear pencil minor, thick-point unitness, Galois fiber, and
  genuine point descent from `W_alg` to `Q : Idx → W_mw`;
- `Step1c3`: UNCONDITIONAL Chebotarev good-reduction equivariance with char-`q` thick-point jet
  rings and `1/n_B` place scaling;
- `Step3b1`: unconditional `B`-sections & Gröbner division on `A/B`, Kronecker `slopeGram`,
  `[ChandlerGL (9.19)]` `PosDef`, Loewner monotonicity, Arakelov slope comparison, and Eq. `(6.6)`.
-/

/-- **End-to-End Assembly from Separated Outside Inputs (Nonreal Case):**
Chains `Step4eA`, `Step4eB`, `Step4eC`, `Step2c2`, `Step1c3`, and `Step3b1` directly into
`Prop64LowerBoundData ρE ν χ r ∧ r ≤ homMultiplicity ...`! -/
theorem prop64_from_separated_inputs_nonreal
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ)
    (B : Prop64SeparatedInputsNonreal ρE ν χ r) :
    let R_star : ℝ := Real.exp ((B.g : ℝ) / 2 + 4 * (B.g : ℝ) ^ 2) * B.C0_sum + B.η_ret * B.ρ_plus
    (∃ Q : Fin r × H → W_mw,
      (∀ p, B.desc.embedMW (Q p) = B.desc.Q_bar p) ∧
      (∀ i a, Q (i, a) = ρE a (Q (i, 1)))) ∧
    0 < R_star ∧
    Prop64LowerBoundData ρE ν χ r ∧
    r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  let _ := B.lift.instGroupK
  let _ := B.lift.instGroupGfin
  let _ := B.lift.instFinGfin
  let _ := B.lift.instFinBlk
  let _ := B.desc.instAddWalg
  let _ := B.desc.instModWalg
  let _ := B.desc.instFieldP
  let _ := B.desc.instFieldK
  let _ := B.desc.instAlgPK
  set R_star : ℝ := Real.exp ((B.g : ℝ) / 2 + 4 * (B.g : ℝ) ^ 2) * B.C0_sum + B.η_ret * B.ρ_plus
  -- Step 1 (`Step4eA`): construct provably finite `U_fin, T_fin ◁ U_fin, J_fin ≤ U_fin, π_fin, γ_fin, t_i_fin`!
  obtain ⟨U_fin, hGrpU, hFinU, T_fin, hT_norm, lam_fin, t_T, t_neg1, c_fin, J_fin, hFinJ,
    π_fin, γ_fin, t_i_fin, hπ_surj, hlam_t, hlam_neg1, ht_sq, hconj, hc2,
    _, _, _, _, _, _, ht_i_center⟩ :=
    step4eA_finite_subgroup_reduction B.lift
  -- Step 2 (`Step2c2`): genuinely descend `Q_bar : Fin r × H → W_alg` to `Q : Fin r × H → W_mw`!
  obtain ⟨Q, hQ_embed, _hQ_ratios⟩ := step2c2_descend_points_to_mw B.desc
  -- Step 3 (`Step1c3`): prove equivariance of the descended `Q` from UNCONDITIONAL `OutsidePairEquivData`!
  have hY_nz_mw : ∀ x : W_mw, B.desc.Y_coord_alg (B.desc.embedMW x) ≠ 0 :=
    fun x => B.desc.hY_nz (B.desc.embedMW x)
  have hY_sep_mw : ∀ x y : W_mw, x ≠ y → ∀ c : B.desc.K_alg,
      B.desc.Y_coord_alg (B.desc.embedMW x) ≠ c • B.desc.Y_coord_alg (B.desc.embedMW y) :=
    fun x y hxy => B.desc.hY_sep _ _ (fun h => hxy (B.desc.hembed_inj h))
  have hpair_mw : ∀ (i : Fin r) (a : H),
      OutsidePairEquivData B.g B.desc.l₀ B.n_B B.N_cut (Fintype.card H)
        B.κ_euler B.a₀ B.a₁ B.D₁ B.p_ret B.𝒪_loc
        (B.desc.Y_coord_alg (B.desc.embedMW (Q (i, 1))))
        (B.desc.Y_coord_alg (B.desc.embedMW (ρE a⁻¹ (Q (i, a)))))
        (B.desc.Y_coord_alg (B.desc.embedMW (Q (i, a)))) := by
    intro i a
    rw [hQ_embed (i, 1), B.desc.hembed_equiv a⁻¹ (Q (i, a)), hQ_embed (i, a)]
    exact B.hequiv_pair i a
  obtain ⟨hQ_eq, hequiv⟩ :=
    step1c3_equivariance_nonreal ρE Q B.desc.hl₀ B.hn_B B.hN_cut B.𝒪_loc
      (fun x => B.desc.Y_coord_alg (B.desc.embedMW x)) hY_nz_mw hY_sep_mw
      B.hκ_euler B.ha₀ B.ha₁ B.hD₁ B.hp_ret hpair_mw
  -- Step 4 (`Step4eB`): Grönwall integrality, Q=I collapse, joint radical quotient, & direction extraction!
  obtain ⟨D4b, hsum4b⟩ := B.sec4b U_fin T_fin lam_fin t_T t_neg1 c_fin J_fin π_fin γ_fin t_i_fin
    hπ_surj hlam_t hlam_neg1 ht_sq hconj hc2 ht_i_center
  have _hgron := step4eB_gronwall_volume_integrality D4b
  have _hpl := step4eB_two_placement_collapse D4b
  obtain ⟨W, _, _, _, L_i, R_U, ξ, χ_i, hLi_sq, hχ_i, hpos_ξ, hReq, hgram⟩ :=
    step4eB_direction_extraction_nonreal D4b hlam_t hlam_neg1 hconj hc2
      π_fin hπ_surj γ_fin ht_i_center χ B.hnonreal r hsum4b
  -- Step 5 (`Step4eC`): Lemma 5.1 nontorsion, coset unit directions, stage tracking, & telescoping!
  obtain ⟨D5c, hC0_eq, hη_eq, hρ_eq⟩ := B.sec5c J_fin π_fin hπ_surj γ_fin
  let _ := D5c.instFinTc
  have hc_5c : ∀ i : Fin r,
      8 * ((r * Fintype.card H : ℕ) : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) *
        (Real.exp ((B.g : ℝ) / 2 + 4 * (B.g : ℝ) ^ 2) * (∑ t : D5c.T_c, D5c.C0_tc t) +
          D5c.η_ret * D5c.ρ_plus) < (B.c i) ^ 2 := by
    rw [hC0_eq, hη_eq, hρ_eq]; exact B.hc
  obtain ⟨_, _, _, _, _, hR_pos_5c, hC_le_5c, hc_dom_5c⟩ :=
    step4eC_calib_retention_telescoping D5c r (r * Fintype.card H) B.c hc_5c
  have hR_pos : 0 < R_star := by dsimp only [R_star]; rw [← hC0_eq, ← hη_eq, ← hρ_eq]; exact hR_pos_5c
  have hC_le : D5c.C_final ≤ R_star := by
    dsimp only [R_star]; rw [← hC0_eq, ← hη_eq, ← hρ_eq]; exact hC_le_5c
  have hc_dom : ∀ i : Fin r,
      (8 * ((r * Fintype.card H : ℕ) : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) * R_star) <
        (B.c i) ^ 2 := by
    intro i
    have hi := hc_dom_5c i
    rw [hC0_eq, hη_eq, hρ_eq] at hi
    exact hi
  -- Step 6 (`Step3b1`): prove relation bound Eq. `(6.6)`!
  let ζ : Fin r × H → W := fun p => cSmulOfIsom L_i ((χ_i p.1 p.2 : ℂ)⁻¹) (ξ p.1)
  have hrel : ∀ v : Fin r × H → B.𝒪, pointMapNonreal Q (fun p => (v p : E)) = 0 →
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
    · have hcard : Fintype.card (Fin r × H) = r * Fintype.card H := by
        simp [Fintype.card_prod]
      let eIdx : Fin (r * Fintype.card H) ≃ Fin r × H := (Fintype.equivFinOfCardEq hcard).symm
      have hV_eq : ∑ idx : Fin (r * Fintype.card H), ∑ τ : E →+* ℝ, |τ (v (eIdx idx) : E)| ^ 2 = V := by
        calc ∑ idx : Fin (r * Fintype.card H), ∑ τ : E →+* ℝ, |τ (v (eIdx idx) : E)| ^ 2
            = ∑ p : Fin r × H, ∑ τ : E →+* ℝ, |τ (v p : E)| ^ 2 :=
                Fintype.sum_equiv eIdx _ _ fun _ => rfl
          _ = V := Fintype.sum_prod_type _
      have hbound := step3b1_relation_bound B.ha2 hR_pos B.heN
        (B.hslope U_fin J_fin π_fin hπ_surj γ_fin t_i_fin D5c hR_pos hC_le
          Q hQ_embed hQ_eq W L_i R_U ξ χ_i hLi_sq hχ_i hpos_ξ hReq hgram eIdx)
        (fun idx => (v (eIdx idx) : E))
        (‖∑ i : Fin r, ∑ a : H, (B.c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2)
        ⟨v, fun _ => rfl, hv_ker, rfl⟩
        (by rw [hV_eq]; exact hVpos) (sq_nonneg _)
      rw [hV_eq] at hbound
      exact hbound
  have hdat : Prop64LowerBoundData ρE ν χ r := by
    refine Or.inr ⟨W, inferInstance, inferInstance, pointMapNonreal Q, B.𝒪, ζ, B.c,
      8 * ((r * Fintype.card H : ℕ) : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) * R_star,
      hequiv, B.h𝒪_clear, hgram, hc_dom, ?_⟩
    intro v hv
    have hfe : (inferInstance : Fintype H) = Fintype.ofFinite H := Subsingleton.elim _ _
    rw [← hfe]
    exact hrel v hv
  have hmult : r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) :=
    prop_lower_bound_ekernel_to_homMultiplicity ρE ν χ (pointMapNonreal Q) hequiv B.𝒪 B.h𝒪_clear
      ζ hgram B.c
      (8 * ((r * Fintype.card H : ℕ) : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) * R_star)
      hc_dom hrel
  exact ⟨⟨Q, hQ_embed, hQ_eq⟩, hR_pos, hdat, hmult⟩

/-- **End-to-End Assembly from Separated Outside Inputs (Real-Character Case):**
Chains `Step4eA`, `Step4eB`, `Step4eC`, `Step2c2`, `Step1c3`, and `Step3b1` on the real-character
side to prove `Prop64LowerBoundData ρE ν χ r ∧ r ≤ homMultiplicity ...`! -/
theorem prop64_from_separated_inputs_real
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ)
    (B : Prop64SeparatedInputsReal ρE ν χ r) :
    let R_star : ℝ := Real.exp ((B.g : ℝ) / 2 + 4 * (B.g : ℝ) ^ 2) * B.C0_sum + B.η_ret * B.ρ_plus
    (∃ Q : Fin r → W_mw,
      (∀ i, B.desc.embedMW (Q i) = B.desc.Q_bar i) ∧
      (∀ i a, ((χ a : ℂ) = 1 → ρE a (Q i) = Q i) ∧ ((χ a : ℂ) = -1 → ρE a (Q i) = -(Q i)))) ∧
    0 < R_star ∧
    Prop64LowerBoundData ρE ν χ r ∧
    r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  let _ := B.lift.instGroupK
  let _ := B.lift.instGroupGfin
  let _ := B.lift.instFinGfin
  let _ := B.lift.instFinBlk
  let _ := B.desc.instAddWalg
  let _ := B.desc.instModWalg
  let _ := B.desc.instFieldP
  let _ := B.desc.instFieldK
  let _ := B.desc.instAlgPK
  set R_star : ℝ := Real.exp ((B.g : ℝ) / 2 + 4 * (B.g : ℝ) ^ 2) * B.C0_sum + B.η_ret * B.ρ_plus
  -- Step 1 (`Step4eA`): construct provably finite `U_fin, T_fin ◁ U_fin, J_fin ≤ U_fin, π_fin, γ_fin, t_i_fin`!
  obtain ⟨U_fin, hGrpU, hFinU, T_fin, hT_norm, lam_fin, t_T, t_neg1, c_fin, J_fin, hFinJ,
    π_fin, γ_fin, t_i_fin, hπ_surj, hlam_t, hlam_neg1, ht_sq, hconj, hc2,
    _, _, _, _, _, _, ht_i_center⟩ :=
    step4eA_finite_subgroup_reduction B.lift
  -- Step 2 (`Step2c2`): genuinely descend `Q_bar : Fin r → W_alg` to `Q : Fin r → W_mw`!
  obtain ⟨Q, hQ_embed, _hQ_ratios⟩ := step2c2_descend_points_to_mw B.desc
  -- Step 3 (`Step1c3`): prove real-character eigenrelations of `Q` from UNCONDITIONAL `OutsidePairEquivData`!
  have hY_nz_mw : ∀ x : W_mw, B.desc.Y_coord_alg (B.desc.embedMW x) ≠ 0 :=
    fun x => B.desc.hY_nz (B.desc.embedMW x)
  have hY_sep_mw : ∀ x y : W_mw, x ≠ y → ∀ c : B.desc.K_alg,
      B.desc.Y_coord_alg (B.desc.embedMW x) ≠ c • B.desc.Y_coord_alg (B.desc.embedMW y) :=
    fun x y hxy => B.desc.hY_sep _ _ (fun h => hxy (B.desc.hembed_inj h))
  have hpos_mw : ∀ (i : Fin r) (a : H), (χ a : ℂ) = 1 →
      OutsidePairEquivData B.g B.desc.l₀ B.n_B B.N_cut (Fintype.card H)
        B.κ_euler B.a₀ B.a₁ B.D₁ B.p_ret B.𝒪_loc
        (B.desc.Y_coord_alg (B.desc.embedMW (Q i)))
        (B.desc.Y_coord_alg (B.desc.embedMW (ρE a (Q i))))
        (B.desc.Y_coord_alg (B.desc.embedMW (Q i))) := by
    intro i a h1
    rw [B.desc.hembed_equiv a (Q i), hQ_embed i]
    exact B.hequiv_pos i a h1
  have hneg_mw : ∀ (i : Fin r) (a : H), (χ a : ℂ) = -1 →
      OutsidePairEquivData B.g B.desc.l₀ B.n_B B.N_cut (Fintype.card H)
        B.κ_euler B.a₀ B.a₁ B.D₁ B.p_ret B.𝒪_loc
        (B.desc.Y_coord_alg (B.desc.embedMW (-(Q i))))
        (B.desc.Y_coord_alg (B.desc.embedMW (ρE a (Q i))))
        (B.desc.Y_coord_alg (B.desc.embedMW (Q i))) := by
    intro i a hm1
    rw [B.desc.hembed_equiv a (Q i), map_neg, hQ_embed i]
    exact B.hequiv_neg i a hm1
  obtain ⟨hQ_eig, heigen⟩ :=
    step1c3_eigen_real ρE χ Q B.desc.hl₀ B.hn_B B.hN_cut B.𝒪_loc
      (fun x => B.desc.Y_coord_alg (B.desc.embedMW x)) hY_nz_mw hY_sep_mw
      B.hκ_euler B.ha₀ B.ha₁ B.hD₁ B.hp_ret hpos_mw hneg_mw
  -- Step 4 (`Step4eB`): Grönwall integrality, Q=I collapse, joint radical quotient, & real extraction!
  obtain ⟨D4b, hsum4b⟩ := B.sec4b U_fin T_fin lam_fin t_T t_neg1 c_fin J_fin π_fin γ_fin t_i_fin
    hπ_surj hlam_t hlam_neg1 ht_sq hconj hc2 ht_i_center
  have _hgron := step4eB_gronwall_volume_integrality D4b
  have _hpl := step4eB_two_placement_collapse D4b
  obtain ⟨W, _, _, _, L_i, R_U, ζ, hLi_sq, hpos_ζ, hReq, hgram⟩ :=
    step4eB_direction_extraction_real D4b hlam_t hlam_neg1 hconj hc2
      π_fin hπ_surj γ_fin ht_i_center χ B.hreal r hsum4b
  -- Step 5 (`Step4eC`): Lemma 5.1 nontorsion, coset unit directions, stage tracking, & telescoping!
  obtain ⟨D5c, hC0_eq, hη_eq, hρ_eq⟩ := B.sec5c J_fin π_fin hπ_surj γ_fin
  let _ := D5c.instFinTc
  have hc_5c : ∀ i : Fin r,
      8 * (r : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) *
        (Real.exp ((B.g : ℝ) / 2 + 4 * (B.g : ℝ) ^ 2) * (∑ t : D5c.T_c, D5c.C0_tc t) +
          D5c.η_ret * D5c.ρ_plus) < (B.c i) ^ 2 := by
    rw [hC0_eq, hη_eq, hρ_eq]; exact B.hc
  obtain ⟨_, _, _, _, _, hR_pos_5c, hC_le_5c, hc_dom_5c⟩ :=
    step4eC_calib_retention_telescoping D5c r r B.c hc_5c
  have hR_pos : 0 < R_star := by dsimp only [R_star]; rw [← hC0_eq, ← hη_eq, ← hρ_eq]; exact hR_pos_5c
  have hC_le : D5c.C_final ≤ R_star := by
    dsimp only [R_star]; rw [← hC0_eq, ← hη_eq, ← hρ_eq]; exact hC_le_5c
  have hc_dom : ∀ i : Fin r,
      (8 * (r : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) * R_star) < (B.c i) ^ 2 := by
    intro i
    have hi := hc_dom_5c i
    rw [hC0_eq, hη_eq, hρ_eq] at hi
    exact hi
  -- Step 6 (`Step3b1`): prove relation bound Eq. `(6.6)`!
  have hrel : ∀ v : Fin r → B.𝒪, pointMapReal Q (fun i => (v i : E)) = 0 →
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
    · exact step3b1_relation_bound B.ha2 hR_pos B.heN
        (B.hslope U_fin J_fin π_fin hπ_surj γ_fin t_i_fin D5c hR_pos hC_le
          Q hQ_embed hQ_eig W L_i R_U ζ hLi_sq hpos_ζ hReq hgram)
        (fun i => (v i : E))
        (‖∑ i : Fin r, (B.c i * ν (v i : E)) • ζ i‖ ^ 2)
        ⟨v, fun _ => rfl, hv_ker, rfl⟩
        hVpos (sq_nonneg _)
  have hdat : Prop64LowerBoundData ρE ν χ r :=
    Or.inl ⟨B.hreal, W, inferInstance, inferInstance, pointMapReal Q, B.𝒪, ζ, B.c,
      8 * (r : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) * R_star,
      heigen, B.h𝒪_clear, hgram, hc_dom, hrel⟩
  have hmult : r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) :=
    prop_lower_bound_real_char_rmark ρE ν χ B.hreal (pointMapReal Q) heigen B.𝒪 B.h𝒪_clear
      ζ hgram B.c (8 * (r : ℝ) * ((4 * (B.g + 1) * (B.g + 2) : ℕ) : ℝ) * R_star)
      hc_dom hrel
  exact ⟨⟨Q, hQ_embed, hQ_eig⟩, hR_pos, hdat, hmult⟩

/-- **Unified Assembly from Separated Outside Inputs (`prop64_from_separated_inputs`).** -/
theorem prop64_from_separated_inputs
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Finite H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ)
    (hB : Prop64SeparatedInputs ρE ν χ r) :
    Prop64LowerBoundData ρE ν χ r ∧
    r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  let _ : Fintype H := Fintype.ofFinite H
  rcases hB with hr0 | hBr | hBn
  · subst hr0; exact prop64_r_zero ρE ν χ
  · obtain ⟨Br⟩ := hBr
    have h := prop64_from_separated_inputs_real ρE ν χ r Br
    exact ⟨h.2.2.1, h.2.2.2⟩
  · obtain ⟨Bn⟩ := hBn
    have h := prop64_from_separated_inputs_nonreal ρE ν χ r Bn
    exact ⟨h.2.2.1, h.2.2.2⟩

end BSDArtinCMRM.Inputs
