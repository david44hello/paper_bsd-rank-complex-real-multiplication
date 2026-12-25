-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Proofs.BrauerAssembly
public import BSDArtinCMRM.Proofs.RMDichotomyWiring
public import BSDArtinCMRM.Proofs.Step3CMField
public import BSDArtinCMRM.Proofs.Block1InterfaceWiring
public import BSDArtinCMRM.Proofs.VirtualQuotientAndStrip
public import BSDArtinCMRM.Proofs.FourIntervalGainAverage
public import BSDArtinCMRM.Proofs.Block4FullClosure
public import BSDArtinCMRM.Proofs.EquivarianceAndIntegratedProp64
public import BSDArtinCMRM.Proofs.Block5FullClosure
public import BSDArtinCMRM.Inputs.Assembly

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators
open CategoryTheory

/-! ### Theorem 2.4 Step 3 Split-Field Specialization & Theorem 2.6(i)–(ii) Assembly Proofs -/

/-- **Theorem 2.4 Step 3 Specialization on `CyclicCMReductionData`:**
Applies `cm_step3_rosati_forces_cm_field` and `cm_step3_double_centralizer_division` directly to
`D.splitMatIso i j`, `D.splitRosati i j`, and `D.splitRealIso i j` on any `D : CyclicCMReductionData H`,
proving that `D.splitField i j = fixedSubfieldOfInvolution (D.splitRosati i j)` is totally real of
degree `D.splitRealDim i j`, `D.splitCMField i j` is a CM field of degree `2` over `D.splitField i j`
and degree `D.splitMatDeg i j` over `D.centerField i`. -/
theorem cyclicCMReductionData_step3_fields_proof
    {H mwSpaceQ : Type} [Group H] [Fintype H] [IsCyclic H]
    [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH)
    (i : Fin D.numFactors) (j : Fin (D.numSplit i)) :
    NumberField.IsTotallyReal (D.splitField i j) ∧
    Module.finrank ℚ (D.splitField i j) = D.splitRealDim i j ∧
    NumberField.IsCMField (D.splitCMField i j) ∧
    Module.finrank (D.splitField i j) (D.splitCMField i j) = 2 ∧
    IsEmpty (D.splitCMField i j →+* ℝ) ∧
    Module.finrank (D.centerField i) (D.splitCMField i j) = D.splitMatDeg i j := by
  have hcm := Proofs.cm_step3_rosati_forces_cm_field
    (D.splitRosati i j) (D.splitRosati_inv i j) (D.splitRealIso i j) (D.splitRosati_pos i j)
  have hdiv : ∀ X : Matrix (Fin (D.splitMatDeg i j)) (Fin (D.splitMatDeg i j)) (D.centerField i),
      D.splitMatAut i j X = X → X ≠ 0 →
      ∃ Y, D.splitMatAut i j Y = Y ∧ X * Y = 1 ∧ Y * X = 1 := by
    intro X hX hX0
    let xFix : fixedSubalgebra (D.splitMatAut i j) := ⟨X, hX⟩
    have hx_ne : D.splitMatIso i j xFix ≠ 0 := by
      intro h0
      have h1 : xFix = 0 := (D.splitMatIso i j).injective (h0.trans (map_zero _).symm)
      exact hX0 (congrArg Subtype.val h1)
    let yFix : fixedSubalgebra (D.splitMatAut i j) :=
      (D.splitMatIso i j).symm (D.splitMatIso i j xFix)⁻¹
    refine ⟨yFix.1, yFix.2, ?_, ?_⟩
    · have hmul : xFix * yFix = 1 := (D.splitMatIso i j).injective (by
        rw [map_mul, map_one, AlgEquiv.apply_symm_apply, mul_inv_cancel₀ hx_ne])
      exact congrArg Subtype.val hmul
    · have hmul : yFix * xFix = 1 := (D.splitMatIso i j).injective (by
        rw [map_mul, map_one, AlgEquiv.apply_symm_apply, inv_mul_cancel₀ hx_ne])
      exact congrArg Subtype.val hmul
  have hstep := Proofs.cm_step3_double_centralizer_division (D.splitMatAut i j) hdiv
  obtain ⟨_, T, _, hfix_iff, hfin_T⟩ := hstep
  have hfin_deg : Module.finrank (D.centerField i) (D.splitCMField i j) = D.splitMatDeg i j := by
    have heq : fixedSubalgebra (D.splitMatAut i j) =
        Algebra.adjoin (D.centerField i) {(T : Matrix (Fin (D.splitMatDeg i j)) (Fin (D.splitMatDeg i j)) (D.centerField i))} := by
      ext X; exact hfix_iff X
    rw [← (D.splitMatIso i j).toLinearEquiv.finrank_eq, heq, hfin_T]
  exact ⟨hcm.2.1, hcm.2.2.1, hcm.2.2.2.1, hcm.2.2.2.2.1, hcm.2.2.2.2.2.1, hfin_deg⟩

/-- **Theorem 2.6(i)** (`thm:brauer-assembly`, Potentially CM assembly over `Gal(K/F)`):
proves `lFunK_iso` and `lFunK_prod` from dual local Euler products, invokes Theorem 2.4
(`thm_cm_cyclic_reduction_proof`) with `Prop64LowerBoundData` on split-CM factors, and proves
Eq. (2.2) cyclic factorization from `lFun_cyclic_factor_proved`! -/
theorem thm_brauer_assembly_cm_proof
    {F P : Type} [Field F] [NumberField F] [Field P] [NumberField P]
    [Algebra F P] [IsGalois F P]
    (S : PotentiallyCMSystem F P) (ρ : FDRep ℂ (S.K ≃ₐ[F] S.K)) :
    AnalyticVanishingOrder (S.lFunK ρ) (homMultiplicity ρ S.mwRepK) := by
  classical
  have hL_ana : ∀ r : FDRep ℂ (S.K ≃ₐ[F] S.K),
      AnalyticOnNhd ℂ (S.lFunK r) Set.univ ∧ analyticOrderAt (S.lFunK r) 1 ≠ ⊤ :=
    fun r => Proofs.completed_lFun_entire_and_nonzero_germ _ (S.lFunK_completed r)
  have hL_analytic : ∀ r : FDRep ℂ (S.K ≃ₐ[F] S.K), AnalyticOnNhd ℂ (S.lFunK r) Set.univ :=
    fun r => (hL_ana r).1
  have hL_iso : ∀ {ρ₁ ρ₂ : FDRep ℂ (S.K ≃ₐ[F] S.K)},
      Nonempty (ρ₁ ≅ ρ₂) → S.lFunK ρ₁ = S.lFunK ρ₂ := fun h =>
    lFun_iso_of_eulerProduct S.eulerK S.lFunK hL_analytic S.lFunK_euler h
  have hL_prod : ∀ ρ₁ ρ₂ : FDRep ℂ (S.K ≃ₐ[F] S.K),
      S.lFunK (prodFDRep ρ₁ ρ₂) = fun s => S.lFunK ρ₁ s * S.lFunK ρ₂ s := fun ρ₁ ρ₂ =>
    lFun_prod_of_eulerProduct S.eulerK S.lFunK hL_analytic S.lFunK_euler ρ₁ ρ₂
  refine brauer_assembly_core S.mwRepK S.lFunK hL_ana hL_iso hL_prod ?_ ρ
  intro H _ χ
  have hlow : ∀ ψ : H →* ℂˣ,
      analyticOrderNatAt (S.lFunK (indSubgroupFDRep H (oneDimFDRep ψ))) 1 ≤
        homMultiplicity (oneDimFDRep ψ) (resFDRep H.subtype S.mwRepK) := by
    intro ψ
    have hred := thm_cm_cyclic_reduction_proof (S.cyclicRed H) (S.split_cm_prop64 H) ψ
    have hcyc_ana_eu := Proofs.cyclicCMReductionData_lFun_analytic_and_euler (S.cyclicRed H) ψ
    have hcyc_lFun : (S.cyclicRed H).lFun ψ = S.lFunK (indSubgroupFDRep H (oneDimFDRep ψ)) :=
      (Proofs.global_lFun_indSubgroup_eq_single S.eulerK H (oneDimFDRep ψ)
        (S.lFunK (indSubgroupFDRep H (oneDimFDRep ψ))) ((S.cyclicRed H).lFun ψ)
        (hL_analytic _) hcyc_ana_eu.1 (S.lFunK_euler _) hcyc_ana_eu.2.2).symm
    have hcyc_mw : Nonempty ((S.cyclicRed H).mwRep ≅ resFDRep H.subtype S.mwRepK) :=
      ⟨Proofs.ratBaseChange_res_iso H.subtype S.mwRepKQ⟩
    rw [hcyc_lFun, homMultiplicity_congr ⟨Iso.refl _⟩ hcyc_mw] at hred
    exact hred
  have hfac : S.lFunBaseK = fun s =>
      ∏ ψ : H →* ℂˣ, S.lFunK (indSubgroupFDRep H (oneDimFDRep ψ)) s :=
    funext (lFun_cyclic_factor_proved S.lFunK hL_ana hL_iso hL_prod H)
  have hsum_ord : analyticOrderNatAt S.lFunBaseK 1 =
      ∑ ψ : H →* ℂˣ, analyticOrderNatAt (S.lFunK (indSubgroupFDRep H (oneDimFDRep ψ))) 1 := by
    rw [hfac]
    exact (analyticOrderNatAt_finset_prod Finset.univ
      (fun ψ => S.lFunK (indSubgroupFDRep H (oneDimFDRep ψ)))
      (fun ψ _ => hL_ana _)).2.2
  have hsum_mult : ∑ ψ : H →* ℂˣ, homMultiplicity (oneDimFDRep ψ) (resFDRep H.subtype S.mwRepK) =
      Module.finrank ℂ S.mwRepK :=
    sum_homMultiplicity_cyclic (resFDRep H.subtype S.mwRepK)
  have hupper_K : Module.finrank ℂ (ratBaseChangeFDRep S.mwRepKQ) ≤
      analyticOrderNatAt S.lFunBaseK 1 := by
    refine (Proofs.cm_upper_bound_K_of_split_bounds S.mwRepKQ S.eulerK S.lFunK
      hL_analytic S.lFunK_euler (S.cyclicRed (⊥ : Subgroup (S.K ≃ₐ[F] S.K))) ?_).2.2.2
    intro i j σ
    have : NumberField.IsTotallyReal ((S.cyclicRed (⊥ : Subgroup (S.K ≃ₐ[F] S.K))).splitField i j) :=
      (cyclicCMReductionData_step3_fields_proof (S.cyclicRed (⊥ : Subgroup (S.K ≃ₐ[F] S.K))) i j).1
    exact Proofs.rm_upper_bound_of_closure_data σ _ _ _ (S.split_cm_upper_samples i j σ)
  have hsq := cyclic_sum_squeeze
    (fun ψ : H →* ℂˣ => analyticOrderNatAt (S.lFunK (indSubgroupFDRep H (oneDimFDRep ψ))) 1)
    (fun ψ : H →* ℂˣ => homMultiplicity (oneDimFDRep ψ) (resFDRep H.subtype S.mwRepK))
    hlow
    (by rw [hsum_mult, ← hsum_ord]; exact hupper_K)
  exact hsq χ

/-- **Theorem 2.6(ii)** (`thm:brauer-assembly`, Self-adjoint RM assembly over `Gal(K/F)`):
proves `lFunSigmaK_iso` and `lFunSigmaK_prod` from dual local Euler products, handles both uniform
branches (`C = E` via `Prop64LowerBoundData` on `S.mwRepE`, and `C = M` deriving `δ`,
`HasTwistedAut` on `S.mwRepSigmaK σ`, global `L(σ, Ind_H (χ · δ|_H)) = L(σ, Ind_H χ)` from
pure-complex local `M`-actions + projection formula, and `Prop64LowerBoundData` over
`H₀ = (cmAct.comp H.subtype).ker`), and proves Eq. (2.2) cyclic factorization! -/
theorem thm_brauer_assembly_rm_proof
    {F R P E : Type} [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (σ : E →+* ℝ) (ρ : FDRep ℂ (S.K ≃ₐ[F] S.K)) :
    AnalyticVanishingOrder (S.lFunSigmaK σ ρ) (homMultiplicity ρ (S.mwRepSigmaK σ)) := by
  classical
  have hL_ana : ∀ (σ' : E →+* ℝ) (r : FDRep ℂ (S.K ≃ₐ[F] S.K)),
      AnalyticOnNhd ℂ (S.lFunSigmaK σ' r) Set.univ ∧ analyticOrderAt (S.lFunSigmaK σ' r) 1 ≠ ⊤ := by
    intro σ' r
    have h31 := Proofs.prop31_completed_lFun_entire_and_nonzero_germ _ (S.lFunSigmaK_prop31 σ' r)
    exact ⟨h31.1, h31.2.1⟩
  have hL_analytic : ∀ σ' r, AnalyticOnNhd ℂ (S.lFunSigmaK σ' r) Set.univ :=
    fun σ' r => (hL_ana σ' r).1
  have hL_iso : ∀ {ρ₁ ρ₂ : FDRep ℂ (S.K ≃ₐ[F] S.K)},
      Nonempty (ρ₁ ≅ ρ₂) → S.lFunSigmaK σ ρ₁ = S.lFunSigmaK σ ρ₂ := fun h =>
    lFun_iso_of_eulerProduct (S.eulerSigmaK σ) (S.lFunSigmaK σ)
      (hL_analytic σ) (S.lFunSigmaK_euler σ) h
  have hL_prod : ∀ ρ₁ ρ₂ : FDRep ℂ (S.K ≃ₐ[F] S.K),
      S.lFunSigmaK σ (prodFDRep ρ₁ ρ₂) = fun s => S.lFunSigmaK σ ρ₁ s * S.lFunSigmaK σ ρ₂ s :=
    fun ρ₁ ρ₂ => lFun_prod_of_eulerProduct (S.eulerSigmaK σ) (S.lFunSigmaK σ)
      (hL_analytic σ) (S.lFunSigmaK_euler σ) ρ₁ ρ₂
  refine brauer_assembly_core (S.mwRepSigmaK σ) (S.lFunSigmaK σ)
    (hL_ana σ) hL_iso hL_prod ?_ ρ
  intro H _ χ
  have hlow : ∀ ψ : H →* ℂˣ,
      analyticOrderNatAt (S.lFunSigmaK σ (indSubgroupFDRep H (oneDimFDRep ψ))) 1 ≤
        homMultiplicity (oneDimFDRep ψ) (resFDRep H.subtype (S.mwRepSigmaK σ)) := by
    obtain ⟨centralizerEmbed, centralizerEmbed_inj, centralizerEmbed_E, _⟩ :=
      Proofs.centralizerEmbed_of_realHodgeAction_C S.centralizerHodgeAct S.centralizerHodgeAct_inj
        S.centralizerHodgeAct_C S.centralizerHodgeAct_E
    have hbranch := Proofs.rm_dichotomy_to_assembly_branch (C := S.centralizer)
      S.mwRepE S.eulerSigmaK S.lFunSigmaK hL_analytic
      S.lFunSigmaK_euler centralizerEmbed centralizerEmbed_inj centralizerEmbed_E
      S.centralizerAct S.mwRepE_centralizer_semilinear
      (fun σ' v => let ⟨actC, _, hsemi⟩ := S.localCentralizerAct σ' v; ⟨actC, hsemi⟩)
      (fun H _ σ' ψ => (Inputs.prop64_from_separated_inputs _ σ' ψ _
        (S.prop64_on_centralizer_ker H σ' ψ)).1)
    rcases hbranch with hdirect | hcm
    · intro ψ
      have hge := homMultiplicity_ge_of_prop64LowerBoundData (S.mwRepE.comp H.subtype) σ ψ
        (analyticOrderNatAt (S.lFunSigmaK σ (indSubgroupFDRep H (oneDimFDRep ψ))) 1)
        (hdirect σ H ψ)
      have hiso : resFDRep H.subtype (S.mwRepSigmaK σ) ≅
          baseChangeFDRep (Complex.ofRealHom.comp σ) (S.mwRepE.comp H.subtype) :=
        resBaseChangeIso H.subtype (Complex.ofRealHom.comp σ) S.mwRepE
      rw [homMultiplicity_congr ⟨Iso.refl _⟩ ⟨hiso⟩]
      exact hge
    · rcases hcm with ⟨M, _, _, _, _, _, _, hdeg, cmAct, _, hsemiMW, hlocalAct, hprop64⟩
      let δ : (S.K ≃ₐ[F] S.K) →* ℂˣ := quadCharOfAct hdeg cmAct
      let δH : H →* ℂˣ := δ.comp H.subtype
      have hδ2 : ∀ h : H, δH h ^ 2 = 1 := fun h => quadCharOfAct_sq hdeg cmAct (h : S.K ≃ₐ[F] S.K)
      have hker_eq : δH.ker = (cmAct.comp H.subtype).ker := by
        ext h
        simp only [MonoidHom.mem_ker, δH, δ, MonoidHom.comp_apply, Subgroup.coe_subtype,
          quadCharOfAct, MonoidHom.coe_mk, OneHom.coe_mk]
        split_ifs with h1
        · simp [h1]
        · constructor
          · intro hneg; exact absurd (congrArg Units.val hneg) (by norm_num)
          · intro h1'; exact absurd h1' h1
      have htw_δ : HasTwistedAut (resFDRep H.subtype (S.mwRepSigmaK σ)) δH := by
        have htw0 : HasTwistedAut
            (baseChangeFDRep (Complex.ofRealHom.comp σ) (S.mwRepE.comp H.subtype)) δH := by
          have hcomp : quadCharOfAct hdeg (cmAct.comp H.subtype) = δH :=
            quadCharOfAct_comp hdeg cmAct H.subtype
          rw [← hcomp]
          exact rm_cm_branch_hasTwistedAut_of_cm_field hdeg (cmAct.comp H.subtype)
            (S.mwRepE.comp H.subtype) (fun h x w => hsemiMW (h : S.K ≃ₐ[F] S.K) x w) σ
        obtain ⟨α, hα⟩ := htw0
        let e := resBaseChangeIso H.subtype (Complex.ofRealHom.comp σ) S.mwRepE
        let eLin : (resFDRep H.subtype (S.mwRepSigmaK σ) : Type) ≃ₗ[ℂ]
            (baseChangeFDRep (Complex.ofRealHom.comp σ) (S.mwRepE.comp H.subtype) : Type) :=
          { toFun := fdrepHomLinear e.hom
            invFun := fdrepHomLinear e.inv
            map_add' := (fdrepHomLinear e.hom).map_add
            map_smul' := (fdrepHomLinear e.hom).map_smul
            left_inv := fun v => by
              have h : fdrepHomLinear (e.hom ≫ e.inv) v = v := by rw [e.hom_inv_id]; rfl
              exact h
            right_inv := fun v => by
              have h : fdrepHomLinear (e.inv ≫ e.hom) v = v := by rw [e.inv_hom_id]; rfl
              exact h }
        refine ⟨(eLin.trans α).trans eLin.symm, fun h v => ?_⟩
        have he1 : eLin ((resFDRep H.subtype (S.mwRepSigmaK σ)).ρ h (eLin.symm (α (eLin v)))) =
            (baseChangeFDRep (Complex.ofRealHom.comp σ) (S.mwRepE.comp H.subtype)).ρ h (α (eLin v)) := by
          have hc := fdrep_hom_comm e.hom h (eLin.symm (α (eLin v)))
          change eLin ((resFDRep H.subtype (S.mwRepSigmaK σ)).ρ h (eLin.symm (α (eLin v)))) =
            (baseChangeFDRep (Complex.ofRealHom.comp σ) (S.mwRepE.comp H.subtype)).ρ h
              (eLin (eLin.symm (α (eLin v)))) at hc
          rwa [eLin.apply_symm_apply] at hc
        apply eLin.injective
        simp only [LinearEquiv.trans_apply]
        rw [he1, hα h (eLin v), map_smul, eLin.apply_symm_apply]
        have hc2 := fdrep_hom_comm e.hom h v
        change eLin ((resFDRep H.subtype (S.mwRepSigmaK σ)).ρ h v) =
          (baseChangeFDRep (Complex.ofRealHom.comp σ) (S.mwRepE.comp H.subtype)).ρ h (eLin v) at hc2
        rw [hc2]
      have htw_loc : ∀ v : (S.eulerSigmaK σ).Place,
          HasTwistedAut ((S.eulerSigmaK σ).localV v) (δ⁻¹.comp ((S.eulerSigmaK σ).toG v)) := by
        intro v
        obtain ⟨actM, hsemi_v⟩ := hlocalAct σ v
        have hcomp : quadCharOfAct hdeg (cmAct.comp ((S.eulerSigmaK σ).toG v)) =
            δ⁻¹.comp ((S.eulerSigmaK σ).toG v) := by
          rw [quadCharOfAct_inv hdeg cmAct]
          exact quadCharOfAct_comp hdeg cmAct ((S.eulerSigmaK σ).toG v)
        rw [← hcomp]
        exact rm_cm_branch_hasTwistedAut_of_ringAction hdeg (cmAct.comp ((S.eulerSigmaK σ).toG v))
          ((S.eulerSigmaK σ).localV v) actM hsemi_v
      have hlFun_δ : ∀ ψ : H →* ℂˣ,
          S.lFunSigmaK σ (indSubgroupFDRep H (oneDimFDRep (ψ * δH))) =
            S.lFunSigmaK σ (indSubgroupFDRep H (oneDimFDRep ψ)) := fun ψ =>
        lFun_ind_twist_eq_of_eulerProduct (S.eulerSigmaK σ) (S.lFunSigmaK σ)
          (hL_analytic σ) (S.lFunSigmaK_euler σ) H ψ δ htw_loc
      let L_H : FDRep ℂ H → (ℂ → ℂ) := fun τ => S.lFunSigmaK σ (indSubgroupFDRep H τ)
      have hLH_ana : ∀ τ, AnalyticOnNhd ℂ (L_H τ) Set.univ ∧ analyticOrderAt (L_H τ) 1 ≠ ⊤ :=
        fun τ => hL_ana σ _
      have hLH_iso : ∀ {τ₁ τ₂ : FDRep ℂ H}, Nonempty (τ₁ ≅ τ₂) → L_H τ₁ = L_H τ₂ :=
        fun ⟨e⟩ => hL_iso ⟨indMapIso H e⟩
      have hLH_prod : ∀ τ₁ τ₂ : FDRep ℂ H, L_H (prodFDRep τ₁ τ₂) = fun s => L_H τ₁ s * L_H τ₂ s :=
        fun τ₁ τ₂ => (hL_iso ⟨indProdIso H τ₁ τ₂⟩).trans (hL_prod _ _)
      have htw_all : ∀ η : QuotChars δH.ker,
          HasTwistedAut (resFDRep H.subtype (S.mwRepSigmaK σ)) η.1 := by
        intro η
        rcases quotChars_of_quad_eq_one_or_self δH hδ2 η with h1 | h2
        · rw [h1]; exact hasTwistedAut_one _
        · rw [h2]; exact htw_δ
      have hlFun_all : ∀ (ψ : H →* ℂˣ) (η : QuotChars δH.ker),
          L_H (oneDimFDRep (ψ * η.1)) = L_H (oneDimFDRep ψ) := by
        intro ψ η
        rcases quotChars_of_quad_eq_one_or_self δH hδ2 η with h1 | h2
        · have hmul1 : ψ * η.1 = ψ := by ext x; rw [h1]; simp
          rw [hmul1]
        · rw [h2]; exact hlFun_δ ψ
      have hsplit : ∀ ψ₀ : δH.ker →* ℂˣ,
          analyticOrderNatAt (L_H (indSubgroupFDRep δH.ker (oneDimFDRep ψ₀))) 1 ≤
            homMultiplicity (oneDimFDRep ψ₀)
              (resFDRep δH.ker.subtype (resFDRep H.subtype (S.mwRepSigmaK σ))) := by
        have htrans : ∀ (K₀ : Subgroup H) (heq : δH.ker = K₀) (ψ₀ : K₀ →* ℂˣ),
            Prop64LowerBoundData (S.mwRepE.comp (H.subtype.comp K₀.subtype)) σ ψ₀
              (analyticOrderNatAt (L_H (indSubgroupFDRep K₀ (oneDimFDRep ψ₀))) 1) →
            analyticOrderNatAt (L_H (indSubgroupFDRep K₀ (oneDimFDRep ψ₀))) 1 ≤
              homMultiplicity (oneDimFDRep ψ₀)
                (resFDRep K₀.subtype (resFDRep H.subtype (S.mwRepSigmaK σ))) := by
          intro K₀ _ ψ₀ hdat
          have hge := homMultiplicity_ge_of_prop64LowerBoundData
            (S.mwRepE.comp (H.subtype.comp K₀.subtype)) σ ψ₀
            (analyticOrderNatAt (L_H (indSubgroupFDRep K₀ (oneDimFDRep ψ₀))) 1) hdat
          have hiso : resFDRep K₀.subtype (resFDRep H.subtype (S.mwRepSigmaK σ)) ≅
              baseChangeFDRep (Complex.ofRealHom.comp σ) (S.mwRepE.comp (H.subtype.comp K₀.subtype)) :=
            mkFDRepIso (LinearEquiv.refl ℂ _) fun _ _ => rfl
          rw [homMultiplicity_congr ⟨Iso.refl _⟩ ⟨hiso⟩]
          exact hge
        intro ψ₀
        refine htrans δH.ker rfl ψ₀ ?_
        have hdat_all : ∀ (K₀ : Subgroup H), K₀ = (cmAct.comp H.subtype).ker →
            ∀ (ψ' : K₀ →* ℂˣ),
              Prop64LowerBoundData (S.mwRepE.comp (H.subtype.comp K₀.subtype)) σ ψ'
                (analyticOrderNatAt (L_H (indSubgroupFDRep K₀ (oneDimFDRep ψ'))) 1) := by
          intro K₀ hK
          subst hK
          exact hprop64 H σ
        exact hdat_all δH.ker hker_eq ψ₀
      intro ψ
      have hidx_pos : 0 < δH.ker.index := by
        rw [Nat.pos_iff_ne_zero]
        exact Subgroup.index_ne_zero_of_finite
      have hscale_mw := index_mul_homMultiplicity_of_twistedAut δH.ker
        (resFDRep H.subtype (S.mwRepSigmaK σ)) ψ htw_all
      have hscale_l := index_mul_order_of_twisted_lFun δH.ker L_H hLH_ana hLH_iso hLH_prod
        ψ (hlFun_all ψ)
      have hmul : δH.ker.index * analyticOrderNatAt (L_H (oneDimFDRep ψ)) 1 ≤
          δH.ker.index * homMultiplicity (oneDimFDRep ψ) (resFDRep H.subtype (S.mwRepSigmaK σ)) := by
        rw [hscale_l, hscale_mw]
        exact hsplit (ψ.comp δH.ker.subtype)
      exact Nat.le_of_mul_le_mul_left hmul hidx_pos
  have hfac : S.lFunSigmaK σ (indSubgroupFDRep (⊥ : Subgroup (S.K ≃ₐ[F] S.K)) (trivialFDRep _)) =
      fun s => ∏ ψ : H →* ℂˣ, S.lFunSigmaK σ (indSubgroupFDRep H (oneDimFDRep ψ)) s :=
    funext (lFun_cyclic_factor_proved (S.lFunSigmaK σ) (hL_ana σ) hL_iso hL_prod H)
  have hsum_ord : analyticOrderNatAt
      (S.lFunSigmaK σ (indSubgroupFDRep (⊥ : Subgroup (S.K ≃ₐ[F] S.K)) (trivialFDRep _))) 1 =
      ∑ ψ : H →* ℂˣ, analyticOrderNatAt (S.lFunSigmaK σ (indSubgroupFDRep H (oneDimFDRep ψ))) 1 := by
    rw [hfac]
    exact (analyticOrderNatAt_finset_prod Finset.univ
      (fun ψ => S.lFunSigmaK σ (indSubgroupFDRep H (oneDimFDRep ψ)))
      (fun ψ _ => hL_ana σ _)).2.2
  have hsum_mult : ∑ ψ : H →* ℂˣ,
      homMultiplicity (oneDimFDRep ψ) (resFDRep H.subtype (S.mwRepSigmaK σ)) =
      Module.finrank ℂ (S.mwRepSigmaK σ) :=
    sum_homMultiplicity_cyclic (resFDRep H.subtype (S.mwRepSigmaK σ))
  have hfin_eq : Module.finrank ℂ (S.mwRepSigmaK σ) = Module.finrank E S.mwSpaceK :=
    finrank_baseChangeFDRep (Complex.ofRealHom.comp σ) S.mwRepE
  have hupper_sigmaK : Module.finrank E S.mwSpaceK ≤
      analyticOrderNatAt
        (S.lFunSigmaK σ (indSubgroupFDRep (⊥ : Subgroup (S.K ≃ₐ[F] S.K)) (trivialFDRep _))) 1 :=
    Proofs.rm_upper_bound_of_closure_data σ _ _ _ (S.upper_bound_sigmaK_samples σ)
  have hsq := cyclic_sum_squeeze
    (fun ψ : H →* ℂˣ => analyticOrderNatAt (S.lFunSigmaK σ (indSubgroupFDRep H (oneDimFDRep ψ))) 1)
    (fun ψ : H →* ℂˣ => homMultiplicity (oneDimFDRep ψ) (resFDRep H.subtype (S.mwRepSigmaK σ)))
    hlow
    (by rw [hsum_mult, hfin_eq, ← hsum_ord]; exact hupper_sigmaK)
  exact hsq χ

end BSDArtinCMRM
