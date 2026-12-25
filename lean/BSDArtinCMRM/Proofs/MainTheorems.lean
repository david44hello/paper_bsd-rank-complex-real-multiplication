-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Proofs.BrauerAssemblyMain
public import BSDArtinCMRM.Proofs.Block1InterfaceWiring

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators
open CategoryTheory

/-! ### Section 7 — Proofs of Theorems 1.1(a)–(b) and 1.2(a)–(e) from Brauer Assembly -/

/-- **Theorem 1.1(a)** (`thm:main-cm`, equivariant Artin rank formula for potentially CM abelian
varieties over arbitrary number fields). -/
theorem main_cm_equivariant_artin_rank_proof
    {F P : Type} [Field F] [NumberField F] [Field P] [NumberField P]
    [Algebra F P] [IsGalois F P]
    (S : PotentiallyCMSystem F P) (ρ : FDRep ℂ (P ≃ₐ[F] P)) :
    AnalyticVanishingOrder (S.lFun ρ) (homMultiplicity ρ S.mwRep) := by
  have hK := thm_brauer_assembly_cm_proof S (resFDRep (AlgEquiv.restrictNormalHom P) ρ)
  rw [homMultiplicity_inflation_invariants (AlgEquiv.restrictNormalHom P)
    (AlgEquiv.restrictNormalHom_surjective S.K) ρ S.mwRepK] at hK
  exact hK

/-- **Theorem 1.1(b)** (`thm:main-cm`, BSD rank specialization). -/
theorem main_cm_bsd_rank_proof
    {F P : Type} [Field F] [NumberField F] [Field P] [NumberField P]
    [Algebra F P] [IsGalois F P]
    (S : PotentiallyCMSystem F P) :
    AnalyticVanishingOrder (S.lFun (trivialFDRep (P ≃ₐ[F] P)))
      (Module.finrank ℂ (Representation.invariants S.mwRep.ρ)) := by
  rw [← homMultiplicity_trivial (P ≃ₐ[F] P) S.mwRep]
  exact main_cm_equivariant_artin_rank_proof S (trivialFDRep (P ≃ₐ[F] P))

/-- **Theorem 1.2(a)** (`thm:main-rm`, individual real-embedding equivariant Artin rank formula). -/
theorem main_rm_embedding_equivariant_rank_proof
    {F R P E : Type} [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (σ : E →+* ℝ) (ρ : FDRep ℂ (P ≃ₐ[F] P)) :
    AnalyticVanishingOrder (S.lFunSigma σ ρ) (homMultiplicity ρ (S.mwRepSigma σ)) := by
  have hK := thm_brauer_assembly_rm_proof S σ (resFDRep (AlgEquiv.restrictNormalHom P) ρ)
  rw [homMultiplicity_inflation_invariants (AlgEquiv.restrictNormalHom P)
    (AlgEquiv.restrictNormalHom_surjective S.K) ρ (S.mwRepSigmaK σ)] at hK
  exact hK

/-- **Theorem 1.2(b)** (`thm:main-rm`, total equivariant Artin rank formula). -/
theorem main_rm_total_equivariant_rank_proof
    {F R P E : Type} [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (ρ : FDRep ℂ (P ≃ₐ[F] P)) :
    AnalyticVanishingOrder (S.lFun ρ) (homMultiplicity ρ S.mwRep) := by
  have hper : ∀ σ : E →+* ℝ,
      AnalyticVanishingOrder (S.lFunSigma σ ρ) (homMultiplicity ρ (S.mwRepSigma σ)) :=
    fun σ => main_rm_embedding_equivariant_rank_proof S σ ρ
  have hprod := analyticOrderNatAt_finset_prod Finset.univ (fun σ : E →+* ℝ => S.lFunSigma σ ρ)
    (fun σ _ => ⟨(hper σ).1, by rw [(hper σ).2]; exact WithTop.coe_ne_top⟩)
  refine ⟨hprod.1, ?_⟩
  have hord_eq : ∀ σ : E →+* ℝ,
      analyticOrderNatAt (S.lFunSigma σ ρ) 1 = homMultiplicity ρ (S.mwRepSigma σ) := by
    intro σ
    simp [analyticOrderNatAt, (hper σ).2]
  have hmult : homMultiplicity ρ S.mwRep = ∑ σ : E →+* ℝ, homMultiplicity ρ (S.mwRepSigma σ) :=
    homMultiplicity_pi_right ρ S.mwRepSigma
  have htot : analyticOrderNatAt (S.lFun ρ) 1 = homMultiplicity ρ S.mwRep := by
    rw [hmult]
    change analyticOrderNatAt (fun s => ∏ σ : E →+* ℝ, S.lFunSigma σ ρ s) 1 = _
    rw [hprod.2.2]
    exact Finset.sum_congr rfl fun σ _ => hord_eq σ
  rw [← htot]
  exact (Nat.cast_analyticOrderNatAt hprod.2.1).symm

/-- **Theorem 1.2(c)** (`thm:main-rm`, embedding independence of `dim_E` and BSD rank equality):
embedding independence is **proved** via flat base change (`finrank_invariants_baseChange`)! -/
theorem main_rm_bsd_rank_and_embedding_independence_proof
    {F R P E : Type} [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) :
    (∀ σ : E →+* ℝ,
      AnalyticVanishingOrder (S.lFunSigma σ (trivialFDRep (P ≃ₐ[F] P))) S.baseEDim) ∧
    (∀ σ₁ σ₂ : E →+* ℝ,
      analyticOrderAt (S.lFunSigma σ₁ (trivialFDRep (P ≃ₐ[F] P))) 1 =
        analyticOrderAt (S.lFunSigma σ₂ (trivialFDRep (P ≃ₐ[F] P))) 1) ∧
    AnalyticVanishingOrder (S.lFun (trivialFDRep (P ≃ₐ[F] P)))
      (Module.finrank ℂ (Representation.invariants S.mwRep.ρ)) := by
  have h1 : ∀ σ : E →+* ℝ,
      AnalyticVanishingOrder (S.lFunSigma σ (trivialFDRep (P ≃ₐ[F] P))) S.baseEDim := by
    intro σ
    have hdim : Module.finrank ℂ (Representation.invariants (S.mwRepSigma σ).ρ) = S.baseEDim := by
      unfold SelfAdjointRMSystem.mwRepSigma
      rw [finrank_invariants_invariantsFDRep (AlgEquiv.restrictNormalHom P)
        (AlgEquiv.restrictNormalHom_surjective S.K) (S.mwRepSigmaK σ)]
      exact finrank_invariants_baseChange (Complex.ofRealHom.comp σ) S.mwRepE
    rw [← hdim, ← homMultiplicity_trivial (P ≃ₐ[F] P) (S.mwRepSigma σ)]
    exact main_rm_embedding_equivariant_rank_proof S σ (trivialFDRep (P ≃ₐ[F] P))
  refine ⟨h1, fun σ₁ σ₂ => by rw [(h1 σ₁).2, (h1 σ₂).2], ?_⟩
  rw [← homMultiplicity_trivial (P ≃ₐ[F] P) S.mwRep]
  exact main_rm_total_equivariant_rank_proof S (trivialFDRep (P ≃ₐ[F] P))

/-- **Theorem 1.2(d)** (`thm:main-rm`, arbitrary intermediate fields `Y` of `P/F`):
embedding independence of `interEDim Y` is **proved** via flat base change! -/
theorem main_rm_intermediate_field_equivariant_rank_proof
    {F R P E : Type} [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (Y : IntermediateField F P)
    (τ : FDRep ℂ Y.fixingSubgroup) :
    (∀ σ : E →+* ℝ,
      AnalyticVanishingOrder (S.lFunSigmaY Y σ τ)
        (homMultiplicity τ (resFDRep Y.fixingSubgroup.subtype (S.mwRepSigma σ)))) ∧
    AnalyticVanishingOrder (S.lFunY Y τ)
      (homMultiplicity τ (resFDRep Y.fixingSubgroup.subtype S.mwRep)) ∧
    (∀ σ : E →+* ℝ,
      AnalyticVanishingOrder (S.lFunSigmaY Y σ (trivialFDRep Y.fixingSubgroup))
        (S.interEDim Y)) ∧
    AnalyticVanishingOrder (S.lFunY Y (trivialFDRep Y.fixingSubgroup))
      (Module.finrank ℂ (Representation.invariants
        (resFDRep Y.fixingSubgroup.subtype S.mwRep).ρ)) := by
  have hsig : ∀ (τ' : FDRep ℂ Y.fixingSubgroup) (σ : E →+* ℝ),
      AnalyticVanishingOrder (S.lFunSigmaY Y σ τ')
        (homMultiplicity τ' (resFDRep Y.fixingSubgroup.subtype (S.mwRepSigma σ))) := by
    intro τ' σ
    have h1 := main_rm_embedding_equivariant_rank_proof S σ (indSubgroupFDRep Y.fixingSubgroup τ')
    have hsh := (cm_step1_isotypic_shapiro_proof Y.fixingSubgroup (S.mwRepSigma σ) τ').2
    rw [hsh] at h1
    exact h1
  have htot : ∀ τ' : FDRep ℂ Y.fixingSubgroup,
      AnalyticVanishingOrder (S.lFunY Y τ')
        (homMultiplicity τ' (resFDRep Y.fixingSubgroup.subtype S.mwRep)) := by
    intro τ'
    have h1 := main_rm_total_equivariant_rank_proof S (indSubgroupFDRep Y.fixingSubgroup τ')
    have hsh := (cm_step1_isotypic_shapiro_proof Y.fixingSubgroup S.mwRep τ').2
    rw [hsh] at h1
    exact h1
  refine ⟨hsig τ, htot τ, ?_, ?_⟩
  · intro σ
    have hdim : Module.finrank ℂ
        (Representation.invariants (resFDRep Y.fixingSubgroup.subtype (S.mwRepSigma σ)).ρ) =
        S.interEDim Y := by
      unfold SelfAdjointRMSystem.mwRepSigma
      rw [finrank_invariants_res_invariantsFDRep (AlgEquiv.restrictNormalHom P)
        (AlgEquiv.restrictNormalHom_surjective S.K) (S.mwRepSigmaK σ) Y.fixingSubgroup]
      exact finrank_invariants_baseChange (Complex.ofRealHom.comp σ)
        (S.mwRepE.comp (Y.fixingSubgroup.comap (AlgEquiv.restrictNormalHom P)).subtype)
    rw [← hdim, ← homMultiplicity_trivial Y.fixingSubgroup _]
    exact hsig (trivialFDRep Y.fixingSubgroup) σ
  · rw [← homMultiplicity_trivial Y.fixingSubgroup _]
    exact htot (trivialFDRep Y.fixingSubgroup)

/-- **Theorem 1.2(e)** (`thm:main-rm`, `F`-isogenous finite products). -/
theorem main_isogenous_product_equivariant_rank_proof
    {F R P : Type} [Field F] [NumberField F] [Field R] [NumberField R] [Field P] [NumberField P]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P]
    (Q : IsogenousProductSystem F R P) (ρ : FDRep ℂ (P ≃ₐ[F] P)) :
    AnalyticVanishingOrder (Q.lFun ρ) (homMultiplicity ρ Q.mwRep) ∧
    AnalyticVanishingOrder (Q.lFun (trivialFDRep (P ≃ₐ[F] P)))
      (Module.finrank ℂ (Representation.invariants Q.mwRep.ρ)) ∧
    (∀ (j : Fin Q.numRM) (σ : Q.rmField j →+* ℝ),
      AnalyticVanishingOrder ((Q.rmFactors j).lFunSigma σ ρ)
        (homMultiplicity ρ ((Q.rmFactors j).mwRepSigma σ))) := by
  have htotal : ∀ ρ' : FDRep ℂ (P ≃ₐ[F] P),
      AnalyticVanishingOrder (Q.lFun ρ') (homMultiplicity ρ' Q.mwRep) := by
    intro ρ'
    have hcm : ∀ i : Fin Q.numCM,
        AnalyticVanishingOrder ((Q.cmFactors i).lFun ρ')
          (homMultiplicity ρ' (Q.cmFactors i).mwRep) :=
      fun i => main_cm_equivariant_artin_rank_proof (Q.cmFactors i) ρ'
    have hrm : ∀ j : Fin Q.numRM,
        AnalyticVanishingOrder ((Q.rmFactors j).lFun ρ')
          (homMultiplicity ρ' (Q.rmFactors j).mwRep) :=
      fun j => main_rm_total_equivariant_rank_proof (Q.rmFactors j) ρ'
    have hPcm := analyticOrderNatAt_finset_prod Finset.univ
      (fun i : Fin Q.numCM => (Q.cmFactors i).lFun ρ')
      (fun i _ => ⟨(hcm i).1, by rw [(hcm i).2]; exact WithTop.coe_ne_top⟩)
    have hPrm := analyticOrderNatAt_finset_prod Finset.univ
      (fun j : Fin Q.numRM => (Q.rmFactors j).lFun ρ')
      (fun j _ => ⟨(hrm j).1, by rw [(hrm j).2]; exact WithTop.coe_ne_top⟩)
    have hfun : Q.lFun ρ' =
        (fun s => ∏ i : Fin Q.numCM, (Q.cmFactors i).lFun ρ' s) *
        (fun s => ∏ j : Fin Q.numRM, (Q.rmFactors j).lFun ρ' s) := rfl
    have _heuler : HasEulerProduct Q.eulerProd Q.lFun :=
      Proofs.isogenousProduct_hasEulerProduct_proved Q
    rw [hfun]
    have hana : AnalyticOnNhd ℂ
        ((fun s => ∏ i : Fin Q.numCM, (Q.cmFactors i).lFun ρ' s) *
         (fun s => ∏ j : Fin Q.numRM, (Q.rmFactors j).lFun ρ' s)) Set.univ :=
      hPcm.1.mul hPrm.1
    have hord_mul := analyticOrderAt_mul (hPcm.1 1 (Set.mem_univ 1)) (hPrm.1 1 (Set.mem_univ 1))
    have hne : analyticOrderAt
        ((fun s => ∏ i : Fin Q.numCM, (Q.cmFactors i).lFun ρ' s) *
         (fun s => ∏ j : Fin Q.numRM, (Q.rmFactors j).lFun ρ' s)) 1 ≠ ⊤ := by
      rw [hord_mul]
      exact WithTop.add_ne_top.mpr ⟨hPcm.2.1, hPrm.2.1⟩
    refine ⟨hana, ?_⟩
    have hnat : analyticOrderNatAt
        ((fun s => ∏ i : Fin Q.numCM, (Q.cmFactors i).lFun ρ' s) *
         (fun s => ∏ j : Fin Q.numRM, (Q.rmFactors j).lFun ρ' s)) 1 =
        homMultiplicity ρ' Q.mwRep := by
      rw [analyticOrderNatAt_mul (hPcm.1 1 (Set.mem_univ 1)) (hPrm.1 1 (Set.mem_univ 1))
        hPcm.2.1 hPrm.2.1, hPcm.2.2, hPrm.2.2]
      have h1 : ∑ i : Fin Q.numCM, analyticOrderNatAt ((Q.cmFactors i).lFun ρ') 1 =
          ∑ i : Fin Q.numCM, homMultiplicity ρ' (Q.cmFactors i).mwRep :=
        Finset.sum_congr rfl fun i _ => by simp [analyticOrderNatAt, (hcm i).2]
      have h2 : ∑ j : Fin Q.numRM, analyticOrderNatAt ((Q.rmFactors j).lFun ρ') 1 =
          ∑ j : Fin Q.numRM, homMultiplicity ρ' (Q.rmFactors j).mwRep :=
        Finset.sum_congr rfl fun j _ => by simp [analyticOrderNatAt, (hrm j).2]
      rw [h1, h2, homMultiplicity_congr ⟨Iso.refl ρ'⟩ ⟨Proofs.isogenousProduct_mwRep_iso_proved Q⟩,
        homMultiplicity_prod_right, homMultiplicity_pi_right, homMultiplicity_pi_right]
    rw [← hnat, Nat.cast_analyticOrderNatAt hne]
  refine ⟨htotal ρ, ?_, fun j σ => main_rm_embedding_equivariant_rank_proof (Q.rmFactors j) σ ρ⟩
  rw [← homMultiplicity_trivial (P ≃ₐ[F] P) Q.mwRep]
  exact htotal (trivialFDRep (P ≃ₐ[F] P))

end BSDArtinCMRM
