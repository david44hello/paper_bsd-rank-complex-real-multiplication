-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.SubgroupEulerDefs
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Proofs.BaseChangeInvariants
public import BSDArtinCMRM.Proofs.BaseChangeSplitting
public import BSDArtinCMRM.Proofs.SubgroupEulerDescent
public import BSDArtinCMRM.Proofs.LocalDirectSumEuler
public import BSDArtinCMRM.Proofs.LocalOrbitEuler
public import BSDArtinCMRM.Proofs.EndomorphismsAndSplitting
public import BSDArtinCMRM.Proofs.AnalyticContinuationCore
public import BSDArtinCMRM.Proofs.ProductIsogenyAndGlobalEuler
public import BSDArtinCMRM.Proofs.Step3CMField
public import BSDArtinCMRM.Proofs.VirtualQuotientAndStrip

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open CategoryTheory
open scoped BigOperators TensorProduct Classical

/-! ### Blocks 1–3 Interface Wiring (`Block1InterfaceWiring.lean`)

Thin bridge connecting `ProductIsogenyAndGlobalEuler`, `BaseChangeSplitting`,
`SubgroupEulerDescent`, `LocalDirectSumEuler`, `LocalOrbitEuler`, `EndomorphismsAndSplitting`,
and `AnalyticContinuationCore` directly into `CyclicCMReductionData`, `PotentiallyCMSystem`,
`SelfAdjointRMSystem`, and `IsogenousProductSystem`.
-/

/-- Proves `Q.mwRep ≅ prodFDRep (piFDRep cmFactors.mwRep) (piFDRep rmFactors.mwRep)` directly from
the genuine `ℚ`-linear `Gal(P/F)`-equivariant rational isogeny `Q.ratIsogeny`! -/
noncomputable def isogenousProduct_mwRep_iso_proved
    {F R P : Type} [Field F] [NumberField F] [Field R] [NumberField R] [Field P] [NumberField P]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P]
    (Q : IsogenousProductSystem F R P) :
    Q.mwRep ≅
      prodFDRep (piFDRep fun i => (Q.cmFactors i).mwRep) (piFDRep fun j => (Q.rmFactors j).mwRep) :=
  isogenousProduct_mwRep_iso_of_genuine_ratIsogeny Q.cmFactors Q.rmField Q.rmFactors
    (fun j => restrictScalarsRepQ (Q.rmFactors j).mwRepE) (fun _ _ _ => rfl)
    Q.mwRepQ Q.ratIsogeny (fun g w => by
      have h := Q.ratIsogeny_equiv g w
      exact h)

/-- Proves `HasEulerProduct Q.eulerProd Q.lFun` directly from `global_samePlace_inflate_product`! -/
theorem isogenousProduct_hasEulerProduct_proved
    {F R P : Type} [Field F] [NumberField F] [Field R] [NumberField R] [Field P] [NumberField P]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P]
    (Q : IsogenousProductSystem F R P) :
    HasEulerProduct Q.eulerProd Q.lFun := by
  intro ρ s hs
  let ιP : Type := Fin Q.numCM ⊕ (Σ j : Fin Q.numRM, Q.rmField j →+* ℝ)
  let G_i : ιP → Type := fun x => match x with
    | Sum.inl i => (Q.cmFactors i).K ≃ₐ[F] (Q.cmFactors i).K
    | Sum.inr p => (Q.rmFactors p.1).K ≃ₐ[F] (Q.rmFactors p.1).K
  let instG : ∀ x : ιP, Group (G_i x) := fun x => match x with
    | Sum.inl _ => AlgEquiv.aut
    | Sum.inr _ => AlgEquiv.aut
  let πG : ∀ x : ιP, @MonoidHom (G_i x) (P ≃ₐ[F] P) (instG x).toMulOneClass.toMulOne
      AlgEquiv.aut.toMulOneClass.toMulOne := fun x => match x with
    | Sum.inl i => AlgEquiv.restrictNormalHom (F := F) (K₁ := (Q.cmFactors i).K) P
    | Sum.inr p => AlgEquiv.restrictNormalHom (F := F) (K₁ := (Q.rmFactors p.1).K) P
  let D_i : ∀ x : ιP, @LocalEulerData (G_i x) (instG x) := fun x => match x with
    | Sum.inl i => (Q.cmFactors i).eulerK
    | Sum.inr p => (Q.rmFactors p.1).eulerSigmaK p.2
  let ePlace : ∀ x : ιP, @LocalEulerData.Place (G_i x) (instG x) (D_i x) ≃ Q.eulerProd.Place :=
    fun x => match x with
    | Sum.inl i => (Q.placeEquivCM i).symm
    | Sum.inr p => (Q.placeEquivRM p.1 p.2).symm
  let L_i : ιP → ℂ → ℂ := fun x => match x with
    | Sum.inl i => (Q.cmFactors i).lFun ρ
    | Sum.inr p => (Q.rmFactors p.1).lFunSigma p.2 ρ
  have hana_i : ∀ x : ιP, AnalyticOnNhd ℂ (L_i x) Set.univ := by
    rintro (i | ⟨j, σ⟩)
    · exact (completed_lFun_entire_and_nonzero_germ _ ((Q.cmFactors i).lFunK_completed _)).1
    · exact (prop31_completed_lFun_entire_and_nonzero_germ _
        ((Q.rmFactors j).lFunSigmaK_prop31 σ _)).1
  have hord_i : ∀ x : ιP, analyticOrderAt (L_i x) 1 ≠ ⊤ := by
    rintro (i | ⟨j, σ⟩)
    · exact (completed_lFun_entire_and_nonzero_germ _ ((Q.cmFactors i).lFunK_completed _)).2
    · exact (prop31_completed_lFun_entire_and_nonzero_germ _
        ((Q.rmFactors j).lFunSigmaK_prop31 σ _)).2.1
  have heu_i : ∀ (x : ιP) (t : ℂ), (3 / 2 : ℝ) < t.re →
      HasProd
        (fun w : @LocalEulerData.Place (G_i x) (instG x) (D_i x) =>
          @localEulerFactor (G_i x) (instG x) (D_i x) w
            (@resFDRep (G_i x) (P ≃ₐ[F] P) (instG x) _ (πG x) ρ) t) (L_i x t) := by
    rintro (i | ⟨j, σ⟩) t ht
    · exact (Q.cmFactors i).lFunK_euler _ t ht
    · exact (Q.rmFactors j).lFunSigmaK_euler σ _ t ht
  have hres := @global_samePlace_inflate_product ιP (P ≃ₐ[F] P) inferInstance inferInstance
    Q.eulerProd G_i instG πG D_i ePlace
    (by rintro (i | ⟨j, σ⟩) w
        · simpa [ePlace] using Q.localQ_cm i ((Q.placeEquivCM i).symm w)
        · simpa [ePlace] using Q.localQ_rm j σ ((Q.placeEquivRM j σ).symm w))
    (fun x => match x with
      | Sum.inl i => fun v => Q.localDecomp_cm i v
      | Sum.inr p => fun v => Q.localDecomp_rm p.1 p.2 v)
    (by rintro (i | ⟨j, σ⟩) v d; exact Q.localInertia_cm i v d; exact Q.localInertia_rm j σ v d)
    (by rintro (i | ⟨j, σ⟩) v; exact Q.localFrob_cm i v; exact Q.localFrob_rm j σ v)
    (by rintro (i | ⟨j, σ⟩) v d; exact Q.localToG_cm i v d; exact Q.localToG_rm j σ v d)
    (fun v => (Q.localSamePlaceIso v).some ≪≫
      piFDRep_iso_of_iso fun x => match x with
        | Sum.inl _ => Iso.refl _
        | Sum.inr _ => Iso.refl _)
    ρ L_i hana_i hord_i heu_i
  have hrhs : (∏ x : ιP, L_i x s) = Q.lFun ρ s := by
    rw [Fintype.prod_sum_type, Fintype.prod_sigma]; rfl
  rw [← hrhs]
  exact hres.2.2.2 s hs

/-- Proves `AnalyticOnNhd ℂ (D.lFun χ) Set.univ`, `analyticOrderAt (D.lFun χ) 1 ≠ ⊤`, AND
`HasProd (localEulerFactor eulerH v (oneDimFDRep χ) s) (D.lFun χ s)` on `Re s > 3/2` from
`global_idempotent_orbit_product`! -/
theorem cyclicCMReductionData_lFun_analytic_and_euler
    {H mwSpaceQ : Type} [Group H] [Fintype H] [IsCyclic H]
    [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH) (χ : H →* ℂˣ) :
    AnalyticOnNhd ℂ (D.lFun χ) Set.univ ∧
    analyticOrderAt (D.lFun χ) 1 ≠ ⊤ ∧
    (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      HasProd (fun v : eulerH.Place => localEulerFactor eulerH v (oneDimFDRep χ) s) (D.lFun χ s)) := by
  have : ∀ k, (D.stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (D.stabSub k)
  have hord : ∀ i : Fin D.numFactors,
      analyticOrderAt (D.factorLFun i (oneDimFDRep (χ.comp (D.stabSub i).subtype))) 1 ≠ ⊤ :=
    fun i => (completed_lFun_entire_and_nonzero_germ _ (D.factorLFun_completed i _)).2
  have hres := global_idempotent_orbit_product eulerH D.stabSub D.projLocal
    D.projLocal_idem D.projLocal_orth D.projLocal_sum D.projLocal_equiv χ
    (fun i => D.factorLFun i (oneDimFDRep (χ.comp (D.stabSub i).subtype)))
    (fun i => (completed_lFun_entire_and_nonzero_germ _ (D.factorLFun_completed i _)).1) hord
    (fun i s hs => D.factorLFun_euler i _ s hs)
  exact ⟨hres.1, hres.2.1, hres.2.2.2⟩

/-- Proves Step 3 `D.factorLFun i (indSubgroupFDRep H₀ (oneDimFDRep ψ₀)) = ∏_{j, σ} D.splitLFun i j σ ψ₀`
via two-step subgroup restriction (`localEulerFactor_indSubgroup_eq_prod`) + untwisted local
`(j, σ)` direct-sum splitting (`localEulerFactor_piLocalV_eq_prod`) + `global_lFun_product_of_local_factor_eq`! -/
theorem cyclicCMReductionData_step3_lFun_eq
    {H mwSpaceQ : Type} [Group H] [Fintype H] [IsCyclic H]
    [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH)
    (i : Fin D.numFactors) (ψ₀ : (D.centerFixInStab i) →* ℂˣ) :
    D.factorLFun i (indSubgroupFDRep (D.centerFixInStab i) (oneDimFDRep ψ₀)) =
      fun s => ∏ j : Fin (D.numSplit i), ∏ σ : D.splitField i j →+* ℝ, D.splitLFun i j σ ψ₀ s := by
  let H₀ := D.centerFixInStab i
  let D_H0 := restrictEulerData (D.factorEuler i) H₀
  let ιS := Σ j : Fin (D.numSplit i), D.splitField i j →+* ℝ
  have hord : ∀ p : ιS, analyticOrderAt (D.splitLFun i p.1 p.2 ψ₀) 1 ≠ ⊤ :=
    fun p => (completed_lFun_entire_and_nonzero_germ _ (D.splitLFun_completed i p.1 p.2 ψ₀)).2
  let hfib : ∀ (p : ιS) (v : (D.factorEuler i).Place),
      {w : (D.splitEuler i p.1 p.2).Place // w.1 = v} ≃ PlaceFiber (D.factorEuler i) H₀ v :=
    fun _ v =>
      { toFun := fun w => w.2 ▸ w.1.2
        invFun := fun f => ⟨⟨v, f⟩, rfl⟩
        left_inv := fun ⟨⟨v', f'⟩, hv⟩ => by subst hv; rfl
        right_inv := fun _ => rfl }
  let _ : ∀ (p : ιS) (v : (D.factorEuler i).Place),
      Fintype {w : (D.splitEuler i p.1 p.2).Place // w.1 = v} :=
    fun p v => Fintype.ofEquiv _ (hfib p v).symm
  have hres := global_lFun_product_of_local_factor_eq (D.factorEuler i)
    (indSubgroupFDRep H₀ (oneDimFDRep ψ₀))
    (fun _ : ιS => H₀) (fun p : ιS => D.splitEuler i p.1 p.2) (fun _ : ιS => oneDimFDRep ψ₀)
    (fun p : ιS => D.splitLFun i p.1 p.2 ψ₀)
    (fun p => (completed_lFun_entire_and_nonzero_germ _ (D.splitLFun_completed i p.1 p.2 ψ₀)).1) hord
    (fun p s hs => D.splitLFun_euler i p.1 p.2 ψ₀ s hs)
    (fun _ w => w.1)
    (fun v s _ => by
      have h1 := localEulerFactor_indSubgroup_eq_prod (D.factorEuler i) H₀ v (oneDimFDRep ψ₀) s
      have h2 : ∀ f : PlaceFiber (D.factorEuler i) H₀ v,
          localEulerFactor D_H0 ⟨v, f⟩ (oneDimFDRep ψ₀) s =
            ∏ p : ιS, localEulerFactor (D.splitEuler i p.1 p.2) ⟨v, f⟩ (oneDimFDRep ψ₀) s := by
        intro f
        obtain ⟨eW⟩ := D.splitLocalIso i ⟨v, f⟩
        exact localEulerFactor_piLocalV_eq_prod D_H0 ⟨v, f⟩
          (fun p : ιS => D.splitLocalV i p.1 p.2 ⟨v, f⟩) eW (oneDimFDRep ψ₀) s
      calc localEulerFactor (D.factorEuler i) v (indSubgroupFDRep H₀ (oneDimFDRep ψ₀)) s
          = ∏ f : PlaceFiber (D.factorEuler i) H₀ v,
              ∏ p : ιS, localEulerFactor (D.splitEuler i p.1 p.2) ⟨v, f⟩ (oneDimFDRep ψ₀) s := by
            rw [h1]; exact Finset.prod_congr rfl fun f _ => h2 f
        _ = ∏ p : ιS, ∏ f : PlaceFiber (D.factorEuler i) H₀ v,
              localEulerFactor (D.splitEuler i p.1 p.2) ⟨v, f⟩ (oneDimFDRep ψ₀) s :=
            Finset.prod_comm
        _ = ∏ p : ιS, ∏ w : {w : (D.splitEuler i p.1 p.2).Place // w.1 = v},
              localEulerFactor (D.splitEuler i p.1 p.2) w.1 (oneDimFDRep ψ₀) s :=
            Finset.prod_congr rfl fun p _ =>
              Fintype.prod_equiv (hfib p v).symm _ _ fun _ => rfl)
  have hfun : D.factorLFun i (indSubgroupFDRep H₀ (oneDimFDRep ψ₀)) =
      fun s => ∏ p : ιS, D.splitLFun i p.1 p.2 ψ₀ s :=
    (completed_lFun_entire_and_nonzero_germ _ (D.factorLFun_completed i _)).1.eq_of_eventuallyEq hres.1 <|
      Filter.eventually_of_mem
        (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re))
        (fun s hs => (D.factorLFun_euler i _ s hs).unique (hres.2.2.2 s hs))
  funext s
  exact (congrFun hfun s).trans (Fintype.prod_sigma (fun p : ιS => D.splitLFun i p.1 p.2 ψ₀ s))

/-- Proves Step 3 `step3_mw_iso` directly from `D.splitProjQ` via `step3_mw_iso_of_orth_idempotents`! -/
noncomputable def cyclicCMReductionData_step3_mw_iso_proved
    {H mwSpaceQ : Type} [Group H] [Fintype H] [IsCyclic H]
    [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH) (i : Fin D.numFactors) :
    resFDRep (D.centerFixInStab i).subtype (D.factorMW i) ≅
      piFDRep fun j : Fin (D.numSplit i) =>
        piFDRep fun σ : D.splitField i j →+* ℝ => D.splitMW i j σ := by
  letI : ∀ k, (D.stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (D.stabSub k)
  haveI htr : ∀ j : Fin (D.numSplit i), NumberField.IsTotallyReal (D.splitField i j) := fun j =>
    (cm_step3_rosati_forces_cm_field (D.splitRosati i j) (D.splitRosati_inv i j)
      (D.splitRealIso i j) (D.splitRosati_pos i j)).2.1
  exact @step3_mw_iso_of_orth_idempotents
    (D.stabSub i) (LinearMap.range (D.projQ i 1)) _ _ _ _
    (D.factorRepQ i) (D.centerFixInStab i) (D.numSplit i)
    (D.splitProjQ i) (D.splitProjQ_idem i) (D.splitProjQ_orth i) (D.splitProjQ_sum i)
    (fun h j w => Subtype.ext (D.splitProjQ_comm i h j w))
    (fun j => D.splitField i j) _ _ htr
    (fun j => D.instModuleSplit i j) (fun j => D.instTowerSplit i j) (fun j => D.instFinDimSplit i j)
    (D.splitRepE i) (fun j h x => Subtype.ext (D.splitRepE_compat i j h x))

end BSDArtinCMRM.Proofs
