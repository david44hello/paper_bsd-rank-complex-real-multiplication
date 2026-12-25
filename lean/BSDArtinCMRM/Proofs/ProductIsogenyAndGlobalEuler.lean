-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Proofs.BaseChangeInvariants
public import BSDArtinCMRM.Proofs.BaseChangeSplitting
public import BSDArtinCMRM.Proofs.LocalOrbitEuler
public import BSDArtinCMRM.Proofs.AnalyticContinuationCore

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open CategoryTheory
open scoped BigOperators TensorProduct Classical

/-! ### Block 1 & Block 3 Closing Bridge (`ProductIsogenyAndGlobalEuler.lean`)

Provides three core rational-isogeny and direct local-to-global Euler-product reductions:
1. **Genuine Rational-Isogeny Descent (`invariantsRepQ`, `ratBaseChange_invariants_iso`,
   `ratBaseChange_prod_iso`, `ratBaseChange_pi_iso`, `isogenousProduct_mwRep_iso_of_genuine_ratIsogeny`):**
   takes an actual `Gal(P/F)`-equivariant **`ℚ`-linear equivalence** from `W_prod` to the product
   of the rational `Gal(K/P)`-fixed spaces of all CM and RM factors (NOT a pre-complexified `FDRep`
   isomorphism!), proves `ℂ ⊗_ℚ W^{ker π} ≅ (ℂ ⊗_ℚ W)^{ker π}` as `FDRep ℂ G_P` via
   `finrank_invariants_baseChange`, commutes complexification with finite products, applies
   `rm_ratMW_iso_mwRep` on every RM factor, and deduces `IsogenousProductSystem.mwRep_iso` (`611`).
2. **Direct Local-Determinant-to-Global Euler Products (`global_lFun_product_of_local_factor_eq`,
   `global_idempotent_orbit_product`, `global_samePlace_inflate_product`):**
   consumes pointwise local Euler-factor identities directly via `hasProd_fiberwise` and
   `hasProd_finset_prod` (without requiring full twisted block conjugacy), with global place
   equivalences `ePlace : ∀ i, (D_i i).Place ≃ D_tot.Place` for `IsogenousProductSystem`.
-/

/-! ### Part 1: Rational Invariants, Finite Products, & Genuine Rational Isogeny (`611`) -/

/-- Canonical `G_P`-representation over `ℚ` on the `ker π`-fixed space `W^{ker π}` for a
surjective homomorphism `π : G_K →* G_P` and `ρQ : Representation ℚ G_K W`. -/
noncomputable def invariantsRepQ {G_K G_P W : Type} [Group G_K] [Group G_P]
    [AddCommGroup W] [Module ℚ W]
    (π : G_K →* G_P) (hsurj : Function.Surjective π) (ρQ : Representation ℚ G_K W) :
    Representation ℚ G_P (Representation.invariants (ρQ.comp π.ker.subtype)) :=
  have hact_eq : ∀ {x₁ x₂ : G_K}, π x₁ = π x₂ →
      ∀ v : Representation.invariants (ρQ.comp π.ker.subtype), ρQ x₁ v.1 = ρQ x₂ v.1 := by
    intro x₁ x₂ h v
    have hker : x₂⁻¹ * x₁ ∈ π.ker := by simp [MonoidHom.mem_ker, h]
    have hv : ρQ (x₂⁻¹ * x₁) v.1 = v.1 := v.2 ⟨x₂⁻¹ * x₁, hker⟩
    calc ρQ x₁ v.1 = ρQ (x₂ * (x₂⁻¹ * x₁)) v.1 := by simp
      _ = ρQ x₂ (ρQ (x₂⁻¹ * x₁) v.1) := by rw [map_mul]; rfl
      _ = ρQ x₂ v.1 := by rw [hv]
  { toFun := fun g =>
      { toFun := fun v =>
          let x := Classical.choose (hsurj g)
          ⟨ρQ x v.1, fun k => by
            have hk : π (k : G_K) = 1 := k.2
            have hconj : x⁻¹ * (k : G_K) * x ∈ π.ker := by simp [MonoidHom.mem_ker, hk]
            have hv : ρQ (x⁻¹ * (k : G_K) * x) v.1 = v.1 := v.2 ⟨x⁻¹ * (k : G_K) * x, hconj⟩
            change ρQ (k : G_K) (ρQ x v.1) = ρQ x v.1
            calc ρQ (k : G_K) (ρQ x v.1) = ρQ ((k : G_K) * x) v.1 := by rw [map_mul]; rfl
              _ = ρQ (x * (x⁻¹ * (k : G_K) * x)) v.1 := by simp [mul_assoc]
              _ = ρQ x (ρQ (x⁻¹ * (k : G_K) * x) v.1) := by rw [map_mul]; rfl
              _ = ρQ x v.1 := by rw [hv]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    map_one' := by
      ext v
      have h := hact_eq ((Classical.choose_spec (hsurj 1)).trans (map_one π).symm) v
      simpa using h
    map_mul' := fun g₁ g₂ => by
      ext v
      have hmap : π (Classical.choose (hsurj (g₁ * g₂))) =
          π (Classical.choose (hsurj g₁) * Classical.choose (hsurj g₂)) := by
        rw [Classical.choose_spec (hsurj (g₁ * g₂)), map_mul,
          Classical.choose_spec (hsurj g₁), Classical.choose_spec (hsurj g₂)]
      simpa [map_mul] using hact_eq hmap v }

/-- Binary direct-sum `ℚ`-representation `ρ₁ × ρ₂`. -/
noncomputable def prodRepQ {G W₁ W₂ : Type} [Group G]
    [AddCommGroup W₁] [Module ℚ W₁] [AddCommGroup W₂] [Module ℚ W₂]
    (ρ₁ : Representation ℚ G W₁) (ρ₂ : Representation ℚ G W₂) :
    Representation ℚ G (W₁ × W₂) where
  toFun g := (ρ₁ g).prodMap (ρ₂ g)
  map_one' := by ext p <;> simp
  map_mul' g₁ g₂ := by ext p <;> simp

/-- Finite product `ℚ`-representation `∀ i : ι, ρ i`. -/
noncomputable def piRepQ {G ι : Type} [Group G] [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)]
    (ρ : ∀ i, Representation ℚ G (W i)) : Representation ℚ G (∀ i : ι, W i) where
  toFun g :=
    { toFun := fun v i => ρ i g (v i)
      map_add' := fun _ _ => funext fun i => map_add _ _ _
      map_smul' := fun c f => funext fun i => by
        simp only [Pi.smul_apply, RingHom.id_apply, map_smul] }
  map_one' := by ext v i; simp
  map_mul' g₁ g₂ := by ext v i; simp

/-- **Equivariant Flat Base Change of Invariants (`ratBaseChange_invariants_iso`):**
For any surjective `π : G_K →* G_P` and finite-dimensional `ℚ`-representation `ρQ`,
`ℂ ⊗_ℚ W^{ker π} ≅ (ℂ ⊗_ℚ W)^{ker π}` as `FDRep ℂ G_P`! -/
noncomputable def ratBaseChange_invariants_iso {G_K G_P W : Type} [Group G_K] [Group G_P]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (π : G_K →* G_P) (hsurj : Function.Surjective π) (ρQ : Representation ℚ G_K W) :
    ratBaseChangeFDRep (invariantsRepQ π hsurj ρQ) ≅
      invariantsFDRep π hsurj (ratBaseChangeFDRep ρQ) := by
  let K : Submodule ℚ W := Representation.invariants (ρQ.comp π.ker.subtype)
  let ιK : K →ₗ[ℚ] W := K.subtype
  let Φ0 : TensorProduct ℚ ℂ K →ₗ[ℂ] TensorProduct ℚ ℂ W := LinearMap.baseChange ℂ ιK
  have hΦ0_mem : ∀ t : TensorProduct ℚ ℂ K,
      Φ0 t ∈ Representation.invariants ((ratBaseChangeFDRep ρQ).ρ.comp π.ker.subtype) := by
    intro t k
    have hL : (LinearMap.baseChange ℂ (ρQ (k : G_K))).comp Φ0 = Φ0 :=
      LinearMap.restrictScalars_injective ℚ <| TensorProduct.ext' fun c v => by
        have hv : ρQ (k : G_K) v.1 = v.1 := v.2 k
        change LinearMap.baseChange ℂ (ρQ (k : G_K)) (c ⊗ₜ[ℚ] v.1) = c ⊗ₜ[ℚ] v.1
        rw [LinearMap.baseChange_tmul, hv]
    exact LinearMap.congr_fun hL t
  let Φ : (ratBaseChangeFDRep (invariantsRepQ π hsurj ρQ) : Type) →ₗ[ℂ]
      (invariantsFDRep π hsurj (ratBaseChangeFDRep ρQ) : Type) :=
    { toFun := fun t => ⟨Φ0 t, hΦ0_mem t⟩
      map_add' := fun a b => Subtype.ext (Φ0.map_add a b)
      map_smul' := fun c a => Subtype.ext (Φ0.map_smul c a) }
  have hΦ_inj : Function.Injective Φ := by
    obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
    let ret : W →ₗ[ℚ] K := (LinearMap.fst ℚ K C).comp (Submodule.prodEquivOfIsCompl K C hKC).symm.toLinearMap
    have hret : ∀ v : K, ret v.1 = v := fun v => by
      have h1 : (Submodule.prodEquivOfIsCompl K C hKC) (v, 0) = v.1 := by simp
      have h2 := congrArg (Submodule.prodEquivOfIsCompl K C hKC).symm h1
      rw [(Submodule.prodEquivOfIsCompl K C hKC).symm_apply_apply] at h2
      change ((Submodule.prodEquivOfIsCompl K C hKC).symm v.1).1 = v
      rw [← h2]
    have hbase_left : (LinearMap.baseChange ℂ ret).comp Φ0 = LinearMap.id :=
      LinearMap.restrictScalars_injective ℚ <| TensorProduct.ext' fun c v => by
        change c ⊗ₜ[ℚ] ret v.1 = c ⊗ₜ[ℚ] v
        rw [hret v]
    intro a b hab
    have h1 : LinearMap.baseChange ℂ ret (Φ0 a) = LinearMap.baseChange ℂ ret (Φ0 b) :=
      congrArg (LinearMap.baseChange ℂ ret) (congrArg Subtype.val hab)
    have h2 : (LinearMap.baseChange ℂ ret).comp Φ0 a = (LinearMap.baseChange ℂ ret).comp Φ0 b := h1
    rw [hbase_left] at h2
    exact h2
  have hfin_eq :
      Module.finrank ℂ (ratBaseChangeFDRep (invariantsRepQ π hsurj ρQ)) =
        Module.finrank ℂ (invariantsFDRep π hsurj (ratBaseChangeFDRep ρQ)) := by
    have h1 : Module.finrank ℂ (ratBaseChangeFDRep (invariantsRepQ π hsurj ρQ)) =
        Module.finrank ℚ K := by
      let bK := Module.finBasis ℚ K
      change Module.finrank ℂ (TensorProduct ℚ ℂ K) = Module.finrank ℚ K
      rw [Module.finrank_eq_card_basis (bK.baseChange ℂ), Module.finrank_eq_card_basis bK]
      simp
    have h2 : Module.finrank ℂ (invariantsFDRep π hsurj (ratBaseChangeFDRep ρQ)) =
        Module.finrank ℚ K := by
      have hres := finrank_invariants_baseChange (Rat.castHom ℂ) (ρQ.comp π.ker.subtype)
      have hgen : ∀ (alg₁ alg₂ : Algebra ℚ ℂ), alg₁ = alg₂ →
          (letI := alg₁; Module.finrank ℂ (Representation.invariants (baseChangeRepAlg (ρQ.comp π.ker.subtype)))) =
          (letI := alg₂; Module.finrank ℂ (Representation.invariants (baseChangeRepAlg (ρQ.comp π.ker.subtype)))) := by
        intro alg₁ alg₂ heq; subst heq; rfl
      have heq_fin := hgen (inferInstance : Algebra ℚ ℂ) (Rat.castHom ℂ).toAlgebra (Subsingleton.elim _ _)
      exact heq_fin.trans hres
    exact h1.trans h2.symm
  have hΦ_bij : Function.Bijective Φ :=
    ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΦ_inj⟩
  let eLin : (ratBaseChangeFDRep (invariantsRepQ π hsurj ρQ) : Type) ≃ₗ[ℂ]
      (invariantsFDRep π hsurj (ratBaseChangeFDRep ρQ) : Type) :=
    LinearEquiv.ofBijective Φ hΦ_bij
  refine mkFDRepIso eLin fun g t => Subtype.ext <| by
    have hL : (Φ0.comp (LinearMap.baseChange ℂ (invariantsRepQ π hsurj ρQ g))) =
        (LinearMap.baseChange ℂ (ρQ (Classical.choose (hsurj g)))).comp Φ0 :=
      LinearMap.restrictScalars_injective ℚ <| TensorProduct.ext' fun c v => rfl
    exact LinearMap.congr_fun hL t

/-- Equivariant `ℚ`-linear equivalence complexifies to an `FDRep ℂ G` isomorphism. -/
noncomputable def ratBaseChange_iso_of_equivQ {G W₁ W₂ : Type} [Group G]
    [AddCommGroup W₁] [Module ℚ W₁] [FiniteDimensional ℚ W₁]
    [AddCommGroup W₂] [Module ℚ W₂] [FiniteDimensional ℚ W₂]
    (ρ₁ : Representation ℚ G W₁) (ρ₂ : Representation ℚ G W₂)
    (eQ : W₁ ≃ₗ[ℚ] W₂) (heQ : ∀ g w, eQ (ρ₁ g w) = ρ₂ g (eQ w)) :
    ratBaseChangeFDRep ρ₁ ≅ ratBaseChangeFDRep ρ₂ := by
  let eC : TensorProduct ℚ ℂ W₁ ≃ₗ[ℂ] TensorProduct ℚ ℂ W₂ :=
    LinearEquiv.baseChange ℚ ℂ W₁ W₂ eQ
  refine mkFDRepIso eC fun g t => ?_
  have hL : eC.toLinearMap.comp (LinearMap.baseChange ℂ (ρ₁ g)) =
      (LinearMap.baseChange ℂ (ρ₂ g)).comp eC.toLinearMap :=
    LinearMap.restrictScalars_injective ℚ <| TensorProduct.ext' fun c w => by
      change c ⊗ₜ[ℚ] (eQ (ρ₁ g w)) = c ⊗ₜ[ℚ] (ρ₂ g (eQ w))
      rw [heQ g w]
  exact LinearMap.congr_fun hL t

/-- Complexification commutes with binary direct sums of `ℚ`-representations. -/
noncomputable def ratBaseChange_prod_iso {G W₁ W₂ : Type} [Group G]
    [AddCommGroup W₁] [Module ℚ W₁] [FiniteDimensional ℚ W₁]
    [AddCommGroup W₂] [Module ℚ W₂] [FiniteDimensional ℚ W₂]
    (ρ₁ : Representation ℚ G W₁) (ρ₂ : Representation ℚ G W₂) :
    ratBaseChangeFDRep (prodRepQ ρ₁ ρ₂) ≅
      prodFDRep (ratBaseChangeFDRep ρ₁) (ratBaseChangeFDRep ρ₂) := by
  let eLin : TensorProduct ℚ ℂ (W₁ × W₂) ≃ₗ[ℂ] (TensorProduct ℚ ℂ W₁ × TensorProduct ℚ ℂ W₂) :=
    TensorProduct.prodRight ℚ ℂ ℂ W₁ W₂
  refine mkFDRepIso eLin fun g t => ?_
  have hL : eLin.toLinearMap.comp (LinearMap.baseChange ℂ (prodRepQ ρ₁ ρ₂ g)) =
      ((LinearMap.baseChange ℂ (ρ₁ g)).prodMap (LinearMap.baseChange ℂ (ρ₂ g))).comp eLin.toLinearMap :=
    LinearMap.restrictScalars_injective ℚ <| TensorProduct.ext' fun c p => rfl
  exact LinearMap.congr_fun hL t

/-- Complexification commutes with finite products of `ℚ`-representations. -/
noncomputable def ratBaseChange_pi_iso {G ι : Type} [Group G] [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)] [∀ i, FiniteDimensional ℚ (W i)]
    (ρ : ∀ i, Representation ℚ G (W i)) :
    ratBaseChangeFDRep (piRepQ ρ) ≅ piFDRep (fun i => ratBaseChangeFDRep (ρ i)) := by
  let Φ : TensorProduct ℚ ℂ (∀ i : ι, W i) →ₗ[ℂ] (∀ i : ι, TensorProduct ℚ ℂ (W i)) :=
    LinearMap.pi fun i => LinearMap.baseChange ℂ (LinearMap.proj (R := ℚ) i)
  let Ψ : (∀ i : ι, TensorProduct ℚ ℂ (W i)) →ₗ[ℂ] TensorProduct ℚ ℂ (∀ i : ι, W i) :=
    ∑ i : ι, (LinearMap.baseChange ℂ (LinearMap.single ℚ W i)).comp (LinearMap.proj i)
  have hΦΨ : Φ.comp Ψ = LinearMap.id := LinearMap.ext fun f => by
    change Φ (Ψ f) = f
    have hf : f = ∑ k : ι, Pi.single k (f k) := by ext j; simp [Finset.sum_apply]
    rw [hf, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    induction f k using TensorProduct.inductionOn with
    | add a b ha hb => rw [Pi.single_add, map_add, map_add, ha, hb]
    | tmul c w =>
      have hΨs : Ψ (Pi.single (M := fun j => TensorProduct ℚ ℂ (W j)) k (c ⊗ₜ[ℚ] w)) =
          c ⊗ₜ[ℚ] Pi.single k w := by
        simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hΨs]; ext j
      change (c ⊗ₜ[ℚ] (Pi.single (M := W) k w j)) = Pi.single (M := fun l => TensorProduct ℚ ℂ (W l)) k (c ⊗ₜ[ℚ] w) j
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
  have hΨΦ : Ψ.comp Φ = LinearMap.id :=
    LinearMap.restrictScalars_injective ℚ <| TensorProduct.ext' fun c v => by
      simp only [LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearMap.id_apply,
        Ψ, Φ, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.baseChange_tmul,
        LinearMap.proj_apply, LinearMap.single_apply]
      rw [← TensorProduct.tmul_sum]
      congr 1; ext j; simp [Finset.sum_apply]
  let eLin : TensorProduct ℚ ℂ (∀ i : ι, W i) ≃ₗ[ℂ] (∀ i : ι, TensorProduct ℚ ℂ (W i)) :=
    LinearEquiv.ofLinearMap Φ Ψ hΦΨ hΨΦ
  refine mkFDRepIso eLin fun g t => ?_
  let actPi : Module.End ℂ (∀ i : ι, TensorProduct ℚ ℂ (W i)) :=
    { toFun := fun f i => LinearMap.baseChange ℂ (ρ i g) (f i)
      map_add' := fun _ _ => funext fun i => map_add _ _ _
      map_smul' := fun c f => funext fun i => by
        simp only [Pi.smul_apply, RingHom.id_apply, map_smul] }
  have hL : eLin.toLinearMap.comp (LinearMap.baseChange ℂ (piRepQ ρ g)) =
      actPi.comp eLin.toLinearMap :=
    LinearMap.restrictScalars_injective ℚ <| TensorProduct.ext' fun c v => rfl
  exact LinearMap.congr_fun hL t

/-- **Block 1 (`PaperInterfaces 611`, TeX 374–383) — Genuine Rational Isogeny → `mwRep_iso`:**
Takes an actual `Gal(P/F)`-equivariant **`ℚ`-linear equivalence** `eQ` from `W_prod` to the product
of the rational `Gal(K/P)`-fixed Mordell–Weil spaces of every CM and RM factor, extends scalars to
`ℂ`, commutes complexification with finite products and invariants (`ratBaseChange_invariants_iso`),
splits every RM factor via `rm_ratMW_iso_mwRep`, and proves `IsogenousProductSystem.mwRep_iso`! -/
noncomputable def isogenousProduct_mwRep_iso_of_genuine_ratIsogeny
    {F R P : Type} [Field F] [NumberField F] [Field R] [NumberField R] [Field P] [NumberField P]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P]
    {numCM numRM : ℕ}
    (cmFactors : Fin numCM → PotentiallyCMSystem F P)
    (rmField : Fin numRM → Type)
    [∀ j, Field (rmField j)] [∀ j, NumberField (rmField j)] [∀ j, NumberField.IsTotallyReal (rmField j)]
    (rmFactors : ∀ j : Fin numRM, SelfAdjointRMSystem F R P (rmField j))
    [∀ j, Module ℚ (rmFactors j).mwSpaceK] [∀ j, IsScalarTower ℚ (rmField j) (rmFactors j).mwSpaceK]
    (rmRepQ : ∀ j : Fin numRM, Representation ℚ ((rmFactors j).K ≃ₐ[F] (rmFactors j).K) (rmFactors j).mwSpaceK)
    (hrm_compat : ∀ j g w, rmRepQ j g w = (rmFactors j).mwRepE g w)
    {W_prod : Type} [AddCommGroup W_prod] [Module ℚ W_prod] [FiniteDimensional ℚ W_prod]
    (ρProdQ : Representation ℚ (P ≃ₐ[F] P) W_prod)
    (eQ : W_prod ≃ₗ[ℚ]
      ((∀ i : Fin numCM, Representation.invariants
          ((cmFactors i).mwRepKQ.comp (AlgEquiv.restrictNormalHom (K₁ := (cmFactors i).K) P).ker.subtype)) ×
       (∀ j : Fin numRM, Representation.invariants
          ((rmRepQ j).comp (AlgEquiv.restrictNormalHom (K₁ := (rmFactors j).K) P).ker.subtype))))
    (heQ_equiv : ∀ (g : P ≃ₐ[F] P) (w : W_prod),
      eQ (ρProdQ g w) =
        prodRepQ
          (piRepQ fun i => invariantsRepQ (AlgEquiv.restrictNormalHom P)
            (AlgEquiv.restrictNormalHom_surjective (cmFactors i).K) (cmFactors i).mwRepKQ)
          (piRepQ fun j => invariantsRepQ (AlgEquiv.restrictNormalHom P)
            (AlgEquiv.restrictNormalHom_surjective (rmFactors j).K) (rmRepQ j))
          g (eQ w)) :
    ratBaseChangeFDRep ρProdQ ≅
      prodFDRep (piFDRep fun i => (cmFactors i).mwRep) (piFDRep fun j => (rmFactors j).mwRep) := by
  haveI : ∀ j : Fin numRM, FiniteDimensional ℚ (rmFactors j).mwSpaceK := fun j =>
    Module.Finite.trans (rmField j) (rmFactors j).mwSpaceK
  let ρCM := piRepQ fun i : Fin numCM => invariantsRepQ (AlgEquiv.restrictNormalHom P)
    (AlgEquiv.restrictNormalHom_surjective (cmFactors i).K) (cmFactors i).mwRepKQ
  let ρRM := piRepQ fun j : Fin numRM => invariantsRepQ (AlgEquiv.restrictNormalHom P)
    (AlgEquiv.restrictNormalHom_surjective (rmFactors j).K) (rmRepQ j)
  -- Step 1: Complexify the rational isogeny `eQ`.
  let iso1 : ratBaseChangeFDRep ρProdQ ≅ ratBaseChangeFDRep (prodRepQ ρCM ρRM) :=
    ratBaseChange_iso_of_equivQ ρProdQ (prodRepQ ρCM ρRM) eQ heQ_equiv
  -- Step 2: Commute complexification with binary and finite products.
  let iso2 : ratBaseChangeFDRep (prodRepQ ρCM ρRM) ≅
      prodFDRep (ratBaseChangeFDRep ρCM) (ratBaseChangeFDRep ρRM) :=
    ratBaseChange_prod_iso ρCM ρRM
  let isoCM : ratBaseChangeFDRep ρCM ≅ piFDRep fun i => (cmFactors i).mwRep :=
    ratBaseChange_pi_iso _ ≪≫
      piFDRep_iso_of_iso fun i => ratBaseChange_invariants_iso (AlgEquiv.restrictNormalHom P)
        (AlgEquiv.restrictNormalHom_surjective (cmFactors i).K) (cmFactors i).mwRepKQ
  let isoRM : ratBaseChangeFDRep ρRM ≅ piFDRep fun j => (rmFactors j).mwRep :=
    ratBaseChange_pi_iso _ ≪≫
      piFDRep_iso_of_iso fun j =>
        ratBaseChange_invariants_iso (AlgEquiv.restrictNormalHom P)
          (AlgEquiv.restrictNormalHom_surjective (rmFactors j).K) (rmRepQ j) ≪≫
        rm_ratMW_iso_mwRep (rmFactors j) (rmRepQ j) (hrm_compat j)
  let iso3 : prodFDRep (ratBaseChangeFDRep ρCM) (ratBaseChangeFDRep ρRM) ≅
      prodFDRep (piFDRep fun i => (cmFactors i).mwRep) (piFDRep fun j => (rmFactors j).mwRep) :=
    mkFDRepIso
      (LinearEquiv.prodCongr
        { toFun := fdrepHomLinear isoCM.hom, invFun := fdrepHomLinear isoCM.inv
          map_add' := map_add _, map_smul' := map_smul _
          left_inv := fun x => congrArg (fun f => fdrepHomLinear f x) isoCM.hom_inv_id
          right_inv := fun y => congrArg (fun f => fdrepHomLinear f y) isoCM.inv_hom_id }
        { toFun := fdrepHomLinear isoRM.hom, invFun := fdrepHomLinear isoRM.inv
          map_add' := map_add _, map_smul' := map_smul _
          left_inv := fun x => congrArg (fun f => fdrepHomLinear f x) isoRM.hom_inv_id
          right_inv := fun y => congrArg (fun f => fdrepHomLinear f y) isoRM.inv_hom_id })
      (fun g p => Prod.ext (fdrep_hom_comm isoCM.hom g p.1) (fdrep_hom_comm isoRM.hom g p.2))
  exact iso1 ≪≫ iso2 ≪≫ iso3

/-! ### Part 2: Global Euler Products Consuming Local Determinant Identities Directly -/

/-- **Block 3 Direct Global Product (`global_lFun_product_of_local_factor_eq`):**
Consumes pointwise local Euler-factor identities directly via `hasProd_fiberwise` and
`hasProd_finset_prod` (ZERO twisted block-conjugacy requirement!), proving entireness, finite
non-zero germ, order additivity, and the global Euler product for `L_prod s := ∏ i, L_i i s`. -/
theorem global_lFun_product_of_local_factor_eq
    {ι G_tot : Type} [Fintype ι] [Group G_tot]
    (D_tot : LocalEulerData G_tot) (ρ_tot : FDRep ℂ G_tot)
    (G_i : ι → Type) [∀ i, Group (G_i i)]
    (D_i : ∀ i, LocalEulerData (G_i i)) (ρ_i : ∀ i, FDRep ℂ (G_i i))
    (L_i : ι → ℂ → ℂ)
    (h_ana_i : ∀ i, AnalyticOnNhd ℂ (L_i i) Set.univ)
    (h_ord_i : ∀ i, analyticOrderAt (L_i i) 1 ≠ ⊤)
    (h_euler_i : ∀ (i : ι) (s : ℂ), (3 / 2 : ℝ) < s.re →
      HasProd (fun w : (D_i i).Place => localEulerFactor (D_i i) w (ρ_i i) s) (L_i i s))
    (π : ∀ i : ι, (D_i i).Place → D_tot.Place)
    [hfin_fib : ∀ i v, Fintype {w : (D_i i).Place // π i w = v}]
    (hlocal_eq : ∀ (v : D_tot.Place) (s : ℂ), (3 / 2 : ℝ) < s.re →
      localEulerFactor D_tot v ρ_tot s =
        ∏ i : ι, ∏ w : {w : (D_i i).Place // π i w = v}, localEulerFactor (D_i i) w.1 (ρ_i i) s) :
    let L_prod : ℂ → ℂ := fun s => ∏ i : ι, L_i i s
    AnalyticOnNhd ℂ L_prod Set.univ ∧
    analyticOrderAt L_prod 1 ≠ ⊤ ∧
    analyticOrderNatAt L_prod 1 = ∑ i : ι, analyticOrderNatAt (L_i i) 1 ∧
    (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      HasProd (fun v : D_tot.Place => localEulerFactor D_tot v ρ_tot s) (L_prod s)) := by
  intro L_prod
  have h_ana_prod : AnalyticOnNhd ℂ L_prod Set.univ := fun s hs =>
    Finset.analyticAt_fun_prod Finset.univ (fun i _ => h_ana_i i s hs)
  have h_ord_finset : ∀ S : Finset ι,
      analyticOrderAt (fun s => ∏ i ∈ S, L_i i s) 1 = ∑ i ∈ S, analyticOrderAt (L_i i) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero
    | @insert a S ha ih =>
      have hfun : (fun s => ∏ i ∈ insert a S, L_i i s) = fun s => L_i a s * ∏ i ∈ S, L_i i s := by
        ext s; exact Finset.prod_insert ha
      rw [hfun, Finset.sum_insert ha, ← ih]
      exact analyticOrderAt_mul (h_ana_i a 1 trivial)
        (Finset.analyticAt_fun_prod S fun i _ => h_ana_i i 1 trivial)
  have h_ord_eq : analyticOrderAt L_prod 1 = ∑ i : ι, analyticOrderAt (L_i i) 1 :=
    h_ord_finset Finset.univ
  have h_ord_ne : analyticOrderAt L_prod 1 ≠ ⊤ := by
    rw [h_ord_eq]
    have hsum_ne : ∀ S : Finset ι, (∀ i ∈ S, analyticOrderAt (L_i i) 1 ≠ ⊤) →
        ∑ i ∈ S, analyticOrderAt (L_i i) 1 ≠ ⊤ := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha]
        exact WithTop.add_ne_top.mpr ⟨hS a (Finset.mem_insert_self a S),
          ih fun i hi => hS i (Finset.mem_insert_of_mem hi)⟩
    exact hsum_ne Finset.univ fun i _ => h_ord_i i
  have h_nat : analyticOrderNatAt L_prod 1 = ∑ i : ι, analyticOrderNatAt (L_i i) 1 := by
    have hcast : ((analyticOrderNatAt L_prod 1 : ℕ) : ENat) =
        ((∑ i : ι, analyticOrderNatAt (L_i i) 1 : ℕ) : ENat) := by
      unfold analyticOrderNatAt
      rw [Nat.cast_sum, ENat.natCast_toNat h_ord_ne, h_ord_eq]
      refine Finset.sum_congr rfl fun i _ => (ENat.natCast_toNat (h_ord_i i)).symm
    exact Nat.cast_injective hcast
  refine ⟨h_ana_prod, h_ord_ne, h_nat, fun s hs => ?_⟩
  have hfib := fun i : ι =>
    @hasProd_fiberwise (D_i i).Place D_tot.Place (π i) (hfin_fib i)
      (fun w => localEulerFactor (D_i i) w (ρ_i i) s) (L_i i s) (h_euler_i i s hs)
  have h2 := hasProd_finset_prod Finset.univ
    (fun i v => @Finset.prod _ _ _ (@Finset.univ _ (hfin_fib i v))
      (fun w => localEulerFactor (D_i i) w.1 (ρ_i i) s))
    (fun i => L_i i s) (fun i _ => hfib i)
  have hfun : (fun v : D_tot.Place => localEulerFactor D_tot v ρ_tot s) =
      (fun v : D_tot.Place => ∏ i : ι,
        @Finset.prod _ _ _ (@Finset.univ _ (hfin_fib i v))
          (fun w => localEulerFactor (D_i i) w.1 (ρ_i i) s)) :=
    funext fun v => hlocal_eq v s hs
  rwa [hfun]

/-- **Global Same-Place Inflated Euler Product (`global_samePlace_inflate_product`):**
Uses a global place equivalence `ePlace : ∀ i, (D_i i).Place ≃ D_tot.Place` per factor and consumes
`localEulerFactor_samePlace_inflate_eq_prod` directly! -/
theorem global_samePlace_inflate_product
    {ι G_tot : Type} [Fintype ι] [Group G_tot]
    (D_tot : LocalEulerData G_tot)
    (G_i : ι → Type) [∀ i, Group (G_i i)]
    (πG : ∀ i, G_i i →* G_tot)
    (D_i : ∀ i, LocalEulerData (G_i i))
    (ePlace : ∀ i, (D_i i).Place ≃ D_tot.Place)
    (hq : ∀ i w, (D_i i).q w = D_tot.q (ePlace i w))
    (φD : ∀ i v, D_tot.Decomp v ≃* (D_i i).Decomp ((ePlace i).symm v))
    (hI : ∀ i v d, φD i v d ∈ (D_i i).inertia ((ePlace i).symm v) ↔ d ∈ D_tot.inertia v)
    (hF : ∀ i v, φD i v (D_tot.frob v) = (D_i i).frob ((ePlace i).symm v))
    (hG : ∀ i v d, πG i ((D_i i).toG ((ePlace i).symm v) (φD i v d)) = D_tot.toG v d)
    (eV : ∀ v, D_tot.localV v ≅
      piFDRep fun i : ι => resFDRep (φD i v).toMonoidHom ((D_i i).localV ((ePlace i).symm v)))
    (ρ : FDRep ℂ G_tot)
    (L_i : ι → ℂ → ℂ)
    (h_ana_i : ∀ i, AnalyticOnNhd ℂ (L_i i) Set.univ)
    (h_ord_i : ∀ i, analyticOrderAt (L_i i) 1 ≠ ⊤)
    (h_euler_i : ∀ (i : ι) (s : ℂ), (3 / 2 : ℝ) < s.re →
      HasProd (fun w : (D_i i).Place => localEulerFactor (D_i i) w (resFDRep (πG i) ρ) s) (L_i i s)) :
    let L_prod : ℂ → ℂ := fun s => ∏ i : ι, L_i i s
    AnalyticOnNhd ℂ L_prod Set.univ ∧
    analyticOrderAt L_prod 1 ≠ ⊤ ∧
    analyticOrderNatAt L_prod 1 = ∑ i : ι, analyticOrderNatAt (L_i i) 1 ∧
    (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      HasProd (fun v : D_tot.Place => localEulerFactor D_tot v ρ s) (L_prod s)) := by
  have hfib : ∀ i v, {w : (D_i i).Place // ePlace i w = v} ≃ Unit := fun i v =>
    { toFun := fun _ => ()
      invFun := fun _ => ⟨(ePlace i).symm v, (ePlace i).apply_symm_apply v⟩
      left_inv := fun ⟨w, hw⟩ => Subtype.ext ((ePlace i).injective (by simp [hw]))
      right_inv := fun _ => rfl }
  let _ : ∀ i v, Fintype {w : (D_i i).Place // ePlace i w = v} := fun i v =>
    Fintype.ofEquiv Unit (hfib i v).symm
  refine global_lFun_product_of_local_factor_eq D_tot ρ G_i D_i (fun i => resFDRep (πG i) ρ)
    L_i h_ana_i h_ord_i h_euler_i (fun i => ePlace i) fun v s _ => ?_
  have hloc := localEulerFactor_samePlace_inflate_eq_prod D_tot G_i πG D_i v
    (fun i => (ePlace i).symm v) (fun i => by simpa using hq i ((ePlace i).symm v))
    (fun i => φD i v) (fun i => hI i v) (fun i => hF i v) (fun i => hG i v) (eV v) ρ s
  refine hloc.trans (Finset.prod_congr rfl fun i _ => ?_)
  symm
  refine (Fintype.prod_equiv (hfib i v) _ (fun _ : Unit =>
    localEulerFactor (D_i i) ((ePlace i).symm v) (resFDRep (πG i) ρ) s) fun p => ?_).trans
    (Fintype.prod_unique _)
  have hp : p.1 = (ePlace i).symm v := (ePlace i).injective (by simp [p.2])
  rw [hp]

/-- **Global Step-1 Idempotent-Orbit Euler Product (`global_idempotent_orbit_product`):**
Directly consumes `localEulerFactor_idempotent_orbit_eq_prod` via `global_lFun_product_of_local_factor_eq`! -/
theorem global_idempotent_orbit_product
    {H : Type} [Group H] [Fintype H]
    (D : LocalEulerData H) {n : ℕ} (stabSub : Fin n → Subgroup H) [∀ i, (stabSub i).Normal]
    (proj : ∀ (v : D.Place) (i : Fin n), (H ⧸ stabSub i) → Module.End ℂ (D.localV v))
    (h_idem : ∀ v i q, proj v i q ∘ₗ proj v i q = proj v i q)
    (h_orth : ∀ v i q j r, (i ≠ j ∨ ¬ HEq q r) → proj v i q ∘ₗ proj v j r = 0)
    (h_sum : ∀ v, (∑ i : Fin n, ∑ q : H ⧸ stabSub i, proj v i q) = LinearMap.id)
    (h_equiv : ∀ (v : D.Place) (d : D.Decomp v) (i : Fin n) (q : H ⧸ stabSub i) (u : D.localV v),
      (D.localV v).ρ d (proj v i q u) =
        proj v i (((D.toG v d : H) : H ⧸ stabSub i) * q) ((D.localV v).ρ d u))
    (χ : H →* ℂˣ)
    (L_i : Fin n → ℂ → ℂ)
    (h_ana_i : ∀ i, AnalyticOnNhd ℂ (L_i i) Set.univ)
    (h_ord_i : ∀ i, analyticOrderAt (L_i i) 1 ≠ ⊤)
    (h_euler_i : ∀ (i : Fin n) (s : ℂ), (3 / 2 : ℝ) < s.re →
      let D_i := orbitFactorEuler D (stabSub i) (fun v => proj v i) (fun v d q u => h_equiv v d i q u)
      HasProd (fun p : D_i.Place => localEulerFactor D_i p (oneDimFDRep (χ.comp (stabSub i).subtype)) s)
        (L_i i s)) :
    let L_prod : ℂ → ℂ := fun s => ∏ i : Fin n, L_i i s
    AnalyticOnNhd ℂ L_prod Set.univ ∧
    analyticOrderAt L_prod 1 ≠ ⊤ ∧
    analyticOrderNatAt L_prod 1 = ∑ i : Fin n, analyticOrderNatAt (L_i i) 1 ∧
    (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      HasProd (fun v : D.Place => localEulerFactor D v (oneDimFDRep χ) s) (L_prod s)) := by
  let D_i : ∀ i : Fin n, LocalEulerData (stabSub i) :=
    fun i => orbitFactorEuler D (stabSub i) (fun v => proj v i) (fun v d q u => h_equiv v d i q u)
  let hfib : ∀ (i : Fin n) (v : D.Place), {p : (D_i i).Place // p.1 = v} ≃ PlaceFiber D (stabSub i) v :=
    fun i v =>
      { toFun := fun p => p.2 ▸ p.1.2
        invFun := fun w => ⟨⟨v, w⟩, rfl⟩
        left_inv := fun ⟨⟨v', w'⟩, hv⟩ => by subst hv; rfl
        right_inv := fun _ => rfl }
  let _ : ∀ (i : Fin n) (v : D.Place), Fintype {p : (D_i i).Place // p.1 = v} :=
    fun i v => Fintype.ofEquiv _ (hfib i v).symm
  refine global_lFun_product_of_local_factor_eq D (oneDimFDRep χ) (fun i => stabSub i) D_i
    (fun i => oneDimFDRep (χ.comp (stabSub i).subtype)) L_i h_ana_i h_ord_i h_euler_i
    (fun _ p => p.1) fun v s _ => ?_
  have hloc := localEulerFactor_idempotent_orbit_eq_prod D stabSub proj h_idem h_orth h_sum h_equiv v χ s
  refine hloc.trans (Finset.prod_congr rfl fun i _ => ?_)
  exact Fintype.prod_equiv (hfib i v).symm _ _ fun w => rfl

end BSDArtinCMRM.Proofs
