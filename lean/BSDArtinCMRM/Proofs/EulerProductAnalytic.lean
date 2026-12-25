-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Proofs.RepTheoryCore
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.LinearAlgebra.TensorProduct.Prod

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators
open CategoryTheory

/-! ### Local-to-Global Analytic Euler-Product Identities

Proves global isomorphism invariance (`L(ρ₁) = L(ρ₂)`), direct-sum multiplicativity
(`L(ρ₁ ⊕ ρ₂) = L(ρ₁) * L(ρ₂)`), and global character-twist equalities (`L(ρ ⊗ η) = L(ρ)`,
`L(ψ · η) = L(ψ)`, `L(Ind_H^G (χ · δ|_H)) = L(Ind_H^G χ)`) from local Frobenius conjugacy and
block decompositions on `(V_v ⊗_ℂ (ρ|_{D_v})^∨)^{I_v}` (`LinearMap.det_conj`,
`LinearMap.det_prodMap`), right-half-plane convergence (`HasProd.mul`, `HasProd.unique` on
`Re s > 3/2`), and the complex identity principle (`AnalyticOnNhd.eq_of_eventuallyEq`).
-/

/-- Explicit `ℂ`-linear equivalence identifying the carrier of `dualFDRep V` with `Module.Dual ℂ V`. -/
noncomputable def dualToLinear {G : Type} [Group G] (V : FDRep ℂ G) :
    (dualFDRep V : Type) ≃ₗ[ℂ] Module.Dual ℂ V :=
  LinearEquiv.refl ℂ (Module.Dual ℂ V)

/-- Explicit `ℂ`-linear equivalence identifying the carrier of `resFDRep φ V` with `V`. -/
noncomputable def resToCarrier {H G : Type} [Group H] [Group G] (φ : H →* G) (V : FDRep ℂ G) :
    (resFDRep φ V : Type) ≃ₗ[ℂ] (V : Type) :=
  LinearEquiv.refl ℂ (V : Type)

/-- Two entire functions on `ℂ` that agree on `{s : ℂ | (3 / 2 : ℝ) < s.re}` are equal everywhere
on `ℂ` (`AnalyticOnNhd.eq_of_eventuallyEq`). -/
lemma entire_eq_of_eq_on_halfPlane {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (heq : ∀ s : ℂ, (3 / 2 : ℝ) < s.re → f s = g s) : f = g := by
  have hopen : IsOpen {s : ℂ | (3 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 : ℂ) ∈ {s : ℂ | (3 / 2 : ℝ) < s.re} := by
    change (3 / 2 : ℝ) < ((2 : ℂ)).re
    norm_num
  have hev : f =ᶠ[nhds (2 : ℂ)] g :=
    Filter.eventually_of_mem (hopen.mem_nhds hmem) fun s hs => heq s hs
  exact hf.eq_of_eventuallyEq hg hev

/-- Conjugating an endomorphism `T` by a linear equivalence `e` preserves `det(I - c • T)`. -/
lemma det_id_sub_smul_conj {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂]
    (e : W₁ ≃ₗ[ℂ] W₂) (T₁ : Module.End ℂ W₁) (T₂ : Module.End ℂ W₂)
    (hconj : ∀ x : W₁, e (T₁ x) = T₂ (e x)) (c : ℂ) :
    LinearMap.det (LinearMap.id - c • T₁) = LinearMap.det (LinearMap.id - c • T₂) := by
  have hmap : LinearMap.id - c • T₂ =
      (e : W₁ →ₗ[ℂ] W₂) ∘ₗ (LinearMap.id - c • T₁) ∘ₗ (e.symm : W₂ →ₗ[ℂ] W₁) := by
    ext y
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub, map_smul, hconj,
      LinearEquiv.apply_symm_apply]
  rw [hmap, LinearMap.det_conj]

/-- Local Euler-factor invariance under a `ℂ`-linear equivalence intertwining local Frobenius
endomorphisms. -/
lemma localEulerFactor_eq_of_conj {G : Type} [Group G] (D : LocalEulerData G) (v : D.Place)
    {ρ₁ ρ₂ : FDRep ℂ G}
    (e : localInvSpace D v ρ₁ ≃ₗ[ℂ] localInvSpace D v ρ₂)
    (hconj : ∀ x, e (localFrobEndo D v ρ₁ x) = localFrobEndo D v ρ₂ (e x)) (s : ℂ) :
    localEulerFactor D v ρ₁ s = localEulerFactor D v ρ₂ s := by
  unfold localEulerFactor
  congr 1
  exact det_id_sub_smul_conj e (localFrobEndo D v ρ₁) (localFrobEndo D v ρ₂) hconj _

/-- Any `D_v`-equivariant linear isomorphism on the tensor product restricts to a `ℂ`-linear
equivalence on `I_v`-invariants. -/
noncomputable def localInvEquivOfTensorEquiv {G : Type} [Group G] (D : LocalEulerData G)
    (v : D.Place) {ρ₁ ρ₂ : FDRep ℂ G}
    (e : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁)) ≃ₗ[ℂ]
         TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂)))
    (hequiv : ∀ (d : D.Decomp v)
      (x : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁))),
      e ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁))).ρ d x) =
        (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂))).ρ d (e x)) :
    localInvSpace D v ρ₁ ≃ₗ[ℂ] localInvSpace D v ρ₂ where
  toFun x :=
    ⟨e x.1, fun k => by
      have hx : (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁))).ρ
          (k : D.Decomp v) x.1 = x.1 := x.2 k
      change (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂))).ρ
          (k : D.Decomp v) (e x.1) = e x.1
      rw [← hequiv (k : D.Decomp v) x.1, hx]⟩
  invFun y :=
    ⟨e.symm y.1, fun k => by
      have hy : (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂))).ρ
          (k : D.Decomp v) y.1 = y.1 := y.2 k
      change (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁))).ρ
          (k : D.Decomp v) (e.symm y.1) = e.symm y.1
      apply e.injective
      rw [hequiv (k : D.Decomp v) (e.symm y.1), e.apply_symm_apply, hy]⟩
  map_add' _ _ := Subtype.ext (e.map_add _ _)
  map_smul' _ _ := Subtype.ext (e.map_smul _ _)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Local conjugacy from a representation isomorphism `ρ₁ ≅ ρ₂` via `dualFDRep`. -/
lemma localEulerFactor_iso {G : Type} [Group G] (D : LocalEulerData G) (v : D.Place)
    {ρ₁ ρ₂ : FDRep ℂ G} (iso : ρ₁ ≅ ρ₂) (s : ℂ) :
    localEulerFactor D v ρ₁ s = localEulerFactor D v ρ₂ s := by
  let r1 := resToCarrier (D.toG v) ρ₁
  let r2 := resToCarrier (D.toG v) ρ₂
  let d1 := dualToLinear (resFDRep (D.toG v) ρ₁)
  let d2 := dualToLinear (resFDRep (D.toG v) ρ₂)
  let invMap : (resFDRep (D.toG v) ρ₂ : Type) →ₗ[ℂ] (resFDRep (D.toG v) ρ₁ : Type) :=
    r1.symm.toLinearMap.comp ((fdrepHomLinear iso.inv).comp r2.toLinearMap)
  let homMap : (resFDRep (D.toG v) ρ₁ : Type) →ₗ[ℂ] (resFDRep (D.toG v) ρ₂ : Type) :=
    r2.symm.toLinearMap.comp ((fdrepHomLinear iso.hom).comp r1.toLinearMap)
  let eDual : (dualFDRep (resFDRep (D.toG v) ρ₁) : Type) ≃ₗ[ℂ]
      (dualFDRep (resFDRep (D.toG v) ρ₂) : Type) :=
    { toFun := fun φ => d2.symm ((d1 φ).comp invMap)
      invFun := fun ψ => d1.symm ((d2 ψ).comp homMap)
      map_add' := fun _ _ => d2.injective (LinearMap.ext fun _ => rfl)
      map_smul' := fun _ _ => d2.injective (LinearMap.ext fun _ => rfl)
      left_inv := fun φ => d1.injective (LinearMap.ext fun x => by
        have h : fdrepHomLinear iso.inv (fdrepHomLinear iso.hom (r1 x)) = r1 x := by
          have h1 := congrArg (fun f => fdrepHomLinear f (r1 x)) iso.hom_inv_id
          exact h1
        change d1 φ (r1.symm (fdrepHomLinear iso.inv (r2 (r2.symm (fdrepHomLinear iso.hom (r1 x)))))) =
          d1 φ x
        rw [r2.apply_symm_apply, h, r1.symm_apply_apply])
      right_inv := fun ψ => d2.injective (LinearMap.ext fun y => by
        have h : fdrepHomLinear iso.hom (fdrepHomLinear iso.inv (r2 y)) = r2 y := by
          have h1 := congrArg (fun f => fdrepHomLinear f (r2 y)) iso.inv_hom_id
          exact h1
        change d2 ψ (r2.symm (fdrepHomLinear iso.hom (r1 (r1.symm (fdrepHomLinear iso.inv (r2 y)))))) =
          d2 ψ y
        rw [r1.apply_symm_apply, h, r2.symm_apply_apply]) }
  let eT : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁)) ≃ₗ[ℂ]
      TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂)) :=
    TensorProduct.congr (LinearEquiv.refl ℂ _) eDual
  have hequiv : ∀ (d : D.Decomp v)
      (x : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁))),
      eT ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁))).ρ d x) =
        (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂))).ρ d (eT x) := by
    intro d
    let L1 : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁)) →ₗ[ℂ]
        TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂)) :=
      eT.toLinearMap.comp ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁))).ρ d)
    let L2 : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁)) →ₗ[ℂ]
        TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂)) :=
      ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂))).ρ d).comp eT.toLinearMap
    have hL : L1 = L2 := TensorProduct.ext' fun a φ => by
      change TensorProduct.tmul ℂ ((D.localV v).ρ d a)
          (eDual ((dualFDRep (resFDRep (D.toG v) ρ₁)).ρ d φ)) =
        TensorProduct.tmul ℂ ((D.localV v).ρ d a)
          ((dualFDRep (resFDRep (D.toG v) ρ₂)).ρ d (eDual φ))
      congr 1
      apply d2.injective
      refine LinearMap.ext fun y => ?_
      have hcomm := (fdrep_hom_comm iso.inv (D.toG v d⁻¹) (r2 y)).symm
      change d1 φ (ρ₁.ρ (D.toG v d⁻¹) (fdrepHomLinear iso.inv (r2 y))) =
        d1 φ (fdrepHomLinear iso.inv (ρ₂.ρ (D.toG v d⁻¹) (r2 y)))
      exact congrArg (d1 φ) hcomm
    exact LinearMap.congr_fun hL
  let eInv := localInvEquivOfTensorEquiv D v eT hequiv
  exact localEulerFactor_eq_of_conj D v eInv (fun x => Subtype.ext (hequiv (D.frob v) x.1)) s

/-- **Global Isomorphism Invariance (`L(ρ₁) = L(ρ₂)`)** proved from local conjugacy, `HasProd.unique`
on `Re s > 3/2`, and `AnalyticOnNhd.eq_of_eventuallyEq`. -/
theorem lFun_iso_of_eulerProduct {G : Type} [Group G] (D : LocalEulerData G)
    (L : FDRep ℂ G → (ℂ → ℂ))
    (hL_ana : ∀ ρ, AnalyticOnNhd ℂ (L ρ) Set.univ)
    (hL_euler : HasEulerProduct D L)
    {ρ₁ ρ₂ : FDRep ℂ G} (hiso : Nonempty (ρ₁ ≅ ρ₂)) :
    L ρ₁ = L ρ₂ := by
  obtain ⟨iso⟩ := hiso
  refine entire_eq_of_eq_on_halfPlane (hL_ana ρ₁) (hL_ana ρ₂) fun s hs => ?_
  have h1 := hL_euler ρ₁ s hs
  have h2 := hL_euler ρ₂ s hs
  have hfun : (fun v : D.Place => localEulerFactor D v ρ₁ s) =
      fun v : D.Place => localEulerFactor D v ρ₂ s :=
    funext fun v => localEulerFactor_iso D v iso s
  rw [hfun] at h1
  exact h1.unique h2

/-- Local block-diagonal Euler-factor multiplicativity on `prodFDRep ρ₁ ρ₂` via
`LinearMap.det_conj` and `LinearMap.det_prodMap`. -/
lemma localEulerFactor_prod {G : Type} [Group G] (D : LocalEulerData G) (v : D.Place)
    (ρ₁ ρ₂ : FDRep ℂ G) (s : ℂ) :
    localEulerFactor D v (prodFDRep ρ₁ ρ₂) s =
      localEulerFactor D v ρ₁ s * localEulerFactor D v ρ₂ s := by
  let d12 := dualToLinear (resFDRep (D.toG v) (prodFDRep ρ₁ ρ₂))
  let d1 := dualToLinear (resFDRep (D.toG v) ρ₁)
  let d2 := dualToLinear (resFDRep (D.toG v) ρ₂)
  let r12 : (resFDRep (D.toG v) (prodFDRep ρ₁ ρ₂) : Type) ≃ₗ[ℂ]
      (resFDRep (D.toG v) ρ₁ : Type) × (resFDRep (D.toG v) ρ₂ : Type) :=
    LinearEquiv.refl ℂ (ρ₁.V × ρ₂.V)
  let eDual : (dualFDRep (resFDRep (D.toG v) (prodFDRep ρ₁ ρ₂)) : Type) ≃ₗ[ℂ]
      (dualFDRep (resFDRep (D.toG v) ρ₁) : Type) × (dualFDRep (resFDRep (D.toG v) ρ₂) : Type) :=
    { toFun := fun φ =>
        (d1.symm (((d12 φ).comp r12.symm.toLinearMap).comp (LinearMap.inl ℂ _ _)),
         d2.symm (((d12 φ).comp r12.symm.toLinearMap).comp (LinearMap.inr ℂ _ _)))
      invFun := fun p => d12.symm (((d1 p.1).coprod (d2 p.2)).comp r12.toLinearMap)
      map_add' := fun _ _ => Prod.ext (d1.injective (LinearMap.ext fun _ => rfl))
        (d2.injective (LinearMap.ext fun _ => rfl))
      map_smul' := fun _ _ => Prod.ext (d1.injective (LinearMap.ext fun _ => rfl))
        (d2.injective (LinearMap.ext fun _ => rfl))
      left_inv := fun φ => d12.injective (LinearMap.ext fun x => by
        rcases x with ⟨x₁, x₂⟩
        change d12 φ (r12.symm (x₁, 0)) + d12 φ (r12.symm (0, x₂)) = d12 φ (r12.symm (x₁, x₂))
        rw [← (d12 φ).map_add, ← r12.symm.map_add]
        congr 2
        exact Prod.ext (add_zero x₁) (zero_add x₂))
      right_inv := fun ⟨φ₁, φ₂⟩ => Prod.ext
        (d1.injective (LinearMap.ext fun x₁ => by
          dsimp only [d12, d1, d2, dualToLinear, r12]
          change d1 φ₁ x₁ + d2 φ₂ 0 = d1 φ₁ x₁; simp))
        (d2.injective (LinearMap.ext fun x₂ => by
          dsimp only [d12, d1, d2, dualToLinear, r12]
          change d1 φ₁ 0 + d2 φ₂ x₂ = d2 φ₂ x₂; simp)) }
  let eT : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) (prodFDRep ρ₁ ρ₂))) ≃ₗ[ℂ]
      TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁)) ×
      TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂)) :=
    (TensorProduct.congr (LinearEquiv.refl ℂ _) eDual).trans
      (TensorProduct.prodRight ℂ ℂ (D.localV v)
        (dualFDRep (resFDRep (D.toG v) ρ₁)) (dualFDRep (resFDRep (D.toG v) ρ₂)))
  have hequiv : ∀ (d : D.Decomp v)
      (x : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) (prodFDRep ρ₁ ρ₂)))),
      eT ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) (prodFDRep ρ₁ ρ₂)))).ρ d x) =
        ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁))).ρ d (eT x).1,
         (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂))).ρ d (eT x).2) := by
    intro d
    let L1 : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) (prodFDRep ρ₁ ρ₂))) →ₗ[ℂ]
        TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁)) ×
        TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂)) :=
      eT.toLinearMap.comp
        ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) (prodFDRep ρ₁ ρ₂)))).ρ d)
    let L2 : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) (prodFDRep ρ₁ ρ₂))) →ₗ[ℂ]
        TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁)) ×
        TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂)) :=
      (((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁))).ρ d).prodMap
        ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂))).ρ d)).comp eT.toLinearMap
    have hL : L1 = L2 := TensorProduct.ext' fun a φ => Prod.ext
      (by
        change TensorProduct.tmul ℂ ((D.localV v).ρ d a) _ =
          TensorProduct.tmul ℂ ((D.localV v).ρ d a) _
        congr 1; apply d1.injective; refine LinearMap.ext fun y₁ => ?_
        change d12 φ (ρ₁.ρ (D.toG v d⁻¹) y₁, ρ₂.ρ (D.toG v d⁻¹) 0) =
          d12 φ (ρ₁.ρ (D.toG v d⁻¹) y₁, 0)
        rw [map_zero])
      (by
        change TensorProduct.tmul ℂ ((D.localV v).ρ d a) _ =
          TensorProduct.tmul ℂ ((D.localV v).ρ d a) _
        congr 1; apply d2.injective; refine LinearMap.ext fun y₂ => ?_
        change d12 φ (ρ₁.ρ (D.toG v d⁻¹) 0, ρ₂.ρ (D.toG v d⁻¹) y₂) =
          d12 φ (0, ρ₂.ρ (D.toG v d⁻¹) y₂)
        rw [map_zero])
    exact LinearMap.congr_fun hL
  let eInv : localInvSpace D v (prodFDRep ρ₁ ρ₂) ≃ₗ[ℂ]
      localInvSpace D v ρ₁ × localInvSpace D v ρ₂ :=
    { toFun := fun x =>
        (⟨(eT x.1).1, fun k => by
          have hx : (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) (prodFDRep ρ₁ ρ₂)))).ρ
              (k : D.Decomp v) x.1 = x.1 := x.2 k
          have hk := congrArg Prod.fst (hequiv (k : D.Decomp v) x.1)
          rw [hx] at hk
          exact hk.symm⟩,
         ⟨(eT x.1).2, fun k => by
          have hx : (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) (prodFDRep ρ₁ ρ₂)))).ρ
              (k : D.Decomp v) x.1 = x.1 := x.2 k
          have hk := congrArg Prod.snd (hequiv (k : D.Decomp v) x.1)
          rw [hx] at hk
          exact hk.symm⟩)
      invFun := fun p =>
        ⟨eT.symm (p.1.1, p.2.1), fun k => by
          change (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) (prodFDRep ρ₁ ρ₂)))).ρ
              (k : D.Decomp v) (eT.symm (p.1.1, p.2.1)) = eT.symm (p.1.1, p.2.1)
          apply eT.injective
          rw [hequiv (k : D.Decomp v), eT.apply_symm_apply]
          have h1 : (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₁))).ρ
              (k : D.Decomp v) p.1.1 = p.1.1 := p.1.2 k
          have h2 : (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ₂))).ρ
              (k : D.Decomp v) p.2.1 = p.2.1 := p.2.2 k
          exact Prod.ext h1 h2⟩
      map_add' := fun _ _ => Prod.ext (Subtype.ext (congrArg Prod.fst (eT.map_add _ _)))
        (Subtype.ext (congrArg Prod.snd (eT.map_add _ _)))
      map_smul' := fun _ _ => Prod.ext (Subtype.ext (congrArg Prod.fst (eT.map_smul _ _)))
        (Subtype.ext (congrArg Prod.snd (eT.map_smul _ _)))
      left_inv := fun x => Subtype.ext (eT.symm_apply_apply x.1)
      right_inv := fun p => Prod.ext
        (Subtype.ext (congrArg Prod.fst (eT.apply_symm_apply (p.1.1, p.2.1))))
        (Subtype.ext (congrArg Prod.snd (eT.apply_symm_apply (p.1.1, p.2.1)))) }
  have hconj : ∀ x : localInvSpace D v (prodFDRep ρ₁ ρ₂),
      eInv (localFrobEndo D v (prodFDRep ρ₁ ρ₂) x) =
        ((localFrobEndo D v ρ₁).prodMap (localFrobEndo D v ρ₂)) (eInv x) := by
    intro x
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (hequiv (D.frob v) x.1))
    · exact Subtype.ext (congrArg Prod.snd (hequiv (D.frob v) x.1))
  set c : ℂ := ((D.q v : ℝ) : ℂ) ^ (-s)
  have hdet_eq : LinearMap.det (LinearMap.id - c • localFrobEndo D v (prodFDRep ρ₁ ρ₂)) =
      LinearMap.det (LinearMap.id - c • localFrobEndo D v ρ₁) *
      LinearMap.det (LinearMap.id - c • localFrobEndo D v ρ₂) := by
    rw [det_id_sub_smul_conj eInv (localFrobEndo D v (prodFDRep ρ₁ ρ₂))
      ((localFrobEndo D v ρ₁).prodMap (localFrobEndo D v ρ₂)) hconj c]
    have hprod_map :
        LinearMap.id - c • (localFrobEndo D v ρ₁).prodMap (localFrobEndo D v ρ₂) =
          (LinearMap.id - c • localFrobEndo D v ρ₁).prodMap
            (LinearMap.id - c • localFrobEndo D v ρ₂) := by
      ext p <;> simp
    rw [hprod_map, LinearMap.det_prodMap]
  unfold localEulerFactor
  rw [hdet_eq, mul_inv]

/-- **Global Direct-Sum Multiplicativity (`L(ρ₁ ⊕ ρ₂) = L(ρ₁) * L(ρ₂)`)** proved from local
block-diagonal determinants (`LinearMap.det_prodMap`), `HasProd.mul` and `HasProd.unique` on
`Re s > 3/2`, and `AnalyticOnNhd.eq_of_eventuallyEq`. -/
theorem lFun_prod_of_eulerProduct {G : Type} [Group G] (D : LocalEulerData G)
    (L : FDRep ℂ G → (ℂ → ℂ))
    (hL_ana : ∀ ρ, AnalyticOnNhd ℂ (L ρ) Set.univ)
    (hL_euler : HasEulerProduct D L)
    (ρ₁ ρ₂ : FDRep ℂ G) :
    L (prodFDRep ρ₁ ρ₂) = fun s => L ρ₁ s * L ρ₂ s := by
  have hmul_ana : AnalyticOnNhd ℂ (fun s => L ρ₁ s * L ρ₂ s) Set.univ :=
    (hL_ana ρ₁).mul (hL_ana ρ₂)
  refine entire_eq_of_eq_on_halfPlane (hL_ana (prodFDRep ρ₁ ρ₂)) hmul_ana fun s hs => ?_
  have h12 := hL_euler (prodFDRep ρ₁ ρ₂) s hs
  have hmul : HasProd (fun v : D.Place => localEulerFactor D v ρ₁ s * localEulerFactor D v ρ₂ s)
      (L ρ₁ s * L ρ₂ s) :=
    (hL_euler ρ₁ s hs).mul (hL_euler ρ₂ s hs)
  have hfun : (fun v : D.Place => localEulerFactor D v (prodFDRep ρ₁ ρ₂) s) =
      fun v : D.Place => localEulerFactor D v ρ₁ s * localEulerFactor D v ρ₂ s :=
    funext fun v => localEulerFactor_prod D v ρ₁ ρ₂ s
  rw [hfun] at h12
  exact h12.unique hmul

/-- Local twist equality via the exact inverse shift `η⁻¹` (Theorem 2.4 Step 2, `z_{η⁻¹}^*`):
if `D.localV v` has an `η⁻¹ ∘ toG v`-twisted automorphism, then twisting ANY `ρ : FDRep ℂ G` by
`oneDimFDRep η` leaves `localEulerFactor D v ρ s` unchanged! -/
lemma localEulerFactor_tensor_oneDim_eq {G : Type} [Group G] (D : LocalEulerData G) (v : D.Place)
    (ρ : FDRep ℂ G) (η : G →* ℂˣ)
    (htw : HasTwistedAut (D.localV v) (η⁻¹.comp (D.toG v))) (s : ℂ) :
    localEulerFactor D v (tensorFDRep ρ (oneDimFDRep η)) s = localEulerFactor D v ρ s := by
  obtain ⟨α, hα⟩ := htw
  let eOne : (oneDimFDRep η : Type) ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  let r1 := resToCarrier (D.toG v) (tensorFDRep ρ (oneDimFDRep η))
  let r2 := resToCarrier (D.toG v) ρ
  let d1 := dualToLinear (resFDRep (D.toG v) (tensorFDRep ρ (oneDimFDRep η)))
  let d2 := dualToLinear (resFDRep (D.toG v) ρ)
  let eR : (resFDRep (D.toG v) (tensorFDRep ρ (oneDimFDRep η)) : Type) ≃ₗ[ℂ]
      (resFDRep (D.toG v) ρ : Type) :=
    r1.trans (((TensorProduct.congr (LinearEquiv.refl ℂ _) eOne).trans (TensorProduct.rid ℂ _)).trans
      r2.symm)
  let eDual : (dualFDRep (resFDRep (D.toG v) (tensorFDRep ρ (oneDimFDRep η))) : Type) ≃ₗ[ℂ]
      (dualFDRep (resFDRep (D.toG v) ρ) : Type) :=
    { toFun := fun φ => d2.symm ((d1 φ).comp eR.symm.toLinearMap)
      invFun := fun ψ => d1.symm ((d2 ψ).comp eR.toLinearMap)
      map_add' := fun _ _ => d2.injective (LinearMap.ext fun _ => rfl)
      map_smul' := fun _ _ => d2.injective (LinearMap.ext fun _ => rfl)
      left_inv := fun φ => d1.injective (LinearMap.ext fun x => congrArg (d1 φ) (eR.symm_apply_apply x))
      right_inv := fun ψ => d2.injective (LinearMap.ext fun y => congrArg (d2 ψ) (eR.apply_symm_apply y)) }
  let eT : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) (tensorFDRep ρ (oneDimFDRep η)))) ≃ₗ[ℂ]
      TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ)) :=
    TensorProduct.congr α eDual
  have hequiv : ∀ (d : D.Decomp v)
      (x : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) (tensorFDRep ρ (oneDimFDRep η))))),
      eT ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) (tensorFDRep ρ (oneDimFDRep η))))).ρ d x) =
        (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ d (eT x) := by
    intro d
    let L1 : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) (tensorFDRep ρ (oneDimFDRep η)))) →ₗ[ℂ]
        TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ)) :=
      eT.toLinearMap.comp
        ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) (tensorFDRep ρ (oneDimFDRep η))))).ρ d)
    let L2 : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) (tensorFDRep ρ (oneDimFDRep η)))) →ₗ[ℂ]
        TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ)) :=
      ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ d).comp eT.toLinearMap
    have hL : L1 = L2 := TensorProduct.ext' fun a φ => by
      have hαd : (D.localV v).ρ d (α a) = ((η (D.toG v d) : ℂ)⁻¹) • α ((D.localV v).ρ d a) := by
        simpa [MonoidHom.comp_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val] using hα d a
      have hdual_d : eDual ((dualFDRep (resFDRep (D.toG v) (tensorFDRep ρ (oneDimFDRep η)))).ρ d φ) =
          ((η (D.toG v d) : ℂ)⁻¹) • ((dualFDRep (resFDRep (D.toG v) ρ)).ρ d (eDual φ)) := by
        apply d2.injective
        refine LinearMap.ext fun y => ?_
        have h1 : (oneDimFDRep η).ρ (D.toG v d⁻¹) (eOne.symm 1) =
            ((η (D.toG v d) : ℂ)⁻¹) • eOne.symm 1 := by
          change ((η (D.toG v d⁻¹) : ℂˣ) : ℂ) * 1 = ((η (D.toG v d) : ℂ)⁻¹) * 1
          simp [map_inv, Units.val_inv_eq_inv_val]
        change d1 φ (TensorProduct.tmul ℂ (ρ.ρ (D.toG v d⁻¹) (r2 y))
            ((oneDimFDRep η).ρ (D.toG v d⁻¹) (eOne.symm 1))) =
          ((η (D.toG v d) : ℂ)⁻¹) *
            d1 φ (TensorProduct.tmul ℂ (ρ.ρ (D.toG v d⁻¹) (r2 y)) (eOne.symm 1))
        rw [h1, TensorProduct.tmul_smul]
        exact (d1 φ).map_smul ((η (D.toG v d) : ℂ)⁻¹)
          (r1.symm (TensorProduct.tmul ℂ (ρ.ρ (D.toG v d⁻¹) (r2 y)) (eOne.symm 1)))
      change TensorProduct.tmul ℂ (α ((D.localV v).ρ d a))
          (eDual ((dualFDRep (resFDRep (D.toG v) (tensorFDRep ρ (oneDimFDRep η)))).ρ d φ)) =
        TensorProduct.tmul ℂ ((D.localV v).ρ d (α a))
          ((dualFDRep (resFDRep (D.toG v) ρ)).ρ d (eDual φ))
      rw [hdual_d, hαd, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    exact LinearMap.congr_fun hL
  let eInv := localInvEquivOfTensorEquiv D v eT hequiv
  exact localEulerFactor_eq_of_conj D v eInv (fun x => Subtype.ext (hequiv (D.frob v) x.1)) s

/-- **Global Character-Twist Invariance (`L(ρ ⊗ η) = L(ρ)`)** proved from placewise inverse-shift
`HasTwistedAut (D.localV v) (η⁻¹.comp (D.toG v))` (`z_{η⁻¹}^*`), `HasProd.unique` on
`Re s > 3/2`, and `AnalyticOnNhd.eq_of_eventuallyEq`. -/
theorem lFun_tensor_oneDim_eq_of_eulerProduct {G : Type} [Group G] (D : LocalEulerData G)
    (L : FDRep ℂ G → (ℂ → ℂ))
    (hL_ana : ∀ ρ, AnalyticOnNhd ℂ (L ρ) Set.univ)
    (hL_euler : HasEulerProduct D L)
    (ρ : FDRep ℂ G) (η : G →* ℂˣ)
    (htw : ∀ v : D.Place, HasTwistedAut (D.localV v) (η⁻¹.comp (D.toG v))) :
    L (tensorFDRep ρ (oneDimFDRep η)) = L ρ := by
  refine entire_eq_of_eq_on_halfPlane (hL_ana (tensorFDRep ρ (oneDimFDRep η))) (hL_ana ρ)
    fun s hs => ?_
  have h1 := hL_euler (tensorFDRep ρ (oneDimFDRep η)) s hs
  have h2 := hL_euler ρ s hs
  have hfun : (fun v : D.Place => localEulerFactor D v (tensorFDRep ρ (oneDimFDRep η)) s) =
      fun v : D.Place => localEulerFactor D v ρ s :=
    funext fun v => localEulerFactor_tensor_oneDim_eq D v ρ η (htw v) s
  rw [hfun] at h1
  exact h1.unique h2

/-- Canonical isomorphism `oneDimFDRep (ψ * η) ≅ tensorFDRep (oneDimFDRep ψ) (oneDimFDRep η)`. -/
noncomputable def oneDimMulIsoTensor {G : Type} [Group G] (ψ η : G →* ℂˣ) :
    oneDimFDRep (ψ * η) ≅ tensorFDRep (oneDimFDRep ψ) (oneDimFDRep η) := by
  let e1 : (oneDimFDRep ψ : Type) ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  let e2 : (oneDimFDRep η : Type) ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  let e12 : (oneDimFDRep (ψ * η) : Type) ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  let eLin : (oneDimFDRep (ψ * η) : Type) ≃ₗ[ℂ]
      (tensorFDRep (oneDimFDRep ψ) (oneDimFDRep η) : Type) :=
    e12.trans ((TensorProduct.rid ℂ ℂ).symm.trans (TensorProduct.congr e1.symm e2.symm))
  refine mkFDRepIso eLin (fun g c => ?_)
  change TensorProduct.tmul ℂ (e1.symm (((ψ g : ℂ) * (η g : ℂ)) * e12 c)) (e2.symm 1) =
    TensorProduct.tmul ℂ (e1.symm ((ψ g : ℂ) * e12 c)) (e2.symm ((η g : ℂ) * 1))
  have h1 : e1.symm (((ψ g : ℂ) * (η g : ℂ)) * e12 c) =
      (η g : ℂ) • e1.symm ((ψ g : ℂ) * e12 c) := by
    change ((ψ g : ℂ) * (η g : ℂ)) * e12 c = (η g : ℂ) * ((ψ g : ℂ) * e12 c)
    ring
  have h2 : e2.symm ((η g : ℂ) * 1) = (η g : ℂ) • e2.symm 1 := rfl
  rw [h1, h2, TensorProduct.smul_tmul]

/-- **Corollary A (Theorem 2.4 Step 2 Global Character-Twist `L`-Equality):**
`L(oneDimFDRep (ψ * η)) = L(oneDimFDRep ψ)` from placewise inverse-shift
`HasTwistedAut (D.localV v) (η⁻¹.comp (D.toG v))` (`z_{η⁻¹}^*`). -/
theorem lFun_oneDim_twist_eq_of_eulerProduct {G : Type} [Group G] (D : LocalEulerData G)
    (L : FDRep ℂ G → (ℂ → ℂ))
    (hL_ana : ∀ ρ, AnalyticOnNhd ℂ (L ρ) Set.univ)
    (hL_euler : HasEulerProduct D L)
    (ψ η : G →* ℂˣ)
    (htw : ∀ v : D.Place, HasTwistedAut (D.localV v) (η⁻¹.comp (D.toG v))) :
    L (oneDimFDRep (ψ * η)) = L (oneDimFDRep ψ) := by
  rw [lFun_iso_of_eulerProduct D L hL_ana hL_euler ⟨oneDimMulIsoTensor ψ η⟩]
  exact lFun_tensor_oneDim_eq_of_eulerProduct D L hL_ana hL_euler (oneDimFDRep ψ) η htw

/-- **Projection Formula (`Ind_H^G (χ · δ|_H) ≅ (Ind_H^G χ) ⊗ δ`)** for any finite group `G`,
subgroup `H ≤ G`, `χ : H →* ℂˣ`, and global character `δ : G →* ℂˣ`. -/
noncomputable def indOneDimMulResIsoTensor {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) (δ : G →* ℂˣ) :
    indSubgroupFDRep H (oneDimFDRep (χ * δ.comp H.subtype)) ≅
      tensorFDRep (indSubgroupFDRep H (oneDimFDRep χ)) (oneDimFDRep δ) := by
  let e1 : (oneDimFDRep χ : Type) ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  let e2 : (oneDimFDRep (χ * δ.comp H.subtype) : Type) ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  let eδ : (oneDimFDRep δ : Type) ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  let eBase : (indSubgroupFDRep H (oneDimFDRep (χ * δ.comp H.subtype)) : Type) ≃ₗ[ℂ]
      (indSubgroupFDRep H (oneDimFDRep χ) : Type) :=
    { toFun := fun f =>
        ⟨fun g => e1.symm ((δ g : ℂ)⁻¹ * e2 (f.1 g)), fun h g => by
          have hf := f.2 h g
          change (δ ((h : G) * g) : ℂ)⁻¹ * e2 (f.1 ((h : G) * g)) =
            (χ h : ℂ) * ((δ g : ℂ)⁻¹ * e2 (f.1 g))
          rw [show e2 (f.1 ((h : G) * g)) = ((χ h : ℂ) * (δ (h : G) : ℂ)) * e2 (f.1 g) from hf,
            map_mul, Units.val_mul, mul_inv]
          have hinv : (δ (h : G) : ℂ)⁻¹ * (δ (h : G) : ℂ) = 1 :=
            inv_mul_cancel₀ (δ (h : G)).ne_zero
          calc (δ (h : G) : ℂ)⁻¹ * (δ g : ℂ)⁻¹ * ((χ h : ℂ) * (δ (h : G) : ℂ) * e2 (f.1 g))
              = ((δ (h : G) : ℂ)⁻¹ * (δ (h : G) : ℂ)) * ((χ h : ℂ) * ((δ g : ℂ)⁻¹ * e2 (f.1 g))) := by
                ring
            _ = (χ h : ℂ) * ((δ g : ℂ)⁻¹ * e2 (f.1 g)) := by rw [hinv, one_mul]⟩
      invFun := fun F =>
        ⟨fun g => e2.symm ((δ g : ℂ) * e1 (F.1 g)), fun h g => by
          have hF := F.2 h g
          change (δ ((h : G) * g) : ℂ) * e1 (F.1 ((h : G) * g)) =
            ((χ h : ℂ) * (δ (h : G) : ℂ)) * ((δ g : ℂ) * e1 (F.1 g))
          rw [show e1 (F.1 ((h : G) * g)) = (χ h : ℂ) * e1 (F.1 g) from hF,
            map_mul, Units.val_mul]
          ring⟩
      map_add' := fun f₁ f₂ => Subtype.ext (funext fun g => by
        change (δ g : ℂ)⁻¹ * (e2 (f₁.1 g) + e2 (f₂.1 g)) =
          (δ g : ℂ)⁻¹ * e2 (f₁.1 g) + (δ g : ℂ)⁻¹ * e2 (f₂.1 g)
        ring)
      map_smul' := fun c f => Subtype.ext (funext fun g => by
        change (δ g : ℂ)⁻¹ * (c * e2 (f.1 g)) = c * ((δ g : ℂ)⁻¹ * e2 (f.1 g))
        ring)
      left_inv := fun f => Subtype.ext (funext fun g => by
        change (δ g : ℂ) * ((δ g : ℂ)⁻¹ * e2 (f.1 g)) = e2 (f.1 g)
        rw [← mul_assoc, mul_inv_cancel₀ (δ g).ne_zero, one_mul])
      right_inv := fun F => Subtype.ext (funext fun g => by
        change (δ g : ℂ)⁻¹ * ((δ g : ℂ) * e1 (F.1 g)) = e1 (F.1 g)
        rw [← mul_assoc, inv_mul_cancel₀ (δ g).ne_zero, one_mul]) }
  let eLin : (indSubgroupFDRep H (oneDimFDRep (χ * δ.comp H.subtype)) : Type) ≃ₗ[ℂ]
      (tensorFDRep (indSubgroupFDRep H (oneDimFDRep χ)) (oneDimFDRep δ) : Type) :=
    eBase.trans ((TensorProduct.rid ℂ _).symm.trans (TensorProduct.congr (LinearEquiv.refl ℂ _) eδ.symm))
  refine mkFDRepIso eLin (fun x f => ?_)
  change TensorProduct.tmul ℂ (eBase ((indSubgroupFDRep H _).ρ x f)) (eδ.symm 1) =
    TensorProduct.tmul ℂ ((indSubgroupFDRep H (oneDimFDRep χ)).ρ x (eBase f))
      (eδ.symm ((δ x : ℂ) * 1))
  have hshift : (indSubgroupFDRep H (oneDimFDRep χ)).ρ x (eBase f) =
      (δ x : ℂ)⁻¹ • eBase ((indSubgroupFDRep H _).ρ x f) := by
    apply Subtype.ext; funext g
    change (δ (g * x) : ℂ)⁻¹ * e2 (f.1 (g * x)) = (δ x : ℂ)⁻¹ * ((δ g : ℂ)⁻¹ * e2 (f.1 (g * x)))
    rw [map_mul, Units.val_mul, mul_inv]
    ring
  have h1 : eδ.symm ((δ x : ℂ) * 1) = (δ x : ℂ) • eδ.symm 1 := rfl
  rw [hshift, h1, TensorProduct.smul_tmul, smul_smul, inv_mul_cancel₀ (δ x).ne_zero, one_smul]

/-- **Corollary B (Theorem 2.6(ii) `C = M` Global Induced-Twist `L`-Equality):**
`L(Ind_H^G (χ · δ|_H)) = L(Ind_H^G χ)` from placewise inverse-shift
`HasTwistedAut (D.localV v) (δ⁻¹.comp (D.toG v))`! -/
theorem lFun_ind_twist_eq_of_eulerProduct {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (L : FDRep ℂ G → (ℂ → ℂ))
    (hL_ana : ∀ ρ, AnalyticOnNhd ℂ (L ρ) Set.univ)
    (hL_euler : HasEulerProduct D L)
    (H : Subgroup G) (χ : H →* ℂˣ) (δ : G →* ℂˣ)
    (htw : ∀ v : D.Place, HasTwistedAut (D.localV v) (δ⁻¹.comp (D.toG v))) :
    L (indSubgroupFDRep H (oneDimFDRep (χ * δ.comp H.subtype))) =
      L (indSubgroupFDRep H (oneDimFDRep χ)) := by
  rw [lFun_iso_of_eulerProduct D L hL_ana hL_euler ⟨indOneDimMulResIsoTensor H χ δ⟩]
  exact lFun_tensor_oneDim_eq_of_eulerProduct D L hL_ana hL_euler
    (indSubgroupFDRep H (oneDimFDRep χ)) δ htw

end BSDArtinCMRM
