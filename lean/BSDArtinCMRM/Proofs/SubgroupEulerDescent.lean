-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.SubgroupEulerDefs
public import BSDArtinCMRM.Proofs.RepTheoryCore
public import BSDArtinCMRM.Proofs.LocalArtinInduction
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open CategoryTheory
open scoped BigOperators TensorProduct Classical

/-! ### Main Interface Reduction 2 (`SubgroupEulerDescent.lean`): Mackey-Inertia Subgroup Euler Descent

Proves from pure Mathlib (building on `SubgroupEulerDefs.lean` and `LocalArtinInduction.lean`):
1. **`localEulerFactor_indSubgroup_eq_prod`**: for ANY finite group `G`, subgroup `H ≤ G`,
   `D : LocalEulerData G`, place `v : D.Place`, representation `τ : FDRep ℂ H`, and `s : ℂ`:
   `localEulerFactor D v (indSubgroupFDRep H τ) s = ∏ w : PlaceFiber D H v, localEulerFactor (restrictEulerData D H) ⟨v, w⟩ τ s`.
2. **`global_lFun_indSubgroup_eq_single`** (character-only / single-`τ` friendly)
   & **`global_lFun_indSubgroup_eq_of_restrictEulerData`**: global Artin induction equality
   `L_G (indSubgroupFDRep H τ) = L_H τ` on all of `ℂ`.
-/

private lemma rep_comp {G : Type} [Group G] (V : FDRep ℂ G) (g₁ g₂ : G) :
    V.ρ g₁ ∘ₗ V.ρ g₂ = V.ρ (g₁ * g₂) :=
  (map_mul V.ρ g₁ g₂).symm

private lemma tensorMap_comp_apply {A B C D E F : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (f₁ : B →ₗ[ℂ] C) (f₂ : A →ₗ[ℂ] B) (g₁ : E →ₗ[ℂ] F) (g₂ : D →ₗ[ℂ] E) (x : A ⊗[ℂ] D) :
    TensorProduct.map f₁ g₁ (TensorProduct.map f₂ g₂ x) =
      TensorProduct.map (f₁ ∘ₗ f₂) (g₁ ∘ₗ g₂) x := by
  change (TensorProduct.map f₁ g₁ ∘ₗ TensorProduct.map f₂ g₂) x = _
  rw [← TensorProduct.map_comp]

private def dualUnwrap {G : Type} [Group G] (V : FDRep ℂ G) : dualFDRep V ≃ₗ[ℂ] Module.Dual ℂ V :=
  LinearEquiv.refl ℂ (Module.Dual ℂ V)

private noncomputable def upTensorUnwrap {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (p : (restrictEulerData D H).Place) (τ : FDRep ℂ H) :
    TensorProduct ℂ ((restrictEulerData D H).localV p)
        (dualFDRep (resFDRep ((restrictEulerData D H).toG p) τ)) ≃ₗ[ℂ]
      TensorProduct ℂ (D.localV p.1) (dualFDRep τ) :=
  LinearEquiv.refl ℂ (TensorProduct ℂ (D.localV p.1) (dualFDRep τ))

/-! ### Part 1: Explicit Dual-Induction Equivalence `(Ind_H^G τ)^∨ ≃ Ind_H^G (τ^∨)` -/

private noncomputable def indDelta {G : Type} [Group G] (H : Subgroup G) (τ : FDRep ℂ H)
    (x₀ : G) (u : τ) : indSubmodule H τ :=
  ⟨fun x => if h : x * x₀⁻¹ ∈ H then τ.ρ ⟨x * x₀⁻¹, h⟩ u else 0, fun h x => by
    have hiff : (h : G) * x * x₀⁻¹ ∈ H ↔ x * x₀⁻¹ ∈ H := by
      rw [mul_assoc]; exact H.mul_mem_cancel_left h.2
    by_cases hx : x * x₀⁻¹ ∈ H
    · have h1 : (h : G) * x * x₀⁻¹ ∈ H := hiff.mpr hx
      simp only [h1, hx, ↓reduceDIte]
      have hmul : (⟨(h : G) * x * x₀⁻¹, h1⟩ : H) = h * ⟨x * x₀⁻¹, hx⟩ := Subtype.ext (by simp [mul_assoc])
      rw [hmul, map_mul]; rfl
    · have h1 : ¬((h : G) * x * x₀⁻¹ ∈ H) := fun hc => hx (hiff.mp hc)
      simp only [h1, hx, ↓reduceDIte, map_zero]⟩

private lemma exists_dualIndSubgroupEquiv {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (τ : FDRep ℂ H) :
    ∃ e : Module.Dual ℂ (indSubmodule H τ) ≃ₗ[ℂ] indSubmodule H (dualFDRep τ),
      ∀ (g : G) (Λ : Module.Dual ℂ (indSubmodule H τ)),
        e (dualUnwrap (indSubgroupFDRep H τ)
          ((dualFDRep (indSubgroupFDRep H τ)).ρ g ((dualUnwrap (indSubgroupFDRep H τ)).symm Λ))) =
        (indSubgroupFDRep H (dualFDRep τ)).ρ g (e Λ) := by
  have hH_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let toFun : Module.Dual ℂ (indSubmodule H τ) → indSubmodule H (dualFDRep τ) := fun Λ =>
    ⟨fun x => (dualUnwrap τ).symm
      { toFun := fun u => (Fintype.card H : ℂ)⁻¹ * Λ (indDelta H τ x u)
        map_add' := fun u₁ u₂ => by
          have hadd : indDelta H τ x (u₁ + u₂) = indDelta H τ x u₁ + indDelta H τ x u₂ := by
            ext y; dsimp [indDelta]; split_ifs <;> simp [map_add]
          rw [hadd, map_add, mul_add]
        map_smul' := fun c u => by
          have hsm : indDelta H τ x (c • u) = c • indDelta H τ x u := by
            ext y; dsimp [indDelta]; split_ifs <;> simp [map_smul]
          rw [hsm, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]; ring },
      fun h x => by
        apply (dualUnwrap τ).injective; apply LinearMap.ext; intro u
        change (Fintype.card H : ℂ)⁻¹ * Λ (indDelta H τ ((h : G) * x) u) =
          (Fintype.card H : ℂ)⁻¹ * Λ (indDelta H τ x (τ.ρ h⁻¹ u))
        congr 2; ext y; dsimp only [indDelta]
        have hiff : y * ((h : G) * x)⁻¹ ∈ H ↔ y * x⁻¹ ∈ H := by
          rw [mul_inv_rev, ← mul_assoc]; exact H.mul_mem_cancel_right (H.inv_mem h.2)
        by_cases hy : y * x⁻¹ ∈ H
        · have hy' : y * ((h : G) * x)⁻¹ ∈ H := hiff.mpr hy
          simp only [hy', hy, ↓reduceDIte]
          have hmul : (⟨y * ((h : G) * x)⁻¹, hy'⟩ : H) = ⟨y * x⁻¹, hy⟩ * h⁻¹ := Subtype.ext (by simp [mul_assoc])
          rw [hmul, map_mul]; rfl
        · have hy' : ¬(y * ((h : G) * x)⁻¹ ∈ H) := fun hc => hy (hiff.mp hc)
          simp only [hy', hy, ↓reduceDIte]⟩
  let invFun : indSubmodule H (dualFDRep τ) → Module.Dual ℂ (indSubmodule H τ) := fun α =>
    { toFun := fun f => ∑ x : G, dualUnwrap τ (α.1 x) (f.1 x)
      map_add' := fun f₁ f₂ => by
        simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [SetLike.val_smul, Pi.smul_apply, map_smul, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum] }
  have hsum_delta : ∀ f : indSubmodule H τ,
      ∑ x : G, indDelta H τ x (f.1 x) = (Fintype.card H : ℂ) • f := by
    intro f; ext y
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply]
    have hterm : ∀ x : G, (indDelta H τ x (f.1 x)).1 y = if y * x⁻¹ ∈ H then f.1 y else 0 := by
      intro x; dsimp only [indDelta]
      by_cases hx : y * x⁻¹ ∈ H
      · simp only [hx, ↓reduceDIte, ↓reduceIte]
        simpa [mul_assoc] using (f.2 ⟨y * x⁻¹, hx⟩ x).symm
      · simp [hx]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hcard : (Finset.univ.filter (fun x : G => y * x⁻¹ ∈ H)).card = Fintype.card H :=
      Finset.card_bij (fun x hx => (⟨y * x⁻¹, (Finset.mem_filter.mp hx).2⟩ : H))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => inv_injective (mul_left_cancel (congrArg Subtype.val heq)))
        (fun h _ => ⟨(h : G)⁻¹ * y, by simp [Finset.mem_filter, h.2], Subtype.ext (by simp)⟩)
    rw [hcard, ← Nat.cast_smul_eq_nsmul ℂ]
  refine ⟨
    { toFun := toFun
      invFun := invFun
      map_add' := fun Λ₁ Λ₂ => by
        ext x; apply (dualUnwrap τ).injective; apply LinearMap.ext; intro u
        change (Fintype.card H : ℂ)⁻¹ * (Λ₁ + Λ₂) (indDelta H τ x u) =
          (Fintype.card H : ℂ)⁻¹ * Λ₁ (indDelta H τ x u) +
            (Fintype.card H : ℂ)⁻¹ * Λ₂ (indDelta H τ x u)
        simp [mul_add]
      map_smul' := fun c Λ => by
        ext x; apply (dualUnwrap τ).injective; apply LinearMap.ext; intro u
        change (Fintype.card H : ℂ)⁻¹ * (c • Λ) (indDelta H τ x u) =
          c * ((Fintype.card H : ℂ)⁻¹ * Λ (indDelta H τ x u))
        simp [LinearMap.smul_apply, smul_eq_mul]; ring
      left_inv := fun Λ => by
        apply LinearMap.ext; intro f
        have h1 : invFun (toFun Λ) f = (Fintype.card H : ℂ)⁻¹ * Λ (∑ x : G, indDelta H τ x (f.1 x)) := by
          simp only [invFun, toFun, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
            map_sum, Finset.mul_sum]
        rw [h1, hsum_delta, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hH_ne]
      right_inv := fun α => by
        ext x₀; apply (dualUnwrap τ).injective; apply LinearMap.ext; intro u
        change (Fintype.card H : ℂ)⁻¹ *
          (∑ x : G, dualUnwrap τ (α.1 x) ((indDelta H τ x₀ u).1 x)) = dualUnwrap τ (α.1 x₀) u
        have hterm : ∀ x : G, dualUnwrap τ (α.1 x) ((indDelta H τ x₀ u).1 x) =
            if x * x₀⁻¹ ∈ H then dualUnwrap τ (α.1 x₀) u else 0 := by
          intro x; dsimp only [indDelta]
          by_cases hx : x * x₀⁻¹ ∈ H
          · simp only [hx, ↓reduceDIte, ↓reduceIte]
            have hα := α.2 ⟨x * x₀⁻¹, hx⟩ x₀
            have hx_eq : (⟨x * x₀⁻¹, hx⟩ : H).1 * x₀ = x := by simp
            rw [hx_eq] at hα; rw [hα]
            change dualUnwrap τ (α.1 x₀) (τ.ρ ⟨x * x₀⁻¹, hx⟩⁻¹ (τ.ρ ⟨x * x₀⁻¹, hx⟩ u)) = _
            have hinv : τ.ρ ⟨x * x₀⁻¹, hx⟩⁻¹ (τ.ρ ⟨x * x₀⁻¹, hx⟩ u) = u := by
              rw [← LinearMap.comp_apply, rep_comp, inv_mul_cancel, map_one]; rfl
            rw [hinv]
          · simp [hx]
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun x : G => x * x₀⁻¹ ∈ H)).card = Fintype.card H :=
          Finset.card_bij (fun x hx => (⟨x * x₀⁻¹, (Finset.mem_filter.mp hx).2⟩ : H))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ heq => mul_right_cancel (congrArg Subtype.val heq))
            (fun h _ => ⟨(h : G) * x₀, by simp [Finset.mem_filter, mul_assoc, h.2],
              Subtype.ext (by simp [mul_assoc])⟩)
        rw [hcard, inv_mul_cancel_left₀ hH_ne] },
    fun g Λ => by
      ext x; apply (dualUnwrap τ).injective; apply LinearMap.ext; intro u
      change (Fintype.card H : ℂ)⁻¹ * Λ ((indSubgroupFDRep H τ).ρ g⁻¹ (indDelta H τ x u)) =
        (Fintype.card H : ℂ)⁻¹ * Λ (indDelta H τ (x * g) u)
      congr 2; ext y
      change (if h : y * g⁻¹ * x⁻¹ ∈ H then τ.ρ ⟨y * g⁻¹ * x⁻¹, h⟩ u else 0) =
        (if h : y * (x * g)⁻¹ ∈ H then τ.ρ ⟨y * (x * g)⁻¹, h⟩ u else 0)
      have hmul : y * g⁻¹ * x⁻¹ = y * (x * g)⁻¹ := by simp [mul_assoc]
      simp only [hmul]⟩

/-! ### Part 2: Section Space & Intertwining from `localInvSpace` -/

private def localSectionSub {G : Type} [Group G] (D : LocalEulerData G)
    (H : Subgroup G) (v : D.Place) (τ : FDRep ℂ H) :
    Submodule ℂ (G → TensorProduct ℂ (D.localV v) (dualFDRep τ)) where
  carrier :=
    { F | (∀ (h : H) (x : G), F ((h : G) * x) =
            TensorProduct.map LinearMap.id ((dualFDRep τ).ρ h) (F x)) ∧
          (∀ (k : D.inertia v) (x : G),
            TensorProduct.map ((D.localV v).ρ (k : D.Decomp v)) LinearMap.id
              (F (x * D.toG v (k : D.Decomp v))) = F x) }
  add_mem' {F₁ F₂} h₁ h₂ :=
    ⟨fun h x => by simp [h₁.1 h x, h₂.1 h x, map_add],
     fun k x => by simp [h₁.2 k x, h₂.2 k x, map_add]⟩
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  smul_mem' c {F} hF :=
    ⟨fun h x => by simp [hF.1 h x, map_smul],
     fun k x => by simp [hF.2 k x, map_smul]⟩

private noncomputable def localSectionFrob {G : Type} [Group G] (D : LocalEulerData G)
    (H : Subgroup G) (v : D.Place) (τ : FDRep ℂ H) :
    Module.End ℂ (localSectionSub D H v τ) where
  toFun F :=
    ⟨fun x => TensorProduct.map ((D.localV v).ρ (D.frob v)) LinearMap.id
        (F.1 (x * D.toG v (D.frob v))),
      ⟨fun h x => by
        dsimp only
        rw [mul_assoc, F.2.1 h (x * D.toG v (D.frob v)),
          tensorMap_comp_apply, tensorMap_comp_apply,
          LinearMap.comp_id, LinearMap.id_comp, LinearMap.id_comp, LinearMap.comp_id],
       fun k x => by
        dsimp only
        let k' : D.inertia v := ⟨(D.frob v)⁻¹ * k.1 * D.frob v, by
          simpa [mul_assoc] using (D.instNormalI v).conj_mem k.1 k.2 (D.frob v)⁻¹⟩
        have harg : x * D.toG v k.1 * D.toG v (D.frob v) =
            x * D.toG v (D.frob v) * D.toG v k'.1 := by simp [k', map_mul, mul_assoc]
        have hact : (D.localV v).ρ k.1 ∘ₗ (D.localV v).ρ (D.frob v) =
            (D.localV v).ρ (D.frob v) ∘ₗ (D.localV v).ρ k'.1 := by
          rw [rep_comp, rep_comp]; congr 1; simp [k', mul_assoc]
        rw [harg, tensorMap_comp_apply, hact, ← tensorMap_comp_apply]
        exact congrArg (TensorProduct.map ((D.localV v).ρ (D.frob v)) LinearMap.id)
          (F.2.2 k' (x * D.toG v (D.frob v)))⟩⟩
  map_add' F₁ F₂ := Subtype.ext <| funext fun x => map_add _ _ _
  map_smul' c F := Subtype.ext <| funext fun x => by
    simp only [SetLike.val_smul, Pi.smul_apply, map_smul, RingHom.id_apply]

private lemma exists_localInvToSectionEquiv {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (τ : FDRep ℂ H) :
    ∃ e : localInvSpace D v (indSubgroupFDRep H τ) ≃ₗ[ℂ] localSectionSub D H v τ,
      ∀ x, e (localFrobEndo D v (indSubgroupFDRep H τ) x) = localSectionFrob D H v τ (e x) := by
  obtain ⟨eDual, heDual_eq⟩ := exists_dualIndSubgroupEquiv H τ
  let bV := Module.finBasis ℂ (D.localV v)
  let unwrapT :
      TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) (indSubgroupFDRep H τ))) ≃ₗ[ℂ]
        TensorProduct ℂ (D.localV v) (Module.Dual ℂ (indSubmodule H τ)) :=
    LinearEquiv.refl ℂ (TensorProduct ℂ (D.localV v) (Module.Dual ℂ (indSubmodule H τ)))
  let evalAt : G → Module.Dual ℂ (indSubmodule H τ) →ₗ[ℂ] dualFDRep τ := fun x =>
    { toFun := fun Λ => (eDual Λ).1 x
      map_add' := fun Λ₁ Λ₂ => congrArg (fun a => a.1 x) (map_add eDual Λ₁ Λ₂)
      map_smul' := fun c Λ => congrArg (fun a => a.1 x) (map_smul eDual c Λ) }
  let toSec :
      TensorProduct ℂ (D.localV v) (Module.Dual ℂ (indSubmodule H τ)) →ₗ[ℂ]
        (G → TensorProduct ℂ (D.localV v) (dualFDRep τ)) :=
    LinearMap.pi fun x => TensorProduct.map LinearMap.id (evalAt x)
  let coordMap : Fin (Module.finrank ℂ (D.localV v)) →
      TensorProduct ℂ (D.localV v) (dualFDRep τ) →ₗ[ℂ] dualFDRep τ := fun i =>
    TensorProduct.lift
      { toFun := fun u => (bV.repr u i) • LinearMap.id
        map_add' := fun u₁ u₂ => by ext a; simp [map_add, add_smul]
        map_smul' := fun c u => by ext a; simp [map_smul, mul_smul] }
  have hcoord_tmul : ∀ i (u : D.localV v) (a : dualFDRep τ),
      coordMap i (u ⊗ₜ[ℂ] a) = (bV.repr u i) • a := fun _ _ _ => by simp [coordMap]
  have hcoord_Hmap : ∀ i (h : H) (t : TensorProduct ℂ (D.localV v) (dualFDRep τ)),
      coordMap i (TensorProduct.map LinearMap.id ((dualFDRep τ).ρ h) t) =
        (dualFDRep τ).ρ h (coordMap i t) := by
    intro i h t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul u a =>
      change coordMap i (u ⊗ₜ[ℂ] ((dualFDRep τ).ρ h a)) = (dualFDRep τ).ρ h (coordMap i (u ⊗ₜ[ℂ] a))
      rw [hcoord_tmul, hcoord_tmul, map_smul]
  have hrecon : ∀ t : TensorProduct ℂ (D.localV v) (dualFDRep τ),
      (∑ i : Fin (Module.finrank ℂ (D.localV v)), bV i ⊗ₜ[ℂ] coordMap i t) = t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, h₁, h₂]
    | tmul u a =>
      simp only [hcoord_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        ← TensorProduct.sum_tmul, bV.sum_repr u]
  have htoSec_d : ∀ (d : D.Decomp v)
      (t : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) (indSubgroupFDRep H τ))))
      (x : G),
      toSec (unwrapT (TensorProduct.map ((D.localV v).ρ d)
          ((dualFDRep (resFDRep (D.toG v) (indSubgroupFDRep H τ))).ρ d) t)) x =
        TensorProduct.map ((D.localV v).ρ d) LinearMap.id (toSec (unwrapT t) (x * D.toG v d)) := by
    intro d t x
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add, Pi.add_apply, h₁, h₂]
    | tmul u Λ =>
      let Λ' : Module.Dual ℂ (indSubmodule H τ) := Λ
      have heq : (eDual (dualUnwrap (indSubgroupFDRep H τ)
          ((dualFDRep (indSubgroupFDRep H τ)).ρ (D.toG v d)
            ((dualUnwrap (indSubgroupFDRep H τ)).symm Λ')))).1 x = (eDual Λ').1 (x * D.toG v d) :=
        congrArg (fun a => a.1 x) (heDual_eq (D.toG v d) Λ')
      rw [TensorProduct.map_tmul]
      let Λ_d : Module.Dual ℂ (indSubmodule H τ) :=
        (dualFDRep (resFDRep (D.toG v) (indSubgroupFDRep H τ))).ρ d Λ
      have h1 : toSec (unwrapT (((D.localV v).ρ d u) ⊗ₜ[ℂ]
            ((dualFDRep (resFDRep (D.toG v) (indSubgroupFDRep H τ))).ρ d Λ))) x =
          ((D.localV v).ρ d u) ⊗ₜ[ℂ] (eDual Λ_d).1 x :=
        TensorProduct.map_tmul (LinearMap.id : D.localV v →ₗ[ℂ] D.localV v) (evalAt x)
          ((D.localV v).ρ d u) Λ_d
      have h2 : TensorProduct.map ((D.localV v).ρ d) LinearMap.id
            (toSec (unwrapT (u ⊗ₜ[ℂ] Λ)) (x * D.toG v d)) =
          ((D.localV v).ρ d u) ⊗ₜ[ℂ] (eDual Λ').1 (x * D.toG v d) := by
        have h2a : toSec (unwrapT (u ⊗ₜ[ℂ] Λ)) (x * D.toG v d) = u ⊗ₜ[ℂ] (eDual Λ').1 (x * D.toG v d) :=
          TensorProduct.map_tmul (LinearMap.id : D.localV v →ₗ[ℂ] D.localV v)
            (evalAt (x * D.toG v d)) u Λ'
        rw [h2a, TensorProduct.map_tmul]; rfl
      have hΛd : Λ_d = dualUnwrap (indSubgroupFDRep H τ)
          ((dualFDRep (indSubgroupFDRep H τ)).ρ (D.toG v d)
            ((dualUnwrap (indSubgroupFDRep H τ)).symm Λ')) := by
        apply LinearMap.ext; intro f
        change Λ' ((indSubgroupFDRep H τ).ρ (D.toG v d⁻¹) f) =
          Λ' ((indSubgroupFDRep H τ).ρ (D.toG v d)⁻¹ f)
        rw [map_inv]
      rw [h1, h2, hΛd]
      exact congrArg (fun w => ((D.localV v).ρ d u) ⊗ₜ[ℂ] w) heq
  have htoSec_H : ∀ (t : TensorProduct ℂ (D.localV v) (Module.Dual ℂ (indSubmodule H τ)))
      (h : H) (x : G),
      toSec t ((h : G) * x) = TensorProduct.map LinearMap.id ((dualFDRep τ).ρ h) (toSec t x) := by
    intro t h x
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, Pi.add_apply, h₁, h₂]
    | tmul u Λ =>
      change u ⊗ₜ[ℂ] (eDual Λ).1 ((h : G) * x) = u ⊗ₜ[ℂ] ((dualFDRep τ).ρ h ((eDual Λ).1 x))
      rw [(eDual Λ).2 h x]
  let invSec : localSectionSub D H v τ →
      TensorProduct ℂ (D.localV v) (Module.Dual ℂ (indSubmodule H τ)) := fun F =>
    ∑ i : Fin (Module.finrank ℂ (D.localV v)),
      bV i ⊗ₜ[ℂ] eDual.symm ⟨fun x => coordMap i (F.1 x), fun h x => by
        dsimp only; rw [F.2.1 h x, hcoord_Hmap]⟩
  have htoSec_inv : ∀ F : localSectionSub D H v τ, toSec (invSec F) = F.1 := by
    intro F; ext x
    have hsum : toSec (invSec F) x =
        ∑ i : Fin (Module.finrank ℂ (D.localV v)), bV i ⊗ₜ[ℂ] coordMap i (F.1 x) := by
      simp only [invSec, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change bV i ⊗ₜ[ℂ] (eDual (eDual.symm _)).1 x = _
      rw [LinearEquiv.apply_symm_apply]
    exact hsum.trans (hrecon (F.1 x))
  have hinv_toSec : ∀ t : TensorProduct ℂ (D.localV v) (Module.Dual ℂ (indSubmodule H τ)),
      (∑ i : Fin (Module.finrank ℂ (D.localV v)),
        bV i ⊗ₜ[ℂ] eDual.symm ⟨fun x => coordMap i (toSec t x), fun h x => by
          dsimp only; rw [htoSec_H t h x, hcoord_Hmap]⟩) = t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      have hstep : ∀ i,
          eDual.symm ⟨fun x => coordMap i (toSec (t₁ + t₂) x), fun h x => by
            dsimp only; rw [htoSec_H (t₁ + t₂) h x, hcoord_Hmap]⟩ =
          eDual.symm ⟨fun x => coordMap i (toSec t₁ x), fun h x => by
            dsimp only; rw [htoSec_H t₁ h x, hcoord_Hmap]⟩ +
          eDual.symm ⟨fun x => coordMap i (toSec t₂ x), fun h x => by
            dsimp only; rw [htoSec_H t₂ h x, hcoord_Hmap]⟩ := by
        intro i; rw [← map_add]; congr 1; ext x; simp [map_add]
      simp_rw [hstep, TensorProduct.tmul_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) h₁ h₂
    | tmul u Λ =>
      have hstep : ∀ i,
          eDual.symm ⟨fun x => coordMap i (toSec (u ⊗ₜ[ℂ] Λ) x), fun h x => by
            dsimp only; rw [htoSec_H (u ⊗ₜ[ℂ] Λ) h x, hcoord_Hmap]⟩ = (bV.repr u i) • Λ := by
        intro i
        have heq : (⟨fun x => coordMap i (toSec (u ⊗ₜ[ℂ] Λ) x), fun h x => by
              dsimp only; rw [htoSec_H (u ⊗ₜ[ℂ] Λ) h x, hcoord_Hmap]⟩ : indSubmodule H (dualFDRep τ)) =
            (bV.repr u i) • eDual Λ := by ext x; exact hcoord_tmul i u ((eDual Λ).1 x)
        rw [heq, map_smul, LinearEquiv.symm_apply_apply]
      simp_rw [hstep, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        ← TensorProduct.sum_tmul, bV.sum_repr u]
  have htoSec_inj : Function.Injective toSec := by
    intro t₁ t₂ heq
    rw [← hinv_toSec t₁, ← hinv_toSec t₂]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply congrArg eDual.symm
    apply Subtype.ext
    funext x
    exact congrArg (coordMap i) (congrFun heq x)
  refine ⟨
    { toFun := fun x => ⟨toSec (unwrapT x.1), ⟨htoSec_H (unwrapT x.1), fun k g => by
        rw [← htoSec_d k.1 x.1 g]; exact congrArg (fun z => toSec (unwrapT z) g) (x.2 k)⟩⟩
      invFun := fun F => ⟨unwrapT.symm (invSec F), fun k => by
        apply unwrapT.injective; apply htoSec_inj; ext g
        have h1 := htoSec_d k.1 (unwrapT.symm (invSec F)) g
        rw [LinearEquiv.apply_symm_apply, htoSec_inv F, F.2.2 k g] at h1
        have h2 : toSec (unwrapT (unwrapT.symm (invSec F))) g = F.1 g := by
          rw [LinearEquiv.apply_symm_apply, htoSec_inv F]
        exact h1.trans h2.symm⟩
      map_add' := fun x₁ x₂ => Subtype.ext (by simp [map_add])
      map_smul' := fun c x => Subtype.ext (by simp [map_smul])
      left_inv := fun x => Subtype.ext <| by
        apply unwrapT.injective
        rw [LinearEquiv.apply_symm_apply]
        exact hinv_toSec (unwrapT x.1)
      right_inv := fun F => Subtype.ext <| by
        change toSec (unwrapT (unwrapT.symm (invSec F))) = F.1
        rw [LinearEquiv.apply_symm_apply]
        exact htoSec_inv F },
    fun x => Subtype.ext <| funext fun g => htoSec_d (D.frob v) x.1 g⟩

/-! ### Part 3: Orbit Decomposition Helpers & Cycle-Block Intertwining -/

private lemma cycle_decomp {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (x : G) :
    let w : PlaceFiber D H v := Quotient.mk (frobCycleSetoid D H v)
      (Quotient.mk (inertDoubleCosetSetoid D H v) x)
    ∃ (r : Fin (fiberDeg D H v w)) (h : H) (k : D.inertia v),
      x = (h : G) * (fiberRepG D H v w * D.toG v (D.frob v ^ r.1)) * D.toG v k.1 := by
  intro w
  obtain ⟨n, hn⟩ := Quotient.exact (Quotient.out_eq w)
  set f : ℕ := fiberDeg D H v w
  have hf_pos : 0 < f := NeZero.pos f
  have hf_ne : (f : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hf_pos)
  have hfix : (frobCosetPerm D H v ^ f) (Quotient.out w) = Quotient.out w :=
    (Nat.find_spec (exists_pos_frob_return D H v (Quotient.out w))).2
  have hfix_z : ∀ q : ℤ, (frobCosetPerm D H v ^ ((f : ℤ) * q)) (Quotient.out w) = Quotient.out w := by
    intro q; rw [zpow_mul, zpow_natCast]
    induction q using Int.induction_on with
    | zero => simp
    | succ m ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix]; exact ih
    | pred m ih =>
      rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
      have hinv : (frobCosetPerm D H v ^ f)⁻¹ (Quotient.out w) = Quotient.out w := by
        apply (frobCosetPerm D H v ^ f).injective; simp [hfix]
      rw [hinv]; exact ih
  have hdiv : n = (f : ℤ) * (n / (f : ℤ)) + n % (f : ℤ) := (Int.mul_ediv_add_emod n f).symm
  have hrem_nn : 0 ≤ n % (f : ℤ) := Int.emod_nonneg n hf_ne
  have hdiv' : n = ((n % (f : ℤ)).toNat : ℤ) + (f : ℤ) * (n / (f : ℤ)) := by
    rw [Int.toNat_of_nonneg hrem_nn]; linarith
  have hzpow_mod : (frobCosetPerm D H v ^ n) (Quotient.out w) =
      (frobCosetPerm D H v ^ ((n % (f : ℤ)).toNat)) (Quotient.out w) := by
    conv_lhs => rw [hdiv']
    rw [zpow_add, Equiv.Perm.mul_apply, hfix_z, zpow_natCast]
  have hr_lt : (n % (f : ℤ)).toNat < f := by
    have hlt := Int.emod_lt_of_pos n (by exact_mod_cast hf_pos : (0 : ℤ) < f); omega
  let r : Fin f := ⟨(n % (f : ℤ)).toNat, hr_lt⟩
  rw [hzpow_mod] at hn
  have hout : Quotient.mk (inertDoubleCosetSetoid D H v) (fiberRepG D H v w) = Quotient.out w :=
    Quotient.out_eq (Quotient.out w)
  rw [← hout, frobCosetPerm_pow_mk] at hn
  obtain ⟨h, k, hx⟩ := Quotient.exact hn
  exact ⟨r, h, k, hx⟩

private lemma cycle_unique_r {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place)
    (w : PlaceFiber D H v) (r₁ r₂ : Fin (fiberDeg D H v w))
    (h : H) (k : D.inertia v)
    (heq : fiberRepG D H v w * D.toG v (D.frob v ^ r₂.1) =
      (h : G) * (fiberRepG D H v w * D.toG v (D.frob v ^ r₁.1)) * D.toG v k.1) :
    r₁ = r₂ := by
  have hcos : (frobCosetPerm D H v ^ r₁.1) (Quotient.out w) =
      (frobCosetPerm D H v ^ r₂.1) (Quotient.out w) := by
    have hout : Quotient.mk (inertDoubleCosetSetoid D H v) (fiberRepG D H v w) = Quotient.out w :=
      Quotient.out_eq (Quotient.out w)
    rw [← hout, frobCosetPerm_pow_mk, frobCosetPerm_pow_mk]
    exact Quotient.sound (s := inertDoubleCosetSetoid D H v) ⟨h, k, heq⟩
  by_contra hne
  have hcontra : ∀ a b : Fin (fiberDeg D H v w), a.1 < b.1 →
      (frobCosetPerm D H v ^ a.1) (Quotient.out w) = (frobCosetPerm D H v ^ b.1) (Quotient.out w) →
      False := by
    intro a b hab heq_ab
    have hfix_diff : (frobCosetPerm D H v ^ (b.1 - a.1)) (Quotient.out w) = Quotient.out w := by
      apply (frobCosetPerm D H v ^ a.1).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hab), heq_ab]
    have hlt_find : b.1 - a.1 < Nat.find (exists_pos_frob_return D H v (Quotient.out w)) := by
      change b.1 - a.1 < fiberDeg D H v w; omega
    exact Nat.find_min (exists_pos_frob_return D H v (Quotient.out w)) hlt_find
      ⟨Nat.sub_pos_of_lt hab, hfix_diff⟩
  rcases Nat.lt_or_gt_of_ne (fun hc => hne (Fin.ext hc)) with h1 | h2
  · exact hcontra r₁ r₂ h1 hcos
  · exact hcontra r₂ r₁ h2 hcos.symm

private lemma upTensorUnwrap_act {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (p : (restrictEulerData D H).Place) (τ : FDRep ℂ H)
    (d : (restrictEulerData D H).Decomp p)
    (u : TensorProduct ℂ ((restrictEulerData D H).localV p)
      (dualFDRep (resFDRep ((restrictEulerData D H).toG p) τ))) :
    upTensorUnwrap D H p τ
        (TensorProduct.map (((restrictEulerData D H).localV p).ρ d)
          ((dualFDRep (resFDRep ((restrictEulerData D H).toG p) τ)).ρ d) u) =
      TensorProduct.map ((D.localV p.1).ρ d.1) ((dualFDRep τ).ρ (fiberToH D H p.1 p.2 d))
        (upTensorUnwrap D H p τ u) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    let x' : D.localV p.1 := x
    let y' : dualFDRep τ := y
    have hact_y :
        (((dualFDRep (resFDRep ((restrictEulerData D H).toG p) τ)).ρ d y : Module.Dual ℂ τ) :
          dualFDRep τ) = (dualFDRep τ).ρ (fiberToH D H p.1 p.2 d) y' := by
      apply (dualUnwrap τ).injective; apply LinearMap.ext; intro z
      exact congrArg (fun h : H => dualUnwrap τ y' (τ.ρ h z)) (map_inv (fiberToH D H p.1 p.2) d)
    rw [TensorProduct.map_tmul]
    have hU1 : upTensorUnwrap D H p τ
        ((((restrictEulerData D H).localV p).ρ d x) ⊗ₜ[ℂ]
          ((dualFDRep (resFDRep ((restrictEulerData D H).toG p) τ)).ρ d y)) =
        ((D.localV p.1).ρ d.1 x') ⊗ₜ[ℂ]
          (((dualFDRep (resFDRep ((restrictEulerData D H).toG p) τ)).ρ d y : Module.Dual ℂ τ) :
            dualFDRep τ) := rfl
    have hU2 : upTensorUnwrap D H p τ (x ⊗ₜ[ℂ] y) = x' ⊗ₜ[ℂ] y' := rfl
    rw [hU1, hU2, hact_y]
    exact (TensorProduct.map_tmul ((D.localV p.1).ρ d.1) ((dualFDRep τ).ρ (fiberToH D H p.1 p.2 d)) x' y').symm

private lemma cycle_inv_welldef {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (p : (restrictEulerData D H).Place) (τ : FDRep ℂ H)
    (r : Fin (fiberDeg D H p.1 p.2))
    (u : localInvSpace (restrictEulerData D H) p τ)
    (h₁ h₂ : H) (k₁ k₂ : D.inertia p.1)
    (heq : (h₁ : G) * (fiberRepG D H p.1 p.2 * D.toG p.1 (D.frob p.1 ^ r.1)) * D.toG p.1 k₁.1 =
      (h₂ : G) * (fiberRepG D H p.1 p.2 * D.toG p.1 (D.frob p.1 ^ r.1)) * D.toG p.1 k₂.1) :
    TensorProduct.map ((D.localV p.1).ρ (k₁.1⁻¹ * (D.frob p.1 ^ r.1)⁻¹)) ((dualFDRep τ).ρ h₁)
        (upTensorUnwrap D H p τ u.1) =
      TensorProduct.map ((D.localV p.1).ρ (k₂.1⁻¹ * (D.frob p.1 ^ r.1)⁻¹)) ((dualFDRep τ).ρ h₂)
        (upTensorUnwrap D H p τ u.1) := by
  let d₀ : D.Decomp p.1 := D.frob p.1 ^ r.1 * (k₁.1 * k₂.1⁻¹) * (D.frob p.1 ^ r.1)⁻¹
  have hd₀_I : d₀ ∈ D.inertia p.1 :=
    (D.instNormalI p.1).conj_mem _ (Subgroup.mul_mem _ k₁.2 (Subgroup.inv_mem _ k₂.2)) _
  have hd₀_H : fiberRepG D H p.1 p.2 * D.toG p.1 d₀ * (fiberRepG D H p.1 p.2)⁻¹ = (h₁⁻¹ * h₂ : H).1 := by
    have h1 : (h₁ : G)⁻¹ * (h₂ : G) * (fiberRepG D H p.1 p.2 * D.toG p.1 (D.frob p.1 ^ r.1)) =
        fiberRepG D H p.1 p.2 * D.toG p.1 (D.frob p.1 ^ r.1) * (D.toG p.1 k₁.1 * (D.toG p.1 k₂.1)⁻¹) := by
      have := congrArg (fun z => (h₁ : G)⁻¹ * z * (D.toG p.1 k₂.1)⁻¹) heq
      simpa [mul_assoc] using this.symm
    have h2 := congrArg (fun z => z * (fiberRepG D H p.1 p.2 * D.toG p.1 (D.frob p.1 ^ r.1))⁻¹) h1
    simpa [d₀, map_mul, map_inv, mul_assoc] using h2.symm
  let k₀ : (restrictEulerData D H).inertia p := ⟨⟨d₀, by
    change fiberRepG D H p.1 p.2 * D.toG p.1 d₀ * (fiberRepG D H p.1 p.2)⁻¹ ∈ H
    rw [hd₀_H]; exact (h₁⁻¹ * h₂).2⟩, hd₀_I⟩
  have htoH : fiberToH D H p.1 p.2 k₀.1 = h₁⁻¹ * h₂ := Subtype.ext hd₀_H
  have hu_inv : TensorProduct.map ((D.localV p.1).ρ d₀) ((dualFDRep τ).ρ (h₁⁻¹ * h₂))
      (upTensorUnwrap D H p τ u.1) = upTensorUnwrap D H p τ u.1 := by
    have h0 : TensorProduct.map (((restrictEulerData D H).localV p).ρ k₀.1)
        ((dualFDRep (resFDRep ((restrictEulerData D H).toG p) τ)).ρ k₀.1) u.1 = u.1 := u.2 k₀
    have h := congrArg (upTensorUnwrap D H p τ) h0
    rw [upTensorUnwrap_act D H p τ k₀.1 u.1, htoH] at h
    exact h
  have hcomp := congrArg
    (TensorProduct.map ((D.localV p.1).ρ (k₁.1⁻¹ * (D.frob p.1 ^ r.1)⁻¹)) ((dualFDRep τ).ρ h₁)) hu_inv
  have hlhs :
      TensorProduct.map ((D.localV p.1).ρ (k₁.1⁻¹ * (D.frob p.1 ^ r.1)⁻¹)) ((dualFDRep τ).ρ h₁)
        (TensorProduct.map ((D.localV p.1).ρ d₀) ((dualFDRep τ).ρ (h₁⁻¹ * h₂))
          (upTensorUnwrap D H p τ u.1)) =
      TensorProduct.map ((D.localV p.1).ρ (k₂.1⁻¹ * (D.frob p.1 ^ r.1)⁻¹)) ((dualFDRep τ).ρ h₂)
        (upTensorUnwrap D H p τ u.1) := by
    rw [tensorMap_comp_apply, rep_comp, rep_comp]
    congr 2
    · congr 1; simp [d₀, mul_assoc]
    · congr 1; simp
  exact (hlhs.symm.trans hcomp).symm

private noncomputable def secToBlocks {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (τ : FDRep ℂ H)
    (F : localSectionSub D H v τ) (w : PlaceFiber D H v) (r : Fin (fiberDeg D H v w)) :
    localInvSpace (restrictEulerData D H) (⟨v, w⟩ : (restrictEulerData D H).Place) τ :=
  let p : (restrictEulerData D H).Place := ⟨v, w⟩
  ⟨(upTensorUnwrap D H p τ).symm
    (TensorProduct.map ((D.localV v).ρ (D.frob v ^ r.1)) LinearMap.id
      (F.1 (fiberRepG D H v w * D.toG v (D.frob v ^ r.1)))), fun k => by
    apply (upTensorUnwrap D H p τ).injective
    change upTensorUnwrap D H p τ (TensorProduct.map (((restrictEulerData D H).localV p).ρ k.1)
      ((dualFDRep (resFDRep ((restrictEulerData D H).toG p) τ)).ρ k.1) _) = _
    rw [upTensorUnwrap_act D H p τ k.1, LinearEquiv.apply_symm_apply]
    let k' : D.inertia v := ⟨(D.frob v ^ r.1)⁻¹ * k.1.1 * D.frob v ^ r.1, by
      simpa [mul_assoc] using (D.instNormalI v).conj_mem k.1.1 k.2 (D.frob v ^ r.1)⁻¹⟩
    have harg : (fiberToH D H v w k.1 : G) * (fiberRepG D H v w * D.toG v (D.frob v ^ r.1)) =
        (fiberRepG D H v w * D.toG v (D.frob v ^ r.1)) * D.toG v k'.1 := by
      simp [fiberToH, k', map_mul, mul_assoc]
    have hact : k.1.1 * D.frob v ^ r.1 = D.frob v ^ r.1 * k'.1 := by simp [k', mul_assoc]
    rw [tensorMap_comp_apply, rep_comp, hact, ← rep_comp, LinearMap.comp_id,
      ← LinearMap.id_comp ((dualFDRep τ).ρ _), ← tensorMap_comp_apply,
      ← LinearMap.comp_id ((D.localV v).ρ k'.1), ← LinearMap.id_comp ((dualFDRep τ).ρ _),
      ← tensorMap_comp_apply, ← F.2.1 (fiberToH D H v w k.1), harg, F.2.2 k']⟩

private noncomputable def blocksToSecFun {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (τ : FDRep ℂ H)
    (y : ∀ w : PlaceFiber D H v, Fin (fiberDeg D H v w) →
      localInvSpace (restrictEulerData D H) (⟨v, w⟩ : (restrictEulerData D H).Place) τ)
    (x : G) : TensorProduct ℂ (D.localV v) (dualFDRep τ) :=
  let w : PlaceFiber D H v := Quotient.mk (frobCycleSetoid D H v)
    (Quotient.mk (inertDoubleCosetSetoid D H v) x)
  let p : (restrictEulerData D H).Place := ⟨v, w⟩
  let r : Fin (fiberDeg D H v w) := Classical.choose (cycle_decomp D H v x)
  let h : H := Classical.choose (Classical.choose_spec (cycle_decomp D H v x))
  let k : D.inertia v := Classical.choose (Classical.choose_spec (Classical.choose_spec (cycle_decomp D H v x)))
  TensorProduct.map ((D.localV v).ρ (k.1⁻¹ * (D.frob v ^ r.1)⁻¹)) ((dualFDRep τ).ρ h)
    (upTensorUnwrap D H p τ (y w r).1)

private lemma blocksToSecFun_eval {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (τ : FDRep ℂ H)
    (y : ∀ w : PlaceFiber D H v, Fin (fiberDeg D H v w) →
      localInvSpace (restrictEulerData D H) (⟨v, w⟩ : (restrictEulerData D H).Place) τ)
    (w : PlaceFiber D H v) (r : Fin (fiberDeg D H v w)) (h : H) (k : D.inertia v) (x : G)
    (hx : x = (h : G) * (fiberRepG D H v w * D.toG v (D.frob v ^ r.1)) * D.toG v k.1) :
    blocksToSecFun D H v τ y x =
      TensorProduct.map ((D.localV v).ρ (k.1⁻¹ * (D.frob v ^ r.1)⁻¹)) ((dualFDRep τ).ρ h)
        (upTensorUnwrap D H (⟨v, w⟩ : (restrictEulerData D H).Place) τ (y w r).1) := by
  have hw_eq : Quotient.mk (frobCycleSetoid D H v)
      (Quotient.mk (inertDoubleCosetSetoid D H v) x) = w := by
    have h1 : Quotient.mk (inertDoubleCosetSetoid D H v) x =
        (frobCosetPerm D H v ^ r.1) (Quotient.out w) := by
      have hout : Quotient.mk (inertDoubleCosetSetoid D H v) (fiberRepG D H v w) = Quotient.out w :=
        Quotient.out_eq (Quotient.out w)
      rw [← hout, frobCosetPerm_pow_mk]
      exact (Quotient.sound (s := inertDoubleCosetSetoid D H v) ⟨h, k, hx⟩).symm
    rw [h1]
    exact (Quotient.sound (s := frobCycleSetoid D H v) ⟨(r.1 : ℤ), by rw [zpow_natCast]⟩).symm.trans
      (Quotient.out_eq w)
  dsimp only [blocksToSecFun]
  set w' : PlaceFiber D H v := Quotient.mk (frobCycleSetoid D H v)
    (Quotient.mk (inertDoubleCosetSetoid D H v) x)
  have hww : w' = w := hw_eq
  subst hww
  set r' := Classical.choose (cycle_decomp D H v x)
  set h' := Classical.choose (Classical.choose_spec (cycle_decomp D H v x))
  set k' := Classical.choose (Classical.choose_spec (Classical.choose_spec (cycle_decomp D H v x)))
  have hx' : x = (h' : G) * (fiberRepG D H v w' * D.toG v (D.frob v ^ r'.1)) * D.toG v k'.1 :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (cycle_decomp D H v x)))
  have hr_eq : r' = r := cycle_unique_r D H v w' r' r (h⁻¹ * h') (k' * k⁻¹) (by
    have := hx.symm.trans hx'
    have h1 := congrArg (fun z => (h : G)⁻¹ * z * (D.toG v k.1)⁻¹) this
    simpa [map_mul, map_inv, mul_assoc] using h1)
  subst hr_eq
  exact cycle_inv_welldef D H (⟨v, w'⟩ : (restrictEulerData D H).Place) τ r' (y w' r')
    h' h k' k (hx'.symm.trans hx)

private noncomputable def blocksToSec {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (τ : FDRep ℂ H)
    (y : ∀ w : PlaceFiber D H v, Fin (fiberDeg D H v w) →
      localInvSpace (restrictEulerData D H) (⟨v, w⟩ : (restrictEulerData D H).Place) τ) :
    localSectionSub D H v τ :=
  ⟨blocksToSecFun D H v τ y, ⟨fun h₀ x => by
    obtain ⟨r, h, k, hx⟩ := cycle_decomp D H v x
    have h1 := blocksToSecFun_eval D H v τ y _ r h k x hx
    have h2 := blocksToSecFun_eval D H v τ y _ r (h₀ * h) k ((h₀ : G) * x) (by
      conv_lhs => rw [hx]
      simp [Subgroup.coe_mul, mul_assoc])
    rw [h2, h1, tensorMap_comp_apply, LinearMap.id_comp, rep_comp],
    fun k₀ x => by
    obtain ⟨r, h, k, hx⟩ := cycle_decomp D H v x
    have h1 := blocksToSecFun_eval D H v τ y _ r h k x hx
    have h2 := blocksToSecFun_eval D H v τ y _ r h (k * k₀) (x * D.toG v k₀.1) (by
      conv_lhs => rw [hx]
      simp [Subgroup.coe_mul, map_mul, mul_assoc])
    rw [h2, h1, tensorMap_comp_apply, LinearMap.id_comp, rep_comp]
    congr 2; simp [Subgroup.coe_mul, mul_assoc]⟩⟩

private lemma blocksToSec_secToBlocks {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (τ : FDRep ℂ H)
    (F : localSectionSub D H v τ) :
    blocksToSec D H v τ (secToBlocks D H v τ F) = F :=
  Subtype.ext <| funext fun x => by
    obtain ⟨r, h, k, hx⟩ := cycle_decomp D H v x
    have h1 := blocksToSecFun_eval D H v τ (secToBlocks D H v τ F) _ r h k x hx
    change blocksToSecFun D H v τ (secToBlocks D H v τ F) x = F.1 x
    rw [h1]
    dsimp only [secToBlocks]
    rw [LinearEquiv.apply_symm_apply, tensorMap_comp_apply, LinearMap.comp_id, rep_comp]
    have hmul : k.1⁻¹ * (D.frob v ^ r.1)⁻¹ * D.frob v ^ r.1 = (k⁻¹ : D.inertia v).1 := by
      simp [mul_assoc]
    have harg : (h : G) * (fiberRepG D H v (Quotient.mk (frobCycleSetoid D H v)
        (Quotient.mk (inertDoubleCosetSetoid D H v) x)) * D.toG v (D.frob v ^ r.1)) =
        x * D.toG v (k⁻¹ : D.inertia v).1 := by
      conv_rhs => rw [hx]
      simp [map_inv, mul_assoc]
    rw [hmul, ← LinearMap.comp_id ((D.localV v).ρ (k⁻¹ : D.inertia v).1),
      ← LinearMap.id_comp ((dualFDRep τ).ρ h), ← tensorMap_comp_apply,
      ← F.2.1 h, harg]
    exact F.2.2 k⁻¹ x

private lemma secToBlocks_blocksToSec {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (τ : FDRep ℂ H)
    (y : ∀ w : PlaceFiber D H v, Fin (fiberDeg D H v w) →
      localInvSpace (restrictEulerData D H) (⟨v, w⟩ : (restrictEulerData D H).Place) τ) :
    secToBlocks D H v τ (blocksToSec D H v τ y) = y :=
  funext fun w => funext fun r => Subtype.ext <| by
    let p : (restrictEulerData D H).Place := ⟨v, w⟩
    apply (upTensorUnwrap D H p τ).injective
    dsimp only [secToBlocks, blocksToSec]
    rw [LinearEquiv.apply_symm_apply,
      blocksToSecFun_eval D H v τ y w r 1 1 (fiberRepG D H v w * D.toG v (D.frob v ^ r.1)) (by simp),
      tensorMap_comp_apply, LinearMap.id_comp, rep_comp]
    simp [p]

private lemma secToBlocks_frob {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (τ : FDRep ℂ H)
    (F : localSectionSub D H v τ) (w : PlaceFiber D H v) :
    secToBlocks D H v τ (localSectionFrob D H v τ F) w =
      cyclicShiftEndo (fiberDeg D H v w)
        (localFrobEndo (restrictEulerData D H) (⟨v, w⟩ : (restrictEulerData D H).Place) τ)
        (secToBlocks D H v τ F w) :=
  funext fun r => Subtype.ext <| by
    let p : (restrictEulerData D H).Place := ⟨v, w⟩
    apply (upTensorUnwrap D H p τ).injective
    dsimp only [secToBlocks, localSectionFrob, cyclicShiftEndo, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearEquiv.apply_symm_apply, tensorMap_comp_apply, LinearMap.id_comp, rep_comp,
      ← pow_succ, mul_assoc, ← map_mul, ← pow_succ]
    by_cases hr : r.1 + 1 < fiberDeg D H v w
    · simp only [hr, ↓reduceDIte]
      exact (LinearEquiv.apply_symm_apply (upTensorUnwrap D H p τ) _).symm
    · simp only [hr, ↓reduceDIte]
      have hreq : r.1 + 1 = fiberDeg D H v w := by omega
      rw [hreq]
      change TensorProduct.map ((D.localV v).ρ (D.frob v ^ fiberDeg D H v w)) LinearMap.id _ =
        upTensorUnwrap D H p τ (TensorProduct.map (((restrictEulerData D H).localV p).ρ (fiberFrob D H v w))
          ((dualFDRep (resFDRep ((restrictEulerData D H).toG p) τ)).ρ (fiberFrob D H v w)) _)
      rw [upTensorUnwrap_act D H p τ (fiberFrob D H v w), LinearEquiv.apply_symm_apply]
      set k_w := fiberReturnInert D H v w
      set h_w := fiberToH D H v w (fiberFrob D H v w)
      let h_choose : H := Classical.choose (exists_fiberFrob_inertia D H v w)
      have hspec :
          fiberRepG D H v w * D.toG v (D.frob v ^ fiberDeg D H v w) =
            (h_choose : G) * fiberRepG D H v w * D.toG v k_w.1 :=
        Classical.choose_spec (Classical.choose_spec (exists_fiberFrob_inertia D H v w))
      have hh_eq : (h_w : G) = (h_choose : G) := by
        change fiberRepG D H v w *
            D.toG v (D.frob v ^ fiberDeg D H v w * (k_w : D.Decomp v)⁻¹) *
            (fiberRepG D H v w)⁻¹ = (h_choose : G)
        rw [map_mul, map_inv, ← mul_assoc, hspec]; simp [mul_assoc]
      have harg : fiberRepG D H v w * D.toG v (D.frob v ^ fiberDeg D H v w) =
          (h_w : G) * fiberRepG D H v w * D.toG v k_w.1 := by rw [hh_eq]; exact hspec
      have hact : D.frob v ^ fiberDeg D H v w = (fiberFrob D H v w).1 * k_w.1 := by
        dsimp only [fiberFrob, k_w]; simp [mul_assoc]
      have hsplit :
          TensorProduct.map ((D.localV v).ρ (fiberFrob D H v w).1 ∘ₗ (D.localV v).ρ k_w.1)
              ((dualFDRep τ).ρ h_w) (F.1 (fiberRepG D H v w * D.toG v k_w.1)) =
            TensorProduct.map ((D.localV v).ρ (fiberFrob D H v w).1) ((dualFDRep τ).ρ h_w)
              (TensorProduct.map ((D.localV v).ρ k_w.1) LinearMap.id
                (F.1 (fiberRepG D H v w * D.toG v k_w.1))) := by
        rw [tensorMap_comp_apply, LinearMap.comp_id]
      have h0 : TensorProduct.map ((D.localV v).ρ (D.frob v ^ 0)) (LinearMap.id : dualFDRep τ →ₗ[ℂ] dualFDRep τ)
          (F.1 (fiberRepG D H v w * D.toG v (D.frob v ^ 0))) = F.1 (fiberRepG D H v w) := by
        rw [pow_zero, map_one, map_one, mul_one]
        exact LinearMap.congr_fun TensorProduct.map_id _
      rw [harg, mul_assoc, F.2.1 h_w, hact, ← rep_comp, tensorMap_comp_apply, LinearMap.comp_id,
        LinearMap.id_comp, hsplit, F.2.2 k_w, h0]

private lemma exists_sectionToCycleBlocksEquiv {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (τ : FDRep ℂ H) :
    ∃ e : localSectionSub D H v τ ≃ₗ[ℂ]
        (∀ w : PlaceFiber D H v, Fin (fiberDeg D H v w) →
          localInvSpace (restrictEulerData D H) (⟨v, w⟩ : (restrictEulerData D H).Place) τ),
      ∀ (F : localSectionSub D H v τ) (w : PlaceFiber D H v),
        e (localSectionFrob D H v τ F) w =
          cyclicShiftEndo (fiberDeg D H v w)
            (localFrobEndo (restrictEulerData D H) (⟨v, w⟩ : (restrictEulerData D H).Place) τ)
            (e F w) :=
  ⟨{ toFun := secToBlocks D H v τ
     invFun := blocksToSec D H v τ
     map_add' := fun F₁ F₂ => funext fun w => funext fun r => Subtype.ext <| by
       let p : (restrictEulerData D H).Place := ⟨v, w⟩
       change (upTensorUnwrap D H p τ).symm _ =
         (upTensorUnwrap D H p τ).symm _ + (upTensorUnwrap D H p τ).symm _
       rw [← map_add, ← map_add]; rfl
     map_smul' := fun c F => funext fun w => funext fun r => Subtype.ext <| by
       let p : (restrictEulerData D H).Place := ⟨v, w⟩
       change (upTensorUnwrap D H p τ).symm _ = c • (upTensorUnwrap D H p τ).symm _
       rw [← map_smul, ← map_smul]; rfl
     left_inv := blocksToSec_secToBlocks D H v τ
     right_inv := secToBlocks_blocksToSec D H v τ },
   secToBlocks_frob D H v τ⟩

/-! ### Part 4: Main Local & Global Artin Induction Theorems -/

/-- **Main Step 2(a) — Exact Local Euler-Factor Mackey-Inertia Factorization:**
`localEulerFactor D v (indSubgroupFDRep H τ) s = ∏ w : PlaceFiber D H v, localEulerFactor (restrictEulerData D H) ⟨v, w⟩ τ s`. -/
theorem localEulerFactor_indSubgroup_eq_prod
    {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place)
    (τ : FDRep ℂ H) (s : ℂ) :
    localEulerFactor D v (indSubgroupFDRep H τ) s =
      ∏ w : PlaceFiber D H v,
        localEulerFactor (restrictEulerData D H) (⟨v, w⟩ : (restrictEulerData D H).Place) τ s := by
  obtain ⟨e₁, h₁⟩ := exists_localInvToSectionEquiv D H v τ
  obtain ⟨e₂, h₂⟩ := exists_sectionToCycleBlocksEquiv D H v τ
  have hconj : ∀ (x : localInvSpace D v (indSubgroupFDRep H τ)) (w : PlaceFiber D H v),
      (e₁.trans e₂) (localFrobEndo D v (indSubgroupFDRep H τ) x) w =
        cyclicShiftEndo (fiberDeg D H v w)
          (localFrobEndo (restrictEulerData D H) (⟨v, w⟩ : (restrictEulerData D H).Place) τ)
          ((e₁.trans e₂) x w) := by
    intro x w
    change e₂ (e₁ (localFrobEndo D v (indSubgroupFDRep H τ) x)) w = _
    rw [h₁ x, h₂ (e₁ x) w]; rfl
  exact localEulerFactor_cyclic_block_eq (D.q v) (D.hq v) (fiberDeg D H v)
    (fun w => localInvSpace (restrictEulerData D H) (⟨v, w⟩ : (restrictEulerData D H).Place) τ)
    (localFrobEndo D v (indSubgroupFDRep H τ))
    (fun w => localFrobEndo (restrictEulerData D H) (⟨v, w⟩ : (restrictEulerData D H).Place) τ)
    (e₁.trans e₂) hconj s

/-- **Main Step 2(b) — Single-Representation Global Artin Induction:**
Requires analyticity & Euler product ONLY for the single `τ` and `indSubgroupFDRep H τ`
(avoiding any `∀ ρ` / `∀ τ` assumption for character-only `L`-functions!). -/
theorem global_lFun_indSubgroup_eq_single
    {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (τ : FDRep ℂ H)
    (L_down L_up : ℂ → ℂ)
    (h_ana_down : AnalyticOnNhd ℂ L_down Set.univ)
    (h_ana_up : AnalyticOnNhd ℂ L_up Set.univ)
    (h_euler_down : ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      HasProd (fun v : D.Place => localEulerFactor D v (indSubgroupFDRep H τ) s) (L_down s))
    (h_euler_up : ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      HasProd (fun p : (restrictEulerData D H).Place =>
        localEulerFactor (restrictEulerData D H) p τ s) (L_up s)) :
    L_down = L_up := by
  let D_up := restrictEulerData D H
  have hpi : ∀ v : D.Place, {p : D_up.Place // p.1 = v} ≃ PlaceFiber D H v := fun v =>
    { toFun := fun p => p.2 ▸ p.1.2
      invFun := fun w => ⟨⟨v, w⟩, rfl⟩
      left_inv := fun ⟨⟨v', w'⟩, hv⟩ => by subst hv; rfl
      right_inv := fun _ => rfl }
  have _ : ∀ v : D.Place, Fintype {p : D_up.Place // p.1 = v} := fun v =>
    Fintype.ofEquiv (PlaceFiber D H v) (hpi v).symm
  have hblock : ∀ v : D.Place,
      ∃ e : localInvSpace D v (indSubgroupFDRep H τ) ≃ₗ[ℂ]
          (∀ p : {p : D_up.Place // p.1 = v},
            Fin (fiberDeg D H p.1.1 p.1.2) → localInvSpace D_up p.1 τ),
        ∀ (x : localInvSpace D v (indSubgroupFDRep H τ)) (p : {p : D_up.Place // p.1 = v}),
          e (localFrobEndo D v (indSubgroupFDRep H τ) x) p =
            cyclicShiftEndo (fiberDeg D H p.1.1 p.1.2) (localFrobEndo D_up p.1 τ) (e x p) := by
    intro v
    obtain ⟨e₁, h₁⟩ := exists_localInvToSectionEquiv D H v τ
    obtain ⟨e₂, h₂⟩ := exists_sectionToCycleBlocksEquiv D H v τ
    let eShift : (∀ w : PlaceFiber D H v, Fin (fiberDeg D H v w) → localInvSpace D_up ⟨v, w⟩ τ) ≃ₗ[ℂ]
        (∀ p : {p : D_up.Place // p.1 = v},
          Fin (fiberDeg D H p.1.1 p.1.2) → localInvSpace D_up p.1 τ) :=
      { toFun := fun f p => by rcases p with ⟨⟨v', w'⟩, hv⟩; subst hv; exact f w'
        invFun := fun g w => g ⟨⟨v, w⟩, rfl⟩
        map_add' := fun f₁ f₂ => funext fun ⟨⟨v', w'⟩, hv⟩ => by subst hv; rfl
        map_smul' := fun c f => funext fun ⟨⟨v', w'⟩, hv⟩ => by subst hv; rfl
        left_inv := fun _ => rfl
        right_inv := fun g => funext fun ⟨⟨v', w'⟩, hv⟩ => by subst hv; rfl }
    refine ⟨(e₁.trans e₂).trans eShift, fun x p => ?_⟩
    rcases p with ⟨⟨v', w'⟩, hv⟩
    subst hv
    change e₂ (e₁ (localFrobEndo D v' (indSubgroupFDRep H τ) x)) w' = _
    rw [h₁ x, h₂ (e₁ x) w']; rfl
  exact global_artin_induction_of_place_fibers D D_up (indSubgroupFDRep H τ) τ
    L_down L_up h_ana_down h_ana_up h_euler_down h_euler_up
    (fun p => p.1) (fun p => fiberDeg D H p.1 p.2) (fun _ => rfl) hblock

/-- Full-`HasEulerProduct` specialization of `global_lFun_indSubgroup_eq_single`. -/
theorem global_lFun_indSubgroup_eq_of_restrictEulerData
    {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G)
    (L_G : FDRep ℂ G → (ℂ → ℂ)) (L_H : FDRep ℂ H → (ℂ → ℂ))
    (hG_ana : ∀ ρ, AnalyticOnNhd ℂ (L_G ρ) Set.univ)
    (hH_ana : ∀ τ, AnalyticOnNhd ℂ (L_H τ) Set.univ)
    (hG_euler : HasEulerProduct D L_G)
    (hH_euler : HasEulerProduct (restrictEulerData D H) L_H)
    (τ : FDRep ℂ H) :
    L_G (indSubgroupFDRep H τ) = L_H τ :=
  global_lFun_indSubgroup_eq_single D H τ (L_G (indSubgroupFDRep H τ)) (L_H τ)
    (hG_ana (indSubgroupFDRep H τ)) (hH_ana τ)
    (hG_euler (indSubgroupFDRep H τ)) (hH_euler τ)

end BSDArtinCMRM.Proofs
