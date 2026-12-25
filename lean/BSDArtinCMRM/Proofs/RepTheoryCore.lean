-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.PaperInterfaces
public import Mathlib.RepresentationTheory.FinGroupCharZero
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators
open CategoryTheory

/-! ### Part 1: `FDRep` Morphism Helpers, Multiplicity Symmetry, & Frobenius Reciprocity -/

/-- `Invertible (Nat.card G : ℂ)` for any finite group `G`. -/
@[instance_reducible]
noncomputable def invertibleCardComplex (G : Type) [Group G] [Fintype G] :
    Invertible (Nat.card G : ℂ) :=
  invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- `NeZero (Nat.card G : ℂ)` for any finite group `G`. -/
lemma neZeroCardComplex (G : Type) [Group G] [Fintype G] :
    NeZero (Nat.card G : ℂ) :=
  ⟨by rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩

/-- Underlying `ℂ`-linear map of an `FDRep ℂ G` morphism. -/
def fdrepHomLinear {G : Type} [Group G] {V W : FDRep ℂ G} (f : V ⟶ W) : V →ₗ[ℂ] W :=
  f.hom.hom.hom

lemma fdrepHom_ext {G : Type} [Group G] {V W : FDRep ℂ G} {f₁ f₂ : V ⟶ W}
    (h : ∀ v : V, fdrepHomLinear f₁ v = fdrepHomLinear f₂ v) : f₁ = f₂ := by
  ext v
  exact h v

/-- Evaluation of an `FDRep` morphism respects the group action. -/
lemma fdrep_hom_comm {G : Type} [Group G] {V W : FDRep ℂ G} (f : V ⟶ W) (g : G) (v : V) :
    fdrepHomLinear f (V.ρ g v) = W.ρ g (fdrepHomLinear f v) := by
  have hc := congrArg (fun m => m.hom.hom v) (f.comm g)
  simpa [fdrepHomLinear] using hc

/-- Constructing an `FDRep ℂ G` morphism from an equivariant linear map. -/
def mkFDRepHom {G : Type} [Group G] {V W : FDRep ℂ G}
    (L : V →ₗ[ℂ] W) (hcomm : ∀ g v, L (V.ρ g v) = W.ρ g (L v)) : V ⟶ W where
  hom := FGModuleCat.ofHom L
  comm g := by
    ext v
    exact hcomm g v

/-- Constructing an `FDRep ℂ G` isomorphism from an equivariant linear equivalence. -/
def mkFDRepIso {G : Type} [Group G] {V W : FDRep ℂ G}
    (e : V ≃ₗ[ℂ] W) (hcomm : ∀ g v, e (V.ρ g v) = W.ρ g (e v)) : V ≅ W where
  hom := mkFDRepHom e.toLinearMap hcomm
  inv := mkFDRepHom e.symm.toLinearMap (fun g w => by
    apply e.injective
    change e (e.symm (W.ρ g w)) = e (V.ρ g (e.symm w))
    rw [e.apply_symm_apply, hcomm, e.apply_symm_apply])
  hom_inv_id := fdrepHom_ext fun v => e.symm_apply_apply v
  inv_hom_id := fdrepHom_ext fun w => e.apply_symm_apply w

/-- Symmetry of Hom multiplicity over `ℂ` for any finite group `G`:
`dim_ℂ Hom_G(V, W) = dim_ℂ Hom_G(W, V)`. -/
theorem homMultiplicity_comm {G : Type} [Group G] [Fintype G] (V W : FDRep ℂ G) :
    homMultiplicity V W = homMultiplicity W V := by
  let _ := invertibleCardComplex G
  have h1 := FDRep.scalar_product_char_eq_finrank_equivariant V W
  have h2 := FDRep.scalar_product_char_eq_finrank_equivariant W V
  have hsum : ∑ g : G, W.character g * V.character g⁻¹ =
      ∑ g : G, V.character g * W.character g⁻¹ := by
    refine Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => ?_)
    simp [mul_comm]
  have hcast : (Module.finrank ℂ (V ⟶ W) : ℂ) = (Module.finrank ℂ (W ⟶ V) : ℂ) := by
    rw [← h1, ← h2, hsum]
  exact Nat.cast_injective hcast

/-- Explicit `ℂ`-linear Frobenius reciprocity equivalence
`(χ ⟶ Ind_{H₁}^H τ) ≃ₗ[ℂ] (res_{H₁} χ ⟶ τ)` for any finite group `H` and subgroup `H₁ ≤ H`. -/
noncomputable def frobeniusEquiv {H : Type} [Group H] [Fintype H]
    (H₁ : Subgroup H) (χ : FDRep ℂ H) (τ : FDRep ℂ H₁) :
    (χ ⟶ indSubgroupFDRep H₁ τ) ≃ₗ[ℂ] (resFDRep H₁.subtype χ ⟶ τ) where
  toFun Φ := mkFDRepHom
    { toFun := fun (v : χ) => (fdrepHomLinear Φ v).1 1
      map_add' := fun (u v : χ) => congrArg (fun f : indSubmodule H₁ τ => f.1 1)
        ((fdrepHomLinear Φ).map_add u v)
      map_smul' := fun c (v : χ) => congrArg (fun f : indSubmodule H₁ τ => f.1 1)
        ((fdrepHomLinear Φ).map_smul c v) }
    (fun h (v : χ) => by
      have hc := fdrep_hom_comm Φ (h : H) v
      have h1 : (fdrepHomLinear Φ (χ.ρ (h : H) v)).1 1 = (fdrepHomLinear Φ v).1 ((h : H) * 1) := by
        have hstep : (fdrepHomLinear Φ (χ.ρ (h : H) v)).1 1 = (fdrepHomLinear Φ v).1 (1 * (h : H)) :=
          congrArg (fun f : indSubmodule H₁ τ => f.1 1) hc
        simpa using hstep
      change (fdrepHomLinear Φ (χ.ρ (h : H) v)).1 1 = τ.ρ h ((fdrepHomLinear Φ v).1 1)
      rw [h1, (fdrepHomLinear Φ v).2 h 1])
  invFun ψ := mkFDRepHom
    { toFun := fun (v : χ) =>
        ⟨fun g => fdrepHomLinear ψ (χ.ρ g v), fun h g => by
          have hc := fdrep_hom_comm ψ h (χ.ρ g v)
          change fdrepHomLinear ψ (χ.ρ ((h : H) * g) v) = τ.ρ h (fdrepHomLinear ψ (χ.ρ g v))
          rw [map_mul]
          exact hc⟩
      map_add' := fun (u v : χ) => by
        apply Subtype.ext; funext g
        change fdrepHomLinear ψ (χ.ρ g (u + v)) =
          fdrepHomLinear ψ (χ.ρ g u) + fdrepHomLinear ψ (χ.ρ g v)
        rw [(χ.ρ g).map_add u v]
        exact (fdrepHomLinear ψ).map_add (χ.ρ g u) (χ.ρ g v)
      map_smul' := fun c (v : χ) => by
        apply Subtype.ext; funext g
        change fdrepHomLinear ψ (χ.ρ g (c • v)) = c • fdrepHomLinear ψ (χ.ρ g v)
        rw [(χ.ρ g).map_smul c v]
        exact (fdrepHomLinear ψ).map_smul c (χ.ρ g v) }
    (fun g₁ (v : χ) => by
      apply Subtype.ext; funext x
      change fdrepHomLinear ψ (χ.ρ x (χ.ρ g₁ v)) = fdrepHomLinear ψ (χ.ρ (x * g₁) v)
      rw [map_mul]; rfl)
  map_add' _ _ := fdrepHom_ext fun _ => rfl
  map_smul' _ _ := fdrepHom_ext fun _ => rfl
  left_inv Φ := fdrepHom_ext fun v => by
    apply Subtype.ext; funext x
    have hc := fdrep_hom_comm Φ x v
    have h1 : (fdrepHomLinear Φ (χ.ρ x v)).1 1 = (fdrepHomLinear Φ v).1 (1 * x) :=
      congrArg (fun f : indSubmodule H₁ τ => f.1 1) hc
    change (fdrepHomLinear Φ (χ.ρ x v)).1 1 = (fdrepHomLinear Φ v).1 x
    simpa using h1
  right_inv ψ := fdrepHom_ext fun (v : χ) => by
    change fdrepHomLinear ψ (χ.ρ 1 v) = fdrepHomLinear ψ v
    rw [map_one]; rfl

/-- **Theorem 2.4 (Step 1)** (`thm:cm-cyclic-red`, Shapiro / Frobenius reciprocity). -/
theorem cm_step1_isotypic_shapiro_proof
    {H : Type} [Group H] [Fintype H] (H₁ : Subgroup H)
    (χ : FDRep ℂ H) (τ : FDRep ℂ H₁) :
    homMultiplicity χ (indSubgroupFDRep H₁ τ) = homMultiplicity (resFDRep H₁.subtype χ) τ ∧
    homMultiplicity (indSubgroupFDRep H₁ τ) χ = homMultiplicity τ (resFDRep H₁.subtype χ) := by
  classical
  have h1 : homMultiplicity χ (indSubgroupFDRep H₁ τ) =
      homMultiplicity (resFDRep H₁.subtype χ) τ :=
    LinearEquiv.finrank_eq (frobeniusEquiv H₁ χ τ)
  refine ⟨h1, ?_⟩
  rw [homMultiplicity_comm, h1, homMultiplicity_comm]

/-- Hom multiplicity is invariant under isomorphisms in either slot. -/
lemma homMultiplicity_congr {G : Type} [Group G] {ρ₁ ρ₂ V₁ V₂ : FDRep ℂ G}
    (hρ : Nonempty (ρ₁ ≅ ρ₂)) (hV : Nonempty (V₁ ≅ V₂)) :
    homMultiplicity ρ₁ V₁ = homMultiplicity ρ₂ V₂ := by
  rcases hρ with ⟨eρ⟩
  rcases hV with ⟨eV⟩
  refine LinearEquiv.finrank_eq
    { toFun := fun f => eρ.inv ≫ f ≫ eV.hom
      invFun := fun g => eρ.hom ≫ g ≫ eV.inv
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      left_inv := fun f => by simp [Category.assoc]
      right_inv := fun g => by simp [Category.assoc] }

/-- Hom multiplicity is additive on `prodFDRep` in the first argument. -/
lemma homMultiplicity_prod_left {G : Type} [Group G] (ρ₁ ρ₂ V : FDRep ℂ G) :
    homMultiplicity (prodFDRep ρ₁ ρ₂) V = homMultiplicity ρ₁ V + homMultiplicity ρ₂ V := by
  have heq : (prodFDRep ρ₁ ρ₂ ⟶ V) ≃ₗ[ℂ] (ρ₁ ⟶ V) × (ρ₂ ⟶ V) :=
    { toFun := fun f =>
        (mkFDRepHom
          { toFun := fun x => fdrepHomLinear f ((x, (0 : ρ₂)) : ρ₁ × ρ₂)
            map_add' := fun x y => by
              have hxy : ((x + y, (0 : ρ₂)) : ρ₁ × ρ₂) = (x, (0 : ρ₂)) + (y, (0 : ρ₂)) := by
                ext <;> simp
              change fdrepHomLinear f ((x + y, (0 : ρ₂)) : ρ₁ × ρ₂) = _
              rw [hxy]
              exact (fdrepHomLinear f).map_add ((x, (0 : ρ₂)) : ρ₁ × ρ₂) ((y, (0 : ρ₂)) : ρ₁ × ρ₂)
            map_smul' := fun c x => by
              have hcx : ((c • x, (0 : ρ₂)) : ρ₁ × ρ₂) = c • ((x, (0 : ρ₂)) : ρ₁ × ρ₂) := by
                ext <;> simp
              change fdrepHomLinear f ((c • x, (0 : ρ₂)) : ρ₁ × ρ₂) = _
              rw [hcx]
              exact (fdrepHomLinear f).map_smul c ((x, (0 : ρ₂)) : ρ₁ × ρ₂) }
          (fun g x => by
            have hc := fdrep_hom_comm f g ((x, (0 : ρ₂)) : ρ₁ × ρ₂)
            have h0 : ρ₂.ρ g 0 = 0 := map_zero (ρ₂.ρ g)
            change fdrepHomLinear f ((ρ₁.ρ g x, (0 : ρ₂)) : ρ₁ × ρ₂) =
              V.ρ g (fdrepHomLinear f ((x, (0 : ρ₂)) : ρ₁ × ρ₂))
            conv_lhs => rw [← h0]
            exact hc),
         mkFDRepHom
          { toFun := fun y => fdrepHomLinear f (((0 : ρ₁), y) : ρ₁ × ρ₂)
            map_add' := fun x y => by
              have hxy : (((0 : ρ₁), x + y) : ρ₁ × ρ₂) = ((0 : ρ₁), x) + ((0 : ρ₁), y) := by
                ext <;> simp
              change fdrepHomLinear f (((0 : ρ₁), x + y) : ρ₁ × ρ₂) = _
              rw [hxy]
              exact (fdrepHomLinear f).map_add (((0 : ρ₁), x) : ρ₁ × ρ₂) (((0 : ρ₁), y) : ρ₁ × ρ₂)
            map_smul' := fun c y => by
              have hcy : (((0 : ρ₁), c • y) : ρ₁ × ρ₂) = c • (((0 : ρ₁), y) : ρ₁ × ρ₂) := by
                ext <;> simp
              change fdrepHomLinear f (((0 : ρ₁), c • y) : ρ₁ × ρ₂) = _
              rw [hcy]
              exact (fdrepHomLinear f).map_smul c (((0 : ρ₁), y) : ρ₁ × ρ₂) }
          (fun g y => by
            have hc := fdrep_hom_comm f g (((0 : ρ₁), y) : ρ₁ × ρ₂)
            have h0 : ρ₁.ρ g 0 = 0 := map_zero (ρ₁.ρ g)
            change fdrepHomLinear f (((0 : ρ₁), ρ₂.ρ g y) : ρ₁ × ρ₂) =
              V.ρ g (fdrepHomLinear f (((0 : ρ₁), y) : ρ₁ × ρ₂))
            conv_lhs => rw [← h0]
            exact hc))
      invFun := fun p =>
        mkFDRepHom
          { toFun := fun (xy : ρ₁ × ρ₂) => fdrepHomLinear p.1 xy.1 + fdrepHomLinear p.2 xy.2
            map_add' := fun (a b : ρ₁ × ρ₂) => by
              change fdrepHomLinear p.1 (a.1 + b.1) + fdrepHomLinear p.2 (a.2 + b.2) = _
              rw [(fdrepHomLinear p.1).map_add, (fdrepHomLinear p.2).map_add]; abel
            map_smul' := fun c (a : ρ₁ × ρ₂) => by
              change fdrepHomLinear p.1 (c • a.1) + fdrepHomLinear p.2 (c • a.2) =
                c • (fdrepHomLinear p.1 a.1 + fdrepHomLinear p.2 a.2)
              rw [(fdrepHomLinear p.1).map_smul, (fdrepHomLinear p.2).map_smul, smul_add] }
          (fun g (xy : ρ₁ × ρ₂) => by
            change fdrepHomLinear p.1 (ρ₁.ρ g xy.1) + fdrepHomLinear p.2 (ρ₂.ρ g xy.2) =
              V.ρ g (fdrepHomLinear p.1 xy.1 + fdrepHomLinear p.2 xy.2)
            rw [map_add, fdrep_hom_comm p.1, fdrep_hom_comm p.2])
      map_add' := fun _ _ => Prod.ext (fdrepHom_ext fun _ => rfl) (fdrepHom_ext fun _ => rfl)
      map_smul' := fun _ _ => Prod.ext (fdrepHom_ext fun _ => rfl) (fdrepHom_ext fun _ => rfl)
      left_inv := fun f => fdrepHom_ext fun (xy : ρ₁ × ρ₂) => by
        have hxy : ((xy.1, (0 : ρ₂)) : prodFDRep ρ₁ ρ₂) + (((0 : ρ₁), xy.2) : prodFDRep ρ₁ ρ₂) =
            (xy : prodFDRep ρ₁ ρ₂) := by
          exact Prod.ext (add_zero xy.1) (zero_add xy.2)
        change fdrepHomLinear f ((xy.1, (0 : ρ₂)) : prodFDRep ρ₁ ρ₂) +
            fdrepHomLinear f (((0 : ρ₁), xy.2) : prodFDRep ρ₁ ρ₂) =
          fdrepHomLinear f (xy : prodFDRep ρ₁ ρ₂)
        exact ((fdrepHomLinear f).map_add ((xy.1, (0 : ρ₂)) : prodFDRep ρ₁ ρ₂)
          (((0 : ρ₁), xy.2) : prodFDRep ρ₁ ρ₂)).symm.trans (congrArg (fdrepHomLinear f) hxy)
      right_inv := fun ⟨f₁, f₂⟩ => Prod.ext
        (fdrepHom_ext fun x => by
          change fdrepHomLinear f₁ x + fdrepHomLinear f₂ 0 = fdrepHomLinear f₁ x
          simp)
        (fdrepHom_ext fun y => by
          change fdrepHomLinear f₁ 0 + fdrepHomLinear f₂ y = fdrepHomLinear f₂ y
          simp) }
  rw [homMultiplicity, LinearEquiv.finrank_eq heq, Module.finrank_prod]
  rfl

/-- Hom multiplicity is additive on `prodFDRep` in the second argument. -/
lemma homMultiplicity_prod_right {G : Type} [Group G] [Fintype G] (ρ V₁ V₂ : FDRep ℂ G) :
    homMultiplicity ρ (prodFDRep V₁ V₂) = homMultiplicity ρ V₁ + homMultiplicity ρ V₂ := by
  rw [homMultiplicity_comm, homMultiplicity_prod_left,
    homMultiplicity_comm V₁ ρ, homMultiplicity_comm V₂ ρ]

/-- Hom multiplicity is additive on finite `piFDRep` in the second argument. -/
lemma homMultiplicity_pi_right {G ι : Type} [Group G] [Fintype ι]
    (ρ : FDRep ℂ G) (V : ι → FDRep ℂ G) :
    homMultiplicity ρ (piFDRep V) = ∑ i : ι, homMultiplicity ρ (V i) := by
  have heq : (ρ ⟶ piFDRep V) ≃ₗ[ℂ] (∀ i : ι, ρ ⟶ V i) :=
    { toFun := fun f i =>
        mkFDRepHom
          { toFun := fun x => fdrepHomLinear f x i
            map_add' := fun x y => congrFun ((fdrepHomLinear f).map_add x y) i
            map_smul' := fun c x => congrFun ((fdrepHomLinear f).map_smul c x) i }
          (fun g x => congrFun (fdrep_hom_comm f g x) i)
      invFun := fun fs =>
        mkFDRepHom
          { toFun := fun x i => fdrepHomLinear (fs i) x
            map_add' := fun x y => funext fun i => (fdrepHomLinear (fs i)).map_add x y
            map_smul' := fun c x => funext fun i => (fdrepHomLinear (fs i)).map_smul c x }
          (fun g x => funext fun i => fdrep_hom_comm (fs i) g x)
      map_add' := fun _ _ => funext fun _ => fdrepHom_ext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => fdrepHom_ext fun _ => rfl
      left_inv := fun _ => fdrepHom_ext fun _ => funext fun _ => rfl
      right_inv := fun _ => funext fun _ => fdrepHom_ext fun _ => rfl }
  rw [homMultiplicity, LinearEquiv.finrank_eq heq, Module.finrank_pi_fintype]
  rfl

/-- Trivial Hom multiplicity equals invariant dimension:
`dim_ℂ Hom_G(1, V) = dim_ℂ V^G`. -/
lemma homMultiplicity_trivial (G : Type) [Group G] (V : FDRep ℂ G) :
    homMultiplicity (trivialFDRep G) V = Module.finrank ℂ (Representation.invariants V.ρ) := by
  have heq : (trivialFDRep G ⟶ V) ≃ₗ[ℂ] Representation.invariants V.ρ :=
    { toFun := fun f =>
        ⟨fdrepHomLinear f (1 : ℂ), fun g => (fdrep_hom_comm f g (1 : ℂ)).symm⟩
      invFun := fun v =>
        mkFDRepHom
          { toFun := fun (c : ℂ) => c • v.1
            map_add' := fun (c₁ c₂ : ℂ) => add_smul c₁ c₂ v.1
            map_smul' := fun (c₁ c₂ : ℂ) => by
              change (c₁ * c₂) • v.1 = c₁ • (c₂ • v.1)
              exact mul_smul c₁ c₂ v.1 }
          (fun g (c : ℂ) => by
            change c • v.1 = V.ρ g (c • v.1)
            rw [map_smul, v.2 g])
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      left_inv := fun f => fdrepHom_ext fun (c : ℂ) => by
        change c • fdrepHomLinear f (1 : ℂ) = fdrepHomLinear f c
        rw [← (fdrepHomLinear f).map_smul c (1 : ℂ)]
        change fdrepHomLinear f (c * (1 : ℂ)) = fdrepHomLinear f c
        rw [mul_one]
      right_inv := fun v => Subtype.ext (one_smul ℂ v.1) }
  exact LinearEquiv.finrank_eq heq

/-- Character of `prodFDRep` is the sum of characters. -/
lemma character_prodFDRep {G : Type} [Group G] (ρ₁ ρ₂ : FDRep ℂ G) (g : G) :
    (prodFDRep ρ₁ ρ₂).character g = ρ₁.character g + ρ₂.character g := by
  have h := LinearMap.congr_fun (LinearMap.trace_prodMap ℂ ρ₁ ρ₂) (ρ₁.ρ g, ρ₂.ρ g)
  have hmap : (prodFDRep ρ₁ ρ₂).ρ g = (ρ₁.ρ g).prodMap (ρ₂.ρ g) := by
    ext ⟨x, y⟩; rfl
  change LinearMap.trace ℂ (ρ₁ × ρ₂) ((prodFDRep ρ₁ ρ₂).ρ g) =
    LinearMap.trace ℂ ρ₁ (ρ₁.ρ g) + LinearMap.trace ℂ ρ₂ (ρ₂.ρ g)
  rw [hmap]
  simpa using h

/-- Character is invariant under `FDRep` isomorphism. -/
lemma character_iso {G : Type} [Group G] {ρ₁ ρ₂ : FDRep ℂ G} (e : ρ₁ ≅ ρ₂) (g : G) :
    ρ₁.character g = ρ₂.character g := by
  have hc := FDRep.Iso.conj_ρ e g
  change LinearMap.trace ℂ ρ₁ (ρ₁.ρ g) = LinearMap.trace ℂ ρ₂ (ρ₂.ρ g)
  rw [hc]
  exact (LinearMap.trace_conj' (ρ₁.ρ g) (FDRep.isoToLinearEquiv e)).symm

/-! ### Part 2: Elementary Cyclic Spanning of Complex Class Functions (Theorem 2.6) -/

/-- Underlying function of conjugation averaging. -/
noncomputable def avgConjFun {G : Type} [Group G] [Fintype G] (φ : G → ℂ) (g : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, φ (x * g * x⁻¹)

/-- Conjugation-averaging projection `(G → ℂ) →ₗ[ℂ] ClassFunction G`. -/
noncomputable def avgConj {G : Type} [Group G] [Fintype G] : (G → ℂ) →ₗ[ℂ] ClassFunction G where
  toFun φ :=
    ⟨avgConjFun φ, fun y g => by
      unfold avgConjFun
      congr 1
      refine Fintype.sum_equiv (Equiv.mulRight y) _ _ (fun x => ?_)
      have h : x * (y * g * y⁻¹) * x⁻¹ = (x * y) * g * (x * y)⁻¹ := by group
      simp [Equiv.coe_mulRight, h]⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext; funext g
    show avgConjFun (φ₁ + φ₂) g = avgConjFun φ₁ g + avgConjFun φ₂ g
    unfold avgConjFun
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c φ := by
    apply Subtype.ext; funext g
    show avgConjFun (c • φ) g = c * avgConjFun φ g
    unfold avgConjFun
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring

lemma avgConj_classFunction {G : Type} [Group G] [Fintype G] (φ : ClassFunction G) :
    avgConj φ.1 = φ := by
  apply Subtype.ext; funext g
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  show avgConjFun φ.1 g = φ.1 g
  unfold avgConjFun
  have hconst : ∑ x : G, φ.1 (x * g * x⁻¹) = (Fintype.card G : ℂ) * φ.1 g := by
    calc ∑ x : G, φ.1 (x * g * x⁻¹)
        = ∑ _x : G, φ.1 g := Finset.sum_congr rfl fun x _ => φ.2 x g
      _ = (Fintype.card G : ℂ) * φ.1 g := by simp
  rw [hconst, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Order of a generator of a finite cyclic group equals the cardinality of the group. -/
lemma orderOf_eq_card_of_gen {H : Type} [Group H] [Fintype H]
    (a : H) (ha : ∀ u : H, u ∈ Subgroup.zpowers a) : orderOf a = Fintype.card H := by
  have h1 := Nat.card_zpowers a
  have htop : Subgroup.zpowers a = ⊤ := by ext u; simp [ha u]
  rw [htop] at h1
  simpa [Nat.card_eq_fintype_card] using h1.symm

/-- Bijection `ZMod |H| ≃ H` sending `k ↦ a ^ k.val` for a generator `a` of `H`. -/
noncomputable def cyclicCharEquiv {H : Type} [Group H] [Fintype H]
    (a : H) (ha : ∀ u : H, u ∈ Subgroup.zpowers a) : ZMod (Fintype.card H) ≃ H := by
  haveI : NeZero (Fintype.card H) := ⟨Fintype.card_ne_zero⟩
  have hord : orderOf a = Fintype.card H := orderOf_eq_card_of_gen a ha
  refine Equiv.ofBijective (fun k : ZMod (Fintype.card H) => a ^ k.val) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro k₁ k₂ heq
  have h1 : k₁.val < orderOf a := by rw [hord]; exact ZMod.val_lt k₁
  have h2 : k₂.val < orderOf a := by rw [hord]; exact ZMod.val_lt k₂
  have hmod : k₁.val % orderOf a = k₂.val % orderOf a := pow_inj_mod.mp heq
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  exact ZMod.val_injective (Fintype.card H) hmod

lemma cyclicCharEquiv_add {H : Type} [Group H] [Fintype H]
    (a : H) (ha : ∀ u : H, u ∈ Subgroup.zpowers a)
    (k₁ k₂ : ZMod (Fintype.card H)) :
    cyclicCharEquiv a ha (k₁ + k₂) = cyclicCharEquiv a ha k₁ * cyclicCharEquiv a ha k₂ := by
  have _ : NeZero (Fintype.card H) := ⟨Fintype.card_ne_zero⟩
  have hord : orderOf a = Fintype.card H := orderOf_eq_card_of_gen a ha
  change a ^ (k₁ + k₂).val = a ^ k₁.val * a ^ k₂.val
  rw [← pow_add, ZMod.val_add]
  have hmod : a ^ ((k₁.val + k₂.val) % orderOf a) = a ^ (k₁.val + k₂.val) := pow_mod_orderOf a _
  rw [hord] at hmod
  exact hmod

/-- Primitive-root character `χ_j : H →* ℂˣ` on a finite cyclic group `H = ⟨a⟩`. -/
noncomputable def cyclicChar {H : Type} [Group H] [Fintype H]
    (a : H) (ha : ∀ u : H, u ∈ Subgroup.zpowers a) (j : Fin (Fintype.card H)) : H →* ℂˣ :=
  let m := Fintype.card H
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let e := cyclicCharEquiv a ha
  { toFun := fun u =>
      Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (e.symm u).val / m))
        (Complex.exp_ne_zero _)
    map_one' := by
      have _ : NeZero m := ⟨Fintype.card_ne_zero⟩
      have h0 : e.symm 1 = 0 := by
        apply e.injective
        change e (e.symm 1) = a ^ (0 : ZMod m).val
        rw [e.apply_symm_apply, ZMod.val_zero, pow_zero]
      apply Units.ext
      change Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (e.symm 1).val / m) = 1
      rw [h0, ZMod.val_zero]
      simp
    map_mul' := fun u v => by
      have _ : NeZero m := ⟨Fintype.card_ne_zero⟩
      have hadd : e.symm (u * v) = e.symm u + e.symm v := by
        apply e.injective
        rw [e.apply_symm_apply, cyclicCharEquiv_add, e.apply_symm_apply, e.apply_symm_apply]
      apply Units.ext
      change Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (e.symm (u * v)).val / m) =
        Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (e.symm u).val / m) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (e.symm v).val / m)
      rw [hadd, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
      have hdiv_nat := Nat.mod_add_div ((e.symm u).val + (e.symm v).val) m
      have hval_add : (e.symm u + e.symm v).val = ((e.symm u).val + (e.symm v).val) % m :=
        ZMod.val_add _ _
      set q : ℕ := ((e.symm u).val + (e.symm v).val) / m
      have hnat_eq : (e.symm u + e.symm v).val + m * q = (e.symm u).val + (e.symm v).val := by
        rw [hval_add]; exact hdiv_nat
      have hC_eq : ((e.symm u + e.symm v).val : ℂ) =
          ((e.symm u).val : ℂ) + ((e.symm v).val : ℂ) - (m : ℂ) * (q : ℂ) := by
        have h := congrArg (Nat.cast (R := ℂ)) hnat_eq
        push_cast at h
        linear_combination h
      refine ⟨-(((j : ℕ) * q : ℕ) : ℤ), ?_⟩
      rw [hC_eq]
      push_cast
      field_simp [hm]
      ring }

/-- **Theorem 2.6 (Class-Function Spanning)** (`thm:brauer-assembly`): any `ℂ`-linear functional
on `ClassFunction G` vanishing on all cyclic subgroup inductions `Ind_H^G χ` vanishes identically. -/
theorem cyclic_class_function_spanning_proof
    {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (Δ : ClassFunction G →ₗ[ℂ] ℂ)
    (hcyc : ∀ (H : Subgroup G) [IsCyclic H] [DecidablePred (· ∈ H)] (χ : H →* ℂˣ),
      Δ (inducedClassFunCF H χ) = 0) :
    Δ = 0 := by
  let c : G → ℂ := fun g => Δ (avgConj (Pi.single g (1 : ℂ)))
  have hc_conj : ∀ y g : G, c (y * g * y⁻¹) = c g := by
    intro y g
    dsimp only [c]
    congr 1
    apply Subtype.ext; funext z
    show avgConjFun (Pi.single (y * g * y⁻¹) (1 : ℂ)) z = avgConjFun (Pi.single g (1 : ℂ)) z
    unfold avgConjFun
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ (fun x => ?_)
    have hiff : x * z * x⁻¹ = y * g * y⁻¹ ↔ (y⁻¹ * x) * z * (y⁻¹ * x)⁻¹ = g := by
      constructor <;> intro h
      · calc (y⁻¹ * x) * z * (y⁻¹ * x)⁻¹ = y⁻¹ * (x * z * x⁻¹) * y := by group
          _ = y⁻¹ * (y * g * y⁻¹) * y := by rw [h]
          _ = g := by group
      · calc x * z * x⁻¹ = y * ((y⁻¹ * x) * z * (y⁻¹ * x)⁻¹) * y⁻¹ := by group
          _ = y * g * y⁻¹ := by rw [h]
    simp only [Equiv.coe_mulLeft, Pi.single_apply, hiff]
  have hdelta : ∀ φ : ClassFunction G, Δ φ = ∑ g : G, φ.1 g * c g := by
    intro φ
    have hphi : φ = ∑ g : G, φ.1 g • avgConj (Pi.single g (1 : ℂ)) := by
      have hsum_map : (∑ g : G, φ.1 g • avgConj (Pi.single g (1 : ℂ))) =
          avgConj (∑ g : G, φ.1 g • Pi.single g (1 : ℂ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun g _ => (map_smul avgConj _ _).symm
      rw [hsum_map]
      conv_lhs => rw [← avgConj_classFunction φ]
      congr 1
      funext z
      simp [Pi.single_apply]
    conv_lhs => rw [hphi]
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, smul_eq_mul]
  have hc_zero : ∀ g₀ : G, c g₀ = 0 := by
    intro g₀
    classical
    let H : Subgroup G := Subgroup.zpowers g₀
    have _ : IsCyclic H := Subgroup.isCyclic_zpowers g₀
    have hsum_char : ∀ χ : H →* ℂˣ, ∑ u : H, (χ u : ℂ) * c (u : G) = 0 := by
      intro χ
      have h0 : ∑ g : G, inducedClassFun H χ g * c g = 0 := by
        simpa [inducedClassFunCF] using (hdelta (inducedClassFunCF H χ)).symm.trans (hcyc H χ)
      have hswap : ∑ g : G, inducedClassFun H χ g * c g =
          (Fintype.card H : ℂ)⁻¹ * ((Fintype.card G : ℂ) * ∑ u : H, (χ u : ℂ) * c (u : G)) := by
        unfold inducedClassFun
        have hpull : ∑ g : G,
            ((Fintype.card H : ℂ)⁻¹ *
              ∑ x : G, if h : x * g * x⁻¹ ∈ H then (χ ⟨x * g * x⁻¹, h⟩ : ℂ) else 0) * c g =
            (Fintype.card H : ℂ)⁻¹ *
              ∑ g : G, (∑ x : G, if h : x * g * x⁻¹ ∈ H then (χ ⟨x * g * x⁻¹, h⟩ : ℂ) else 0) * c g := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => by ring
        rw [hpull]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ x : G,
            ∑ g : G, (if h : x * g * x⁻¹ ∈ H then (χ ⟨x * g * x⁻¹, h⟩ : ℂ) else 0) * c g =
              ∑ u : H, (χ u : ℂ) * c (u : G) := by
          intro x
          let eConj : G ≃ G :=
            { toFun := fun g => x * g * x⁻¹
              invFun := fun w => x⁻¹ * w * x
              left_inv := fun g => by group
              right_inv := fun w => by group }
          calc ∑ g : G, (if h : x * g * x⁻¹ ∈ H then (χ ⟨x * g * x⁻¹, h⟩ : ℂ) else 0) * c g
              = ∑ w : G, (if h : w ∈ H then (χ ⟨w, h⟩ : ℂ) else 0) * c (x⁻¹ * w * x) := by
                refine Fintype.sum_equiv eConj _ _ (fun g => ?_)
                have : x⁻¹ * (x * g * x⁻¹) * x = g := by group
                simp [eConj, this]
            _ = ∑ w : G, if h : w ∈ H then (χ ⟨w, h⟩ : ℂ) * c w else 0 := by
                refine Finset.sum_congr rfl fun w _ => ?_
                have hcw : c (x⁻¹ * w * x) = c w := by
                  simpa using hc_conj x⁻¹ w
                split_ifs <;> simp [hcw]
            _ = ∑ w ∈ Finset.univ.filter (· ∈ H),
                  if h : w ∈ H then (χ ⟨w, h⟩ : ℂ) * c w else 0 := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun w _ => ?_
                split_ifs <;> rfl
            _ = ∑ u : H, (χ u : ℂ) * c (u : G) := by
                symm
                refine Finset.sum_bij (fun (u : H) _ => (u : G))
                  (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun u _ => by simp only [u.2, ↓reduceDIte, Subtype.coe_eta])
        calc ∑ x : G, ∑ g : G,
              (if h : x * g * x⁻¹ ∈ H then (χ ⟨x * g * x⁻¹, h⟩ : ℂ) else 0) * c g
            = ∑ _x : G, ∑ u : H, (χ u : ℂ) * c (u : G) :=
              Finset.sum_congr rfl fun x _ => hinner x
          _ = (Fintype.card G : ℂ) * ∑ u : H, (χ u : ℂ) * c (u : G) := by
              rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]
      rw [hswap] at h0
      have hH : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hcoef : (Fintype.card H : ℂ)⁻¹ * (Fintype.card G : ℂ) ≠ 0 :=
        mul_ne_zero (inv_ne_zero hH) hG
      rw [← mul_assoc] at h0
      exact (mul_eq_zero.mp h0).resolve_left hcoef
    let a : H := ⟨g₀, Subgroup.mem_zpowers g₀⟩
    have ha : ∀ u : H, u ∈ Subgroup.zpowers a := by
      intro ⟨u, hu⟩
      rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, by ext; simp [a]⟩
    let m := Fintype.card H
    have _ : NeZero m := ⟨Fintype.card_ne_zero⟩
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let e := cyclicCharEquiv a ha
    have htotal : ∑ j : Fin m, (cyclicChar a ha j a : ℂ)⁻¹ *
        ∑ u : H, (cyclicChar a ha j u : ℂ) * c (u : G) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hsum_char (cyclicChar a ha j), mul_zero]
    have hreord : ∑ j : Fin m, (cyclicChar a ha j a : ℂ)⁻¹ *
        ∑ u : H, (cyclicChar a ha j u : ℂ) * c (u : G) =
        ∑ u : H, (∑ j : Fin m, ((cyclicChar a ha j a : ℂ)⁻¹ * (cyclicChar a ha j u : ℂ))) *
          c (u : G) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hreord] at htotal
    have hortho : ∀ u : H,
        ∑ j : Fin m, ((cyclicChar a ha j a : ℂ)⁻¹ * (cyclicChar a ha j u : ℂ)) =
          if u = a then (m : ℂ) else 0 := by
      intro u
      by_cases hua : u = a
      · subst hua
        simp [m]
      · simp only [hua, ↓reduceIte]
        let k : ZMod m := e.symm u - e.symm a
        have hk_ne : k ≠ 0 := by
          intro h0
          apply hua
          have : e.symm u = e.symm a := sub_eq_zero.mp h0
          exact e.symm.injective this
        let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ))
        have hw_pow : ∀ j : Fin m,
            (cyclicChar a ha j a : ℂ)⁻¹ * (cyclicChar a ha j u : ℂ) = w ^ (j : ℕ) := by
          intro j
          change (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (e.symm a).val / m))⁻¹ *
              Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (e.symm u).val / m) = w ^ (j : ℕ)
          rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_nat_mul]
          rw [Complex.exp_eq_exp_iff_exists_int]
          have hdvd : (m : ℤ) ∣ ((e.symm u).val : ℤ) - ((e.symm a).val : ℤ) - (k.val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            simp [k]
          rcases hdvd with ⟨q, hq⟩
          refine ⟨(j : ℕ) * q, ?_⟩
          have hqC : ((e.symm u).val : ℂ) - ((e.symm a).val : ℂ) =
              (k.val : ℂ) + (m : ℂ) * (q : ℂ) := by
            have := congrArg (Int.cast (R := ℂ)) hq
            push_cast at this
            linear_combination this
          have hgoal : -(2 * Real.pi * Complex.I * (j : ℕ) * (e.symm a).val / m) +
              2 * Real.pi * Complex.I * (j : ℕ) * (e.symm u).val / m =
              2 * Real.pi * Complex.I * (j : ℕ) * ((e.symm u).val - (e.symm a).val) / m := by
            ring
          rw [hgoal, hqC]
          push_cast
          field_simp [hm]
        have hw_ne : w ≠ 1 := by
          intro hw1
          rw [Complex.exp_eq_one_iff] at hw1
          rcases hw1 with ⟨q, hq⟩
          have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hkq : (k.val : ℂ) = (q : ℂ) * (m : ℂ) := by
            have h1 : 2 * Real.pi * Complex.I * ((k.val : ℂ) / m) =
                2 * Real.pi * Complex.I * (q : ℂ) := by
              linear_combination hq
            have h2 := mul_left_cancel₀ hpi h1
            field_simp [hm] at h2
            linear_combination h2
          have hkq_int : (k.val : ℤ) = q * (m : ℤ) := by
            exact_mod_cast hkq
          have hk0 : k = 0 := by
            rw [← ZMod.natCast_zmod_val k]
            have : ((k.val : ℤ) : ZMod m) = 0 := by
              rw [hkq_int]; push_cast; simp
            simpa using this
          exact hk_ne hk0
        have hw_m : w ^ m = 1 := by
          rw [← Complex.exp_nat_mul]
          rw [Complex.exp_eq_one_iff]
          refine ⟨(k.val : ℤ), ?_⟩
          push_cast
          field_simp [hm]
        simp_rw [hw_pow]
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => w ^ j) m, geom_sum_eq hw_ne, hw_m, sub_self,
          zero_div]
    simp_rw [hortho] at htotal
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htotal
    exact (mul_eq_zero.mp htotal).resolve_left hm
  ext φ
  rw [hdelta]
  simp [hc_zero]

end BSDArtinCMRM
