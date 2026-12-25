-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators ComplexConjugate

/-! ### Core Analytic & Representation-Theoretic Primitives -/

/-- Exact analytic continuation on all of `ℂ` together with exact finite vanishing order `m` at
`s = 1`. Using `analyticOrderAt L 1 = (m : ENat)` guarantees `analyticOrderAt L 1 ≠ ⊤` and hence
rules out identically zero germs (where `analyticOrderNatAt` silently returns `0`). -/
def AnalyticVanishingOrder (L : ℂ → ℂ) (m : ℕ) : Prop :=
  AnalyticOnNhd ℂ L Set.univ ∧ analyticOrderAt L 1 = (m : ENat)

/-- A complex class function on a group `G`: a function `G → ℂ` invariant under conjugation. -/
def ClassFunction (G : Type) [Group G] : Submodule ℂ (G → ℂ) where
  carrier := { f : G → ℂ | ∀ x g : G, f (x * g * x⁻¹) = f g }
  add_mem' hf hg x g := by simp [hf x g, hg x g]
  zero_mem' _ _ := rfl
  smul_mem' c f hf x g := by simp [hf x g]

/-- Every homomorphism `χ : H →* ℂˣ` from a finite group `H` takes values in the `|H|`-th roots
of unity, hence `H →* ℂˣ` is finite. -/
lemma finite_charUnits {H : Type} [Group H] [Finite H] : Finite (H →* ℂˣ) := by
  let _ : Fintype H := Fintype.ofFinite H
  have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
  let n : ℕ+ := ⟨Fintype.card H, hpos⟩
  have hfin : Finite (rootsOfUnity n ℂ) := inferInstance
  let f : (H →* ℂˣ) → (H → rootsOfUnity n ℂ) := fun χ h =>
    ⟨χ h, by
      rw [mem_rootsOfUnity]
      change (χ h) ^ Fintype.card H = 1
      rw [← map_pow, pow_card_eq_one, map_one]⟩
  refine Finite.of_injective f (fun χ₁ χ₂ heq => ?_)
  ext h
  exact congrArg (fun g => ((g h : ℂˣ) : ℂ)) heq

/-- Canonical `Fintype` instance on complex 1-dimensional characters `H →* ℂˣ` of a finite
group `H`. -/
noncomputable instance fintypeCharUnits {H : Type} [Group H] [Finite H] :
    Fintype (H →* ℂˣ) :=
  letI : Finite (H →* ℂˣ) := finite_charUnits
  Fintype.ofFinite (H →* ℂˣ)

/-- The 1-dimensional complex representation attached to a character `χ : H →* ℂˣ`. -/
noncomputable def oneDimRep {H : Type} [Group H] (χ : H →* ℂˣ) : Representation ℂ H ℂ where
  toFun h := (χ h : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]

/-- Function-space induced representation `Ind_H^G τ = { f : G → τ | ∀ h ∈ H, f (h * g) = τ h (f g) }`
with left `G`-action `(g₁ · f) x = f (x * g₁)`. Automatically finite-dimensional for finite `G`. -/
def indSubmodule {G : Type} [Group G] (H : Subgroup G) (τ : FDRep ℂ H) :
    Submodule ℂ (G → τ) where
  carrier := { f : G → τ | ∀ (h : H) (g : G), f ((h : G) * g) = τ.ρ h (f g) }
  add_mem' {f₁ f₂} hf₁ hf₂ h g := by simp [hf₁ h g, hf₂ h g]
  zero_mem' h g := by simp
  smul_mem' c {f} hf h g := by simp [hf h g]

/-- The induced `Representation ℂ G` on `indSubmodule H τ`. -/
noncomputable def indSubgroupRep {G : Type} [Group G]
    (H : Subgroup G) (τ : FDRep ℂ H) : Representation ℂ G (indSubmodule H τ) where
  toFun g₁ :=
    { toFun := fun f =>
        ⟨fun x => f.1 (x * g₁), fun h x => by
          simpa [mul_assoc] using f.2 h (x * g₁)⟩
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [mul_assoc]

/-- The induced `FDRep ℂ G` of a subgroup representation `τ : FDRep ℂ H` for a finite group `G`. -/
noncomputable def indSubgroupFDRep {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (τ : FDRep ℂ H) : FDRep ℂ G :=
  FDRep.of (indSubgroupRep H τ)

/-- The 1-dimensional `FDRep ℂ H` attached to a character `χ : H →* ℂˣ`. -/
noncomputable def oneDimFDRep {H : Type} [Group H] (χ : H →* ℂˣ) : FDRep ℂ H :=
  FDRep.of (oneDimRep χ)

/-- The 1-dimensional trivial complex `FDRep` of a group `G`. -/
noncomputable def trivialFDRep (G : Type) [Group G] : FDRep ℂ G :=
  FDRep.of (Representation.trivial ℂ G ℂ)

/-- Restriction of a finite-dimensional complex representation along a group homomorphism
`φ : H →* G`. -/
noncomputable def resFDRep {H G : Type} [Group H] [Group G] (φ : H →* G) (V : FDRep ℂ G) :
    FDRep ℂ H :=
  FDRep.of (V.ρ.comp φ)

/-- The multiplicity `dim_ℂ Hom_G(ρ, V)` of a finite-dimensional complex representation `ρ`
inside a finite-dimensional complex representation `V`. -/
noncomputable def homMultiplicity {G : Type} [Group G] (ρ V : FDRep ℂ G) : ℕ :=
  Module.finrank ℂ (ρ ⟶ V)

/-- Induced class function `Ind_H^G χ` for a subgroup `H ≤ G` of a finite group `G` and a
1-dimensional character `χ : H →* ℂˣ`. -/
noncomputable def inducedClassFun {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (χ : H →* ℂˣ) : G → ℂ :=
  fun g => ((Fintype.card H : ℂ)⁻¹) *
    ∑ x : G, if h : x * g * x⁻¹ ∈ H then (χ ⟨x * g * x⁻¹, h⟩ : ℂ) else 0

/-- `inducedClassFun H χ` is invariant under conjugation, hence lies in `ClassFunction G`. -/
lemma inducedClassFun_conj {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (χ : H →* ℂˣ) (y g : G) :
    inducedClassFun H χ (y * g * y⁻¹) = inducedClassFun H χ g := by
  unfold inducedClassFun
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight y) _ _ (fun x => ?_)
  have hmul : x * (y * g * y⁻¹) * x⁻¹ = (x * y) * g * (x * y)⁻¹ := by
    simp [mul_assoc]
  simp only [Equiv.coe_mulRight, hmul]
  rfl

/-- The induced class function `Ind_H^G χ` as an element of `ClassFunction G`. -/
noncomputable def inducedClassFunCF {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (χ : H →* ℂˣ) : ClassFunction G :=
  ⟨inducedClassFun H χ, inducedClassFun_conj H χ⟩

/-- The character of an `FDRep ℂ G` as an element of `ClassFunction G`. -/
noncomputable def characterCF {G : Type} [Group G] (ρ : FDRep ℂ G) : ClassFunction G :=
  ⟨FDRep.character ρ, fun x g => by
    have h := FDRep.char_conj ρ g x
    simpa [mul_assoc] using h⟩

/-- Direct-sum representation of a finite family of `FDRep ℂ G` objects on the `Pi`-type
`∀ i : ι, V i`. -/
noncomputable def piFDRep {G ι : Type} [Group G] [Fintype ι] (V : ι → FDRep ℂ G) :
    FDRep ℂ G :=
  FDRep.of
    { toFun := fun g =>
        { toFun := fun v i => (V i).ρ g (v i)
          map_add' := fun u v => by ext i; simp
          map_smul' := fun c v => by ext i; simp }
      map_one' := by ext v i; simp
      map_mul' := fun g₁ g₂ => by ext v i; simp }

/-- Binary direct-sum representation `V ⊕ W` in `FDRep ℂ G`. -/
noncomputable def prodFDRep {G : Type} [Group G] (V W : FDRep ℂ G) : FDRep ℂ G :=
  FDRep.of
    { toFun := fun g =>
        { toFun := fun p => (V.ρ g p.1, W.ρ g p.2)
          map_add' := fun p q => by ext <;> simp
          map_smul' := fun c p => by ext <;> simp }
      map_one' := by ext p <;> simp
      map_mul' := fun g₁ g₂ => by ext p <;> simp }

/-- Helper: two lifts in `G_K` with the same image under `π : G_K →* G_P` act identically on
`ker π`-invariants of a representation `V`. -/
lemma invariants_act_eq_of_map_eq {G_K G_P : Type} [Group G_K] [Group G_P]
    (π : G_K →* G_P) (V : FDRep ℂ G_K) {x₁ x₂ : G_K} (h : π x₁ = π x₂)
    (v : Representation.invariants (V.ρ.comp π.ker.subtype)) :
    V.ρ x₁ v.1 = V.ρ x₂ v.1 := by
  have hker : x₂⁻¹ * x₁ ∈ π.ker := by
    simp [MonoidHom.mem_ker, h]
  have hv : V.ρ (x₂⁻¹ * x₁) v.1 = v.1 := v.2 ⟨x₂⁻¹ * x₁, hker⟩
  calc V.ρ x₁ v.1
      = V.ρ (x₂ * (x₂⁻¹ * x₁)) v.1 := by simp
    _ = V.ρ x₂ (V.ρ (x₂⁻¹ * x₁) v.1) := by rw [map_mul]; rfl
    _ = V.ρ x₂ v.1 := by rw [hv]

/-- Helper linear map for the induced action of `x : G_K` on `ker π`-invariants of `V`. -/
noncomputable def invariantsActMap {G_K G_P : Type} [Group G_K] [Group G_P]
    (π : G_K →* G_P) (V : FDRep ℂ G_K) (x : G_K) :
    Representation.invariants (V.ρ.comp π.ker.subtype) →ₗ[ℂ]
      Representation.invariants (V.ρ.comp π.ker.subtype) where
  toFun v :=
    ⟨V.ρ x v.1, fun k => by
      have hk : π (k : G_K) = 1 := k.2
      have hconj : x⁻¹ * (k : G_K) * x ∈ π.ker := by
        simp [MonoidHom.mem_ker, hk]
      have hv : V.ρ (x⁻¹ * (k : G_K) * x) v.1 = v.1 := v.2 ⟨x⁻¹ * (k : G_K) * x, hconj⟩
      change V.ρ (k : G_K) (V.ρ x v.1) = V.ρ x v.1
      calc V.ρ (k : G_K) (V.ρ x v.1)
          = V.ρ ((k : G_K) * x) v.1 := by rw [map_mul]; rfl
        _ = V.ρ (x * (x⁻¹ * (k : G_K) * x)) v.1 := by simp [mul_assoc]
        _ = V.ρ x (V.ρ (x⁻¹ * (k : G_K) * x) v.1) := by rw [map_mul]; rfl
        _ = V.ρ x v.1 := by rw [hv]⟩
  map_add' u v := Subtype.ext ((V.ρ x).map_add u.1 v.1)
  map_smul' c v := Subtype.ext ((V.ρ x).map_smul c v.1)

/-- Canonical `G_P`-representation on the `ker π`-invariants `V^{ker π}` for a surjective group
homomorphism `π : G_K →* G_P` (models `A(P) ⊗ ℂ = (A(K) ⊗ ℂ)^{Gal(K/P)}` in Lemma 2.1(iv)). -/
noncomputable def invariantsFDRep {G_K G_P : Type} [Group G_K] [Group G_P]
    (π : G_K →* G_P) (hsurj : Function.Surjective π) (V : FDRep ℂ G_K) : FDRep ℂ G_P :=
  FDRep.of
    ({ toFun := fun g => invariantsActMap π V (Classical.choose (hsurj g))
       map_one' := by
         ext v
         change V.ρ (Classical.choose (hsurj 1)) v.1 = v.1
         have h := invariants_act_eq_of_map_eq π V
           ((Classical.choose_spec (hsurj 1)).trans (map_one π).symm) v
         simpa using h
       map_mul' := fun g₁ g₂ => by
         ext v
         set x₁₂ := Classical.choose (hsurj (g₁ * g₂))
         set x₁ := Classical.choose (hsurj g₁)
         set x₂ := Classical.choose (hsurj g₂)
         have hmap : π x₁₂ = π (x₁ * x₂) := by
           rw [Classical.choose_spec (hsurj (g₁ * g₂)), map_mul,
             Classical.choose_spec (hsurj g₁), Classical.choose_spec (hsurj g₂)]
         have h := invariants_act_eq_of_map_eq π V hmap v
         simpa [invariantsActMap, map_mul] using h } :
      Representation ℂ G_P (Representation.invariants (V.ρ.comp π.ker.subtype)))

/-- Complex base change `ℂ ⊗_E W` of an `E`-representation given `[Algebra E ℂ]`. -/
noncomputable def baseChangeRepAlg {E G W : Type} [Field E] [Algebra E ℂ] [Group G]
    [AddCommGroup W] [Module E W] (ρE : Representation E G W) :
    Representation ℂ G (TensorProduct E ℂ W) where
  toFun g := LinearMap.baseChange ℂ (ρE g)
  map_one' := by
    apply LinearMap.restrictScalars_injective E
    apply TensorProduct.ext'
    intro c w
    simp
  map_mul' g₁ g₂ := by
    apply LinearMap.restrictScalars_injective E
    apply TensorProduct.ext'
    intro c w
    simp [LinearMap.baseChange_tmul, map_mul]

/-- Complex base change `FDRep ℂ G` of a finite-dimensional `E`-representation along `σ : E →+* ℂ`
(models `V_{K,σ} = (A(K) ⊗ ℚ) ⊗_{E,σ} ℂ` in Section 2.1). -/
noncomputable def baseChangeFDRep {E G W : Type} [Field E] [Group G]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (σ : E →+* ℂ) (ρE : Representation E G W) : FDRep ℂ G :=
  letI : Algebra E ℂ := σ.toAlgebra
  FDRep.of (baseChangeRepAlg ρE)

/-- Complex base change `ℂ ⊗_ℚ W` of a finite-dimensional `ℚ`-representation using the canonical
`Algebra ℚ ℂ` instance (models `A(K) ⊗_ℤ ℂ` in Theorem 1.1 and Theorem 2.4). -/
noncomputable def ratBaseChangeFDRep {G W : Type} [Group G]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (ρQ : Representation ℚ G W) : FDRep ℂ G :=
  FDRep.of (baseChangeRepAlg ρQ)

/-- Subrepresentation over `ℚ` on the range of an `H₁`-invariant `ℚ`-linear projection `p`. -/
noncomputable def idempotentRangeRepQ {H : Type} [Group H] {W : Type}
    [AddCommGroup W] [Module ℚ W]
    (ρQ : Representation ℚ H W) (H₁ : Subgroup H) (p : Module.End ℚ W)
    (hp_comm : ∀ (h : H₁) (w : W), ρQ (h : H) (p w) = p (ρQ (h : H) w)) :
    Representation ℚ H₁ (LinearMap.range p) where
  toFun h :=
    { toFun := fun x =>
        ⟨ρQ (h : H) x.1, by
          rcases x.2 with ⟨w, hw⟩
          refine ⟨ρQ (h : H) w, ?_⟩
          rw [← hp_comm h w, hw]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  map_one' := by ext ⟨x, hx⟩; simp
  map_mul' h₁ h₂ := by ext ⟨x, hx⟩; simp [map_mul]

/-- Characters of `H` trivial on a subgroup `H₀ ≤ H` (inflated characters of `H / H₀`). -/
abbrev QuotChars {H : Type} [Group H] (H₀ : Subgroup H) : Type :=
  { η : H →* ℂˣ // ∀ h ∈ H₀, η h = 1 }

noncomputable instance fintypeQuotChars {H : Type} [Group H] [Finite H] (H₀ : Subgroup H) :
    Fintype (QuotChars H₀) := by
  classical
  dsimp [QuotChars]
  infer_instance

/-- Existence of a `ℂ`-linear `η`-twisted intertwiner `α : V ≃ₗ[ℂ] V` satisfying
`h · (α v) = η(h) · α(h · v)` (models multiplication by `z_η` in Theorem 2.4 Step 2 and by
imaginary `α ∈ Mˣ` with `ᾱ = -α` in Theorem 2.6(ii)). -/
def HasTwistedAut {H : Type} [Group H] (V : FDRep ℂ H) (η : H →* ℂˣ) : Prop :=
  ∃ α : V ≃ₗ[ℂ] V, ∀ (h : H) (v : V), V.ρ h (α v) = (η h : ℂ) • α (V.ρ h v)

/-- Tensor-product complex representation `V ⊗_ℂ W` with diagonal `G`-action. -/
noncomputable def tensorRep {G : Type} [Group G] (V W : FDRep ℂ G) :
    Representation ℂ G (TensorProduct ℂ V W) where
  toFun g := TensorProduct.map (V.ρ g) (W.ρ g)
  map_one' := by
    apply TensorProduct.ext'
    intro v w
    simp
  map_mul' g₁ g₂ := by
    apply TensorProduct.ext'
    intro v w
    simp

/-- Tensor-product `FDRep ℂ G` of two finite-dimensional complex `G`-representations. -/
noncomputable def tensorFDRep {G : Type} [Group G] (V W : FDRep ℂ G) : FDRep ℂ G :=
  FDRep.of (tensorRep V W)

/-- Contragredient (dual) complex representation `V^∨ = Hom_ℂ(V, ℂ)` with
`(g · φ)(v) = φ(g⁻¹ · v)`. -/
noncomputable def dualRep {G : Type} [Group G] (V : FDRep ℂ G) :
    Representation ℂ G (Module.Dual ℂ V) where
  toFun g := (V.ρ g⁻¹).dualMap
  map_one' := by ext φ v; simp
  map_mul' g₁ g₂ := by ext φ v; simp [mul_inv_rev]

/-- Contragredient (dual) `FDRep ℂ G` of a finite-dimensional complex `G`-representation. -/
noncomputable def dualFDRep {G : Type} [Group G] (V : FDRep ℂ G) : FDRep ℂ G :=
  FDRep.of (dualRep V)

/-- Local Frobenius / inertia Euler-product data for a family of Artin-twisted `L`-functions over a
group `G`: at each place `v`, a residue cardinality `q v > 1`, an arbitrary (in general infinite)
local Weil / decomposition group `Decomp v` with normal inertia subgroup `inertia v`, a Frobenius
element `frob v` (not constrained to finite order, allowing weight-1 eigenvalues `|α| = √q_v`), a
homomorphism `toG v : Decomp v →* G`, and a local finite-dimensional complex `Decomp v`-module
`localV v` (modeling the monodromy kernel `ker(N_v)` on `H¹_ét(A_F̄, ℚ_ℓ)` or its `σ`-component). -/
structure LocalEulerData (G : Type) [Group G] where
  Place : Type
  q : Place → ℝ
  hq : ∀ v, 1 < q v
  Decomp : Place → Type
  [instGroupD : ∀ v, Group (Decomp v)]
  inertia : ∀ v, Subgroup (Decomp v)
  [instNormalI : ∀ v, (inertia v).Normal]
  frob : ∀ v, Decomp v
  toG : ∀ v, Decomp v →* G
  localV : ∀ v, FDRep ℂ (Decomp v)

attribute [instance] LocalEulerData.instGroupD LocalEulerData.instNormalI

/-- Positive rational-integer denominator clearing predicate for a subring `𝒪 : Subring E`
(e.g. `𝒪_E` or the finite-index suborder `E ∩ End_B(A)` in Proposition 6.4): every `x : E` has a
positive rational integer `d : ℕ` with `(d : E) * x ∈ 𝒪`. -/
def HasIntDenominators {E : Type} [Field E] (𝒪 : Subring E) : Prop :=
  ∀ x : E, ∃ d : ℕ, 0 < d ∧ (d : E) * x ∈ 𝒪

/-- Inertia-invariant subspace `(V_v ⊗_ℂ (ρ|_{D_v})^∨)^{I_v}` at place `v`, formed by tensoring
the local monodromy kernel `V_v` with the restricted dual twist `(ρ|_{D_v})^∨` BEFORE taking
`I_v`-invariants (Section 2.1, local Euler factor definition). -/
noncomputable def localInvSpace {G : Type} [Group G] (D : LocalEulerData G) (v : D.Place)
    (ρ : FDRep ℂ G) :
    Submodule ℂ (TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))) :=
  Representation.invariants
    ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ.comp (D.inertia v).subtype)

/-- Frobenius endomorphism induced by `D.frob v` on `localInvSpace D v ρ`. -/
noncomputable def localFrobEndo {G : Type} [Group G] (D : LocalEulerData G) (v : D.Place)
    (ρ : FDRep ℂ G) : Module.End ℂ (localInvSpace D v ρ) where
  toFun x :=
    ⟨(tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ (D.frob v) x.1, fun k => by
      have hconj : (D.frob v)⁻¹ * (k : D.Decomp v) * D.frob v ∈ D.inertia v := by
        simpa [mul_assoc] using (D.instNormalI v).conj_mem k.1 k.2 (D.frob v)⁻¹
      have hx : (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ
          ((D.frob v)⁻¹ * (k : D.Decomp v) * D.frob v) x.1 = x.1 :=
        x.2 ⟨(D.frob v)⁻¹ * (k : D.Decomp v) * D.frob v, hconj⟩
      change (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ (k : D.Decomp v)
          ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ (D.frob v) x.1) =
        (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ (D.frob v) x.1
      calc (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ (k : D.Decomp v)
            ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ (D.frob v) x.1)
          = (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ
              ((k : D.Decomp v) * D.frob v) x.1 := by
              rw [map_mul]; rfl
        _ = (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ
              (D.frob v * ((D.frob v)⁻¹ * (k : D.Decomp v) * D.frob v)) x.1 := by
              simp [mul_assoc]
        _ = (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ (D.frob v)
              ((tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ
                ((D.frob v)⁻¹ * (k : D.Decomp v) * D.frob v) x.1) := by
              rw [map_mul]; rfl
        _ = (tensorFDRep (D.localV v) (dualFDRep (resFDRep (D.toG v) ρ))).ρ (D.frob v) x.1 := by
              rw [hx]⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

/-- Local Euler factor `det(I - q_v^{-s} Frob_v | (V_v ⊗ (ρ|_{D_v})^∨)^{I_v})⁻¹` at place `v`. -/
noncomputable def localEulerFactor {G : Type} [Group G] (D : LocalEulerData G) (v : D.Place)
    (ρ : FDRep ℂ G) (s : ℂ) : ℂ :=
  (LinearMap.det (LinearMap.id - ((D.q v : ℝ) : ℂ) ^ (-s) • localFrobEndo D v ρ))⁻¹

/-- Right-half-plane Euler product representation `L(ρ, s) = ∏_v localEulerFactor D v ρ s` for
`Re s > 3/2`. -/
def HasEulerProduct {G : Type} [Group G] (D : LocalEulerData G)
    (L : FDRep ℂ G → (ℂ → ℂ)) : Prop :=
  ∀ (ρ : FDRep ℂ G) (s : ℂ), (3 / 2 : ℝ) < s.re →
    HasProd (fun v : D.Place => localEulerFactor D v ρ s) (L ρ s)

/-! ### Pure Algebraic Primitives for Sections 2–6 -/

/-- A number field `F` is totally real or CM. -/
def IsTotallyRealOrCM (F : Type) [Field F] [CharZero F] : Prop :=
  NumberField.IsTotallyReal F ∨ NumberField.IsCMField F

/-- Positivity of an `ℝ`-algebra involution `dag` on `Fin g → ℂ` with respect to the
componentwise real trace form `x ↦ Re ∑ i, x i * (dag x) i`. -/
def HasPositiveTraceInvolution {g : ℕ} (dag : (Fin g → ℂ) ≃ₐ[ℝ] (Fin g → ℂ)) : Prop :=
  (∀ x, dag (dag x) = x) ∧
    (∀ x : Fin g → ℂ, x ≠ 0 → 0 < ∑ i : Fin g, (x i * dag x i).re)

/-- The trace Gram matrix `G_{ij} = Tr_{E/ℚ}(b_i b_j)` of a `ℚ`-basis `b` of a number field `E`. -/
noncomputable def traceGramMatrix {E : Type} [Field E] [NumberField E] {g : ℕ}
    (b : Module.Basis (Fin g) ℚ E) : Matrix (Fin g) (Fin g) ℚ :=
  fun i j => Algebra.trace ℚ E (b i * b j)

/-- Exact inverse trace-Gram averaged polarization form of Remark 2.5(a):
`B'(u, v) = ∑ i, ∑ j, (G⁻¹)_{ij} * B(b_i • u, b_j • v)`. -/
noncomputable def traceGramPolarization {E V : Type} [Field E] [NumberField E] {g : ℕ}
    (b : Module.Basis (Fin g) ℚ E)
    [AddCommGroup V] [Module ℚ V] [Module E V] [IsScalarTower ℚ E V]
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) : V →ₗ[ℚ] V →ₗ[ℚ] ℚ where
  toFun u :=
    { toFun := fun v =>
        ∑ i : Fin g, ∑ j : Fin g, (traceGramMatrix b)⁻¹ i j * B (b i • u) (b j • v)
      map_add' := fun v₁ v₂ => by
        simp_rw [smul_add, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsm : b j • (c • v) = c • (b j • v) := by
          rw [smul_comm]
        rw [hsm, map_smul, smul_eq_mul]
        ring }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    simp_rw [smul_add, map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsm : b i • (c • u) = c • (b i • u) := by
      rw [smul_comm]
    rw [hsm, B.map_smul c (b i • u), LinearMap.smul_apply, smul_eq_mul]
    ring

/-- Exact `2 × 2` transvection exchange matrix `R₀` from Proposition 3.5:
`R₀ = (I - d E₁₂)(I + d E₂₁)(I - d E₁₂)` over any commutative ring `R`. -/
def exchangeMatrixR0 {R : Type*} [CommRing R] (d : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, -d; 0, 1] * !![1, 0; d, 1] * !![1, -d; 0, 1]

/-- Falling factorial `x (x - 1) ⋯ (x - (m - 1))` on `ℝ`, used in Lemma 4.3 (`sc:volume`)
to prove integrality of `b_S / q`. -/
def fallingFact (x : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (x - (j : ℝ))

/-- The complex archimedean gamma factor `Γ_ℂ(s) = 2 (2π)^{-s} Γ(s)` in arithmetic normalization
(Lemma 2.1(ii)). -/
noncomputable def gammaC (s : ℂ) : ℂ :=
  2 * ((2 * Real.pi : ℂ) ^ (-s)) * Complex.Gamma s

/-- The `(Fin f × Fin n)` cyclic block shift matrix `C_f(A)` defined by rows: row block `k`
(`k + 1 < f`) reads input block `k + 1` via `I_n`, and the last row block `f - 1` reads input
block `0` via `A` (Lemma 2.1(iii)). -/
def cyclicBlockMatrix (f : ℕ) [NeZero f] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin f × Fin n) (Fin f × Fin n) ℂ :=
  fun p q =>
    if p.1.val + 1 < f then
      if q.1.val = p.1.val + 1 then (1 : Matrix (Fin n) (Fin n) ℂ) p.2 q.2 else 0
    else
      if q.1.val = 0 then A p.2 q.2 else 0

/-- The cyclic block-shift `ℂ`-linear endomorphism `C_f(T)` on `Fin f → U` attached to a
`ℂ`-linear endomorphism `T : Module.End ℂ U` and a residue degree `f ≥ 1`:
coordinate `k` (`k + 1 < f`) reads coordinate `k + 1`, and the last coordinate `f - 1` applies `T`
to coordinate `0`. In any basis of `U`, its matrix is `cyclicBlockMatrix f A`. -/
def cyclicShiftEndo (f : ℕ) [NeZero f] {U : Type*} [AddCommGroup U] [Module ℂ U]
    (T : Module.End ℂ U) : Module.End ℂ (Fin f → U) where
  toFun v k :=
    if h : k.val + 1 < f then v ⟨k.val + 1, h⟩
    else T (v ⟨0, NeZero.pos f⟩)
  map_add' u v := by
    ext k
    dsimp only [Pi.add_apply]
    split_ifs <;> simp [map_add]
  map_smul' c v := by
    ext k
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [map_smul]

/-- Local Frobenius cyclic-block decomposition relating a combined `LocalEulerData G_tot`
(evaluated at `ρ_tot`) to a finite family `i : ι` of factor `LocalEulerData (G_i i)`
(evaluated at `ρ_i i`) via finite place fibers `π i : (D_i i).Place → D_tot.Place` and
residue degrees `f i w ≥ 1` satisfying `(D_i i).q w = (D_tot.q (π i w)) ^ (f i w)`
(Lemma 2.1(iii)–(iv)). -/
def HasLocalBlockDecomp {ι G_tot : Type} [Fintype ι] [Group G_tot]
    (D_tot : LocalEulerData G_tot) (ρ_tot : FDRep ℂ G_tot)
    (G_i : ι → Type) [∀ i, Group (G_i i)]
    (D_i : ∀ i, LocalEulerData (G_i i)) (ρ_i : ∀ i, FDRep ℂ (G_i i)) : Prop :=
  ∃ (π : ∀ i : ι, (D_i i).Place → D_tot.Place)
    (hfin : ∀ i v, Fintype {w : (D_i i).Place // π i w = v})
    (f : ∀ i : ι, (D_i i).Place → ℕ)
    (hf : ∀ i w, NeZero (f i w)),
    (∀ (i : ι) (w : (D_i i).Place), (D_i i).q w = (D_tot.q (π i w)) ^ (f i w)) ∧
    (∀ v : D_tot.Place,
      let _ : ∀ i, Fintype {w : (D_i i).Place // π i w = v} := fun i => hfin i v
      let _ : ∀ i w, NeZero (f i w) := hf
      ∃ e : localInvSpace D_tot v ρ_tot ≃ₗ[ℂ]
          (∀ p : (Σ i : ι, {w : (D_i i).Place // π i w = v}),
            Fin (f p.1 p.2.1) → localInvSpace (D_i p.1) p.2.1 (ρ_i p.1)),
        ∀ (x : localInvSpace D_tot v ρ_tot)
          (p : Σ i : ι, {w : (D_i i).Place // π i w = v}),
          e (localFrobEndo D_tot v ρ_tot x) p =
            cyclicShiftEndo (f p.1 p.2.1) (localFrobEndo (D_i p.1) p.2.1 (ρ_i p.1)) (e x p))

/-- The `dag`-fixed subfield `E' = { x : M' | dag x = x }` of a `ℚ`-algebra involution
`dag : M' ≃ₐ[ℚ] M'` (Theorem 2.4 Step 3). -/
def fixedSubfieldOfInvolution {M' : Type} [Field M'] [Algebra ℚ M'] (dag : M' ≃ₐ[ℚ] M') :
    Subfield M' where
  carrier := { x : M' | dag x = x }
  mul_mem' {a b} ha hb := by change dag (a * b) = a * b; rw [map_mul, ha, hb]
  one_mem' := map_one dag
  add_mem' {a b} ha hb := by change dag (a + b) = a + b; rw [map_add, ha, hb]
  zero_mem' := map_zero dag
  neg_mem' {a} ha := by change dag (-a) = -a; rw [map_neg, ha]
  inv_mem' {a} ha := by change dag a⁻¹ = a⁻¹; rw [map_inv₀, ha]

/-- The `ℝ`-algebra automorphism `id_ℝ ⊗ dag` on `ℝ ⊗_ℚ M'` attached to a `ℚ`-algebra involution
`dag : M' ≃ₐ[ℚ] M'` (works for any `ℚ`-algebra ring `M'`). -/
noncomputable def baseChangeInvolutionR {M' : Type} [Ring M'] [Algebra ℚ M'] (dag : M' ≃ₐ[ℚ] M')
    (hdag_inv : ∀ x : M', dag (dag x) = x) :
    TensorProduct ℚ ℝ M' ≃ₐ[ℝ] TensorProduct ℚ ℝ M' := by
  let f : TensorProduct ℚ ℝ M' →ₐ[ℚ] TensorProduct ℚ ℝ M' :=
    Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) dag.toAlgHom
  have hf_inv : ∀ z : TensorProduct ℚ ℝ M', f (f z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r x =>
      change (r : ℝ) ⊗ₜ[ℚ] dag (dag x) = r ⊗ₜ[ℚ] x
      rw [hdag_inv x]
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  exact
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      map_mul' := f.map_mul
      map_add' := f.map_add
      commutes' := fun r => by
        change f (r ⊗ₜ[ℚ] (1 : M')) = r ⊗ₜ[ℚ] (1 : M')
        simp [f] }

/-- Transport of a `ℚ`-algebra involution `dag : M' ≃ₐ[ℚ] M'` along an `ℝ`-algebra isomorphism
`φ : ℝ ⊗_ℚ M' ≃ₐ[ℝ] (Fin g → ℂ)`. -/
noncomputable def transportedRealInvolution {M' : Type} [Ring M'] [Algebra ℚ M'] {g : ℕ}
    (dag : M' ≃ₐ[ℚ] M') (hdag_inv : ∀ x : M', dag (dag x) = x)
    (φ : TensorProduct ℚ ℝ M' ≃ₐ[ℝ] (Fin g → ℂ)) :
    (Fin g → ℂ) ≃ₐ[ℝ] (Fin g → ℂ) :=
  φ.symm.trans ((baseChangeInvolutionR dag hdag_inv).trans φ)

/-- Fixed `M`-subalgebra `D₀ = { X ∈ M_{e₀}(M) | φ X = X }` of an `M`-algebra automorphism
`φ : M_{e₀}(M) ≃ₐ[M] M_{e₀}(M)` (Theorem 2.4 Step 3). -/
def fixedSubalgebra {M : Type} [Field M] {e₀ : ℕ}
    (φ : Matrix (Fin e₀) (Fin e₀) M ≃ₐ[M] Matrix (Fin e₀) (Fin e₀) M) :
    Subalgebra M (Matrix (Fin e₀) (Fin e₀) M) where
  carrier := { X | φ X = X }
  mul_mem' {X Y} hX hY := by change φ (X * Y) = X * Y; rw [map_mul, hX, hY]
  one_mem' := map_one φ
  add_mem' {X Y} hX hY := by change φ (X + Y) = X + Y; rw [map_add, hX, hY]
  zero_mem' := map_zero φ
  algebraMap_mem' c := φ.commutes c

/-- Stabilizer subgroup `D_r = { d : D | g_r * φ d * g_r⁻¹ ∈ H }` in a (possibly infinite) group `D`
associated to a homomorphism `φ : D →* G`, subgroup `H ≤ G`, and double-coset representative `g_r`
(Lemma 2.1(iii), Mackey double-coset decomposition). -/
def mackeySubgroup {D G : Type} [Group D] [Group G] (φ : D →* G) (H : Subgroup G) (g_r : G) :
    Subgroup D where
  carrier := { d : D | g_r * φ d * g_r⁻¹ ∈ H }
  mul_mem' {d₁ d₂} h₁ h₂ := by
    change g_r * φ (d₁ * d₂) * g_r⁻¹ ∈ H
    have heq : g_r * φ (d₁ * d₂) * g_r⁻¹ = (g_r * φ d₁ * g_r⁻¹) * (g_r * φ d₂ * g_r⁻¹) := by
      simp [map_mul, mul_assoc]
    rw [heq]; exact H.mul_mem h₁ h₂
  one_mem' := by change g_r * φ 1 * g_r⁻¹ ∈ H; simp
  inv_mem' {d} hd := by
    change g_r * φ d⁻¹ * g_r⁻¹ ∈ H
    have heq : g_r * φ d⁻¹ * g_r⁻¹ = (g_r * φ d * g_r⁻¹)⁻¹ := by
      simp [map_inv, mul_assoc]
    rw [heq]; exact H.inv_mem hd

/-- Conjugated representation `W^{g_r}` on `mackeySubgroup φ H g_r`, acting by
`d ↦ W.ρ ⟨g_r * φ d * g_r⁻¹, d.2⟩` (Lemma 2.1(iii)). -/
noncomputable def mackeyConjFDRep {D G : Type} [Group D] [Group G]
    (φ : D →* G) (H : Subgroup G) (W : FDRep ℂ H) (g_r : G) :
    FDRep ℂ (mackeySubgroup φ H g_r) :=
  FDRep.of
    { toFun := fun d => W.ρ ⟨g_r * φ d.1 * g_r⁻¹, d.2⟩
      map_one' := by
        have h1 : (⟨g_r * φ (1 : mackeySubgroup φ H g_r).1 * g_r⁻¹, (1 : mackeySubgroup φ H g_r).2⟩ : H) = 1 := by
          ext; simp
        rw [h1, map_one]
      map_mul' := fun d₁ d₂ => by
        have hm : (⟨g_r * φ (d₁ * d₂).1 * g_r⁻¹, (d₁ * d₂).2⟩ : H) =
            ⟨g_r * φ d₁.1 * g_r⁻¹, d₁.2⟩ * ⟨g_r * φ d₂.1 * g_r⁻¹, d₂.2⟩ := by
          ext; simp [map_mul, mul_assoc]
        rw [hm, map_mul] }

/-- Return Frobenius endomorphism induced by `Φ_w ∈ D_w` on `U^{I_w}` (where `I_w = I.comap D_w.subtype`
is automatically normal in `D_w` whenever `I ◁ D`; Lemma 2.1(iii)). -/
noncomputable def subFrobEndoOnInv {D : Type} [Group D] (I : Subgroup D) [I.Normal]
    (D_w : Subgroup D) (Φ_w : D_w) (U : FDRep ℂ D_w) :
    Module.End ℂ (Representation.invariants (U.ρ.comp (I.comap D_w.subtype).subtype)) where
  toFun u :=
    ⟨U.ρ Φ_w u.1, fun iw => by
      have hconj : Φ_w⁻¹ * iw.1 * Φ_w ∈ I.comap D_w.subtype := by
        change (Φ_w : D)⁻¹ * (iw.1 : D) * (Φ_w : D) ∈ I
        simpa [mul_assoc] using ‹I.Normal›.conj_mem (iw.1 : D) iw.2 (Φ_w : D)⁻¹
      have hu : U.ρ (Φ_w⁻¹ * iw.1 * Φ_w) u.1 = u.1 := u.2 ⟨Φ_w⁻¹ * iw.1 * Φ_w, hconj⟩
      change U.ρ iw.1 (U.ρ Φ_w u.1) = U.ρ Φ_w u.1
      calc U.ρ iw.1 (U.ρ Φ_w u.1)
          = U.ρ (iw.1 * Φ_w) u.1 := by rw [map_mul]; rfl
        _ = U.ρ (Φ_w * (Φ_w⁻¹ * iw.1 * Φ_w)) u.1 := by group
        _ = U.ρ Φ_w (U.ρ (Φ_w⁻¹ * iw.1 * Φ_w) u.1) := by rw [map_mul]; rfl
        _ = U.ρ Φ_w u.1 := by rw [hu]⟩
  map_add' u₁ u₂ := Subtype.ext (map_add _ u₁.1 u₂.1)
  map_smul' c u := Subtype.ext (map_smul _ c u.1)

end BSDArtinCMRM
