-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.SubgroupEulerDefs
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Proofs.Step3CMField
public import BSDArtinCMRM.Proofs.BaseChangeSplitting
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Fixed

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open CategoryTheory
open scoped BigOperators TensorProduct Classical

/-! ### Block 2 Completion: Endomorphisms, Center Degree, Direct Step-3 CM Field, & Real Hodge Embedding

Closes all four Block 2 algebraic reductions:
1. **`orth_idempotent_orbit_from_decomp`**: derives `projQ_idem`, `projQ_orth`, `projQ_sum`, and
   `projQ_equiv` (`PaperInterfaces 126–134`) from a single `H`-equivariant direct-sum decomposition
   `W ≃ₗ[ℚ] (∀ i, (H ⧸ stabSub i) → U i)`.
2. **`isogenousProduct_mwRep_iso_of_ratIsogeny`**: derives `IsogenousProductSystem.mwRep_iso`
   (`PaperInterfaces 611`) from a single `Gal(P/F)`-equivariant rational isogeny on points.
3. **`centerFinrank_eq_index_of_fixedField`** & **`centerFinrank_eq_index_of_rangeFixedField`**:
   derives `Module.finrank M₀ M = (centerAct.ker).index` (`PaperInterfaces 143`) via Galois
   correspondence and the First Isomorphism Theorem.
4. **`step3_fixedSubalgebra_cm_field_direct`**: constructs `Field`, `NumberField`, `IsCMField`,
   `IsTotallyReal (fixedSubfieldOfInvolution dag)`, and `Module.finrank M = e₀` DIRECTLY on
   `fixedSubalgebra splitMatAut` (eliminating separate `splitCMField` & `splitMatIso`!).
5. **`centralizerEmbed_of_realHodgeAction`** & **`centralizerEmbed_of_realHodgeAction_C`**:
   constructs `centralizerEmbed : ℝ ⊗_ℚ C →ₐ[ℝ] ((E →+* ℝ) → ℂ)` with injectivity and
   `centralizerEmbed (1 ⊗ₜ e) σ = σ e` directly from a faithful real Hodge action on the `g`
   two-dimensional real summands with complex structures `J σ` (or on `(E →+* ℝ) → ℂ`).
-/

/-! ### Part 1: Step 1 Orthogonal Idempotent Orbit from a Single Direct-Sum Decomposition (`decompOrbitProjQ` in `Defs.SubgroupEulerDefs`) -/

/-- **Block 2 Theorem 1 (`orth_idempotent_orbit_from_decomp`):**
Derives `projQ_idem`, `projQ_orth`, `projQ_sum`, and `projQ_equiv` (`CyclicCMReductionData`
lines 126–134) from ONE `ℚ`-linear direct-sum decomposition `e : W ≃ₗ[ℚ] (∀ i, (H ⧸ stabSub i) → U i)`
whose `H`-action `ρQ` sends each `(i, q)`-summand into the `(i, (h : H ⧸ stabSub i) * q)`-summand. -/
theorem orth_idempotent_orbit_from_decomp
    {H W : Type} [Group H] [Fintype H] [AddCommGroup W] [Module ℚ W]
    (ρQ : Representation ℚ H W)
    {n : ℕ} (stabSub : Fin n → Subgroup H) [∀ i, (stabSub i).Normal]
    (U : Fin n → Type) [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)]
    (e : W ≃ₗ[ℚ] (∀ i : Fin n, (H ⧸ stabSub i) → U i))
    (hperm : ∀ (h : H) (i : Fin n) (q : H ⧸ stabSub i) (u : U i),
      ∃ u' : U i,
        e (ρQ h (e.symm (Pi.single i (Pi.single q u)))) =
          Pi.single i (Pi.single (((h : H) : H ⧸ stabSub i) * q) u')) :
    let projQ := decompOrbitProjQ stabSub U e
    (∀ i q, projQ i q ∘ₗ projQ i q = projQ i q) ∧
    (∀ i q j r, (i ≠ j ∨ ¬ HEq q r) → projQ i q ∘ₗ projQ j r = 0) ∧
    ((∑ i : Fin n, ∑ q : H ⧸ stabSub i, projQ i q) = LinearMap.id) ∧
    (∀ (h : H) (i : Fin n) (q : H ⧸ stabSub i) (w : W),
      ρQ h (projQ i q w) = projQ i (((h : H) : H ⧸ stabSub i) * q) (ρQ h w)) := by
  intro projQ
  have h_idem : ∀ i q, projQ i q ∘ₗ projQ i q = projQ i q := fun i q =>
    LinearMap.ext fun w => by
      change e.symm (Pi.single i (Pi.single q (e (e.symm (Pi.single i (Pi.single q (e w i q)))) i q))) =
        e.symm (Pi.single i (Pi.single q (e w i q)))
      rw [e.apply_symm_apply]; simp
  have h_orth : ∀ i q j r, (i ≠ j ∨ ¬ HEq q r) → projQ i q ∘ₗ projQ j r = 0 := fun i q j r hne =>
    LinearMap.ext fun w => by
      change e.symm (Pi.single i (Pi.single q (e (e.symm (Pi.single j (Pi.single r (e w j r)))) i q))) = 0
      rw [e.apply_symm_apply]
      by_cases hij : i = j
      · subst hij
        have hqr : q ≠ r := fun h => by
          rcases hne with h1 | h2
          · exact h1 rfl
          · exact h2 (h ▸ HEq.rfl)
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hqr]
      · simp [Pi.single_eq_of_ne hij]
  have h_sum : (∑ i : Fin n, ∑ q : H ⧸ stabSub i, projQ i q) = LinearMap.id :=
    LinearMap.ext fun w => by
      apply e.injective
      simp only [LinearMap.sum_apply, LinearMap.id_apply]
      rw [map_sum]
      ext i q
      simp only [Finset.sum_apply, map_sum]
      change (∑ j : Fin n, ∑ r : H ⧸ stabSub j,
        e (e.symm (Pi.single j (Pi.single r (e w j r)))) i q) = e w i q
      simp only [e.apply_symm_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single q]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr.symm]
        · intro h; exact absurd (Finset.mem_univ q) h
      · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
  have h_equiv : ∀ (h : H) (i : Fin n) (q : H ⧸ stabSub i) (w : W),
      ρQ h (projQ i q w) = projQ i (((h : H) : H ⧸ stabSub i) * q) (ρQ h w) := by
    intro h i q w
    have hw : w = ∑ j : Fin n, ∑ r : H ⧸ stabSub j, projQ j r w := by
      have hs := LinearMap.congr_fun h_sum w
      simpa [LinearMap.sum_apply] using hs.symm
    have hact_proj : ∀ j (r : H ⧸ stabSub j),
        ∃ u' : U j, ρQ h (projQ j r w) =
          e.symm (Pi.single j (Pi.single (((h : H) : H ⧸ stabSub j) * r) u')) := by
      intro j r
      obtain ⟨u', hu'⟩ := hperm h j r (e w j r)
      exact ⟨u', e.injective (by rw [e.apply_symm_apply]; exact hu')⟩
    conv_rhs => rw [hw]
    rw [map_sum, map_sum]
    simp_rw [map_sum]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single q]
      · obtain ⟨u', hu'⟩ := hact_proj i q
        rw [hu']
        change e.symm (Pi.single i (Pi.single (((h : H) : H ⧸ stabSub i) * q) u')) =
          e.symm (Pi.single i (Pi.single (((h : H) : H ⧸ stabSub i) * q)
            (e (e.symm (Pi.single i (Pi.single (((h : H) : H ⧸ stabSub i) * q) u'))) i
              (((h : H) : H ⧸ stabSub i) * q))))
        rw [e.apply_symm_apply]; simp
      · intro r _ hr
        obtain ⟨u', hu'⟩ := hact_proj i r
        rw [hu']
        change e.symm (Pi.single i (Pi.single (((h : H) : H ⧸ stabSub i) * q)
          (e (e.symm (Pi.single i (Pi.single (((h : H) : H ⧸ stabSub i) * r) u'))) i
            (((h : H) : H ⧸ stabSub i) * q)))) = 0
        rw [e.apply_symm_apply]
        have hne : ((h : H) : H ⧸ stabSub i) * q ≠ ((h : H) : H ⧸ stabSub i) * r :=
          fun heq => hr (mul_left_cancel heq).symm
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hne]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · intro j _ hj
      refine Finset.sum_eq_zero fun r _ => ?_
      obtain ⟨u', hu'⟩ := hact_proj j r
      rw [hu']
      change e.symm (Pi.single i (Pi.single (((h : H) : H ⧸ stabSub i) * q)
        (e (e.symm (Pi.single j (Pi.single (((h : H) : H ⧸ stabSub j) * r) u'))) i
          (((h : H) : H ⧸ stabSub i) * q)))) = 0
      rw [e.apply_symm_apply]
      simp [Pi.single_eq_of_ne hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact ⟨h_idem, h_orth, h_sum, h_equiv⟩

/-! ### Part 2: Rational Isogeny → `IsogenousProductSystem.mwRep_iso` (Block 1 `611` Closure) -/

/-- **Block 1 (`PaperInterfaces 611`) — Rational Isogeny to Product `mwRep_iso`:**
Given a `Gal(P/F)`-equivariant `ℚ`-linear isogeny equivalence from the product's rational
Mordell–Weil space `W_prod` to the finite product of the CM factors' `Gal(K_i/P)`-invariants and
the RM factors' `Gal(K_j/P)`-invariants (viewed over `ℚ`), complexifying yields the exact
`IsogenousProductSystem.mwRep_iso` isomorphism! -/
noncomputable def isogenousProduct_mwRep_iso_of_ratIsogeny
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
    (isoQ : ratBaseChangeFDRep ρProdQ ≅
      prodFDRep
        (piFDRep fun i : Fin numCM =>
          invariantsFDRep (AlgEquiv.restrictNormalHom P)
            (AlgEquiv.restrictNormalHom_surjective (cmFactors i).K)
            (ratBaseChangeFDRep (cmFactors i).mwRepKQ))
        (piFDRep fun j : Fin numRM =>
          haveI : FiniteDimensional ℚ (rmFactors j).mwSpaceK :=
            Module.Finite.trans (rmField j) (rmFactors j).mwSpaceK
          invariantsFDRep (AlgEquiv.restrictNormalHom P)
            (AlgEquiv.restrictNormalHom_surjective (rmFactors j).K)
            (ratBaseChangeFDRep (rmRepQ j)))) :
    ratBaseChangeFDRep ρProdQ ≅
      prodFDRep (piFDRep fun i => (cmFactors i).mwRep) (piFDRep fun j => (rmFactors j).mwRep) := by
  let isoRM :
      (piFDRep fun j : Fin numRM =>
        haveI : FiniteDimensional ℚ (rmFactors j).mwSpaceK :=
          Module.Finite.trans (rmField j) (rmFactors j).mwSpaceK
        invariantsFDRep (AlgEquiv.restrictNormalHom P)
          (AlgEquiv.restrictNormalHom_surjective (rmFactors j).K)
          (ratBaseChangeFDRep (rmRepQ j))) ≅
      (piFDRep fun j => (rmFactors j).mwRep) :=
    piFDRep_iso_of_iso fun j => rm_ratMW_iso_mwRep (rmFactors j) (rmRepQ j) (hrm_compat j)
  let eProd :
      (prodFDRep (piFDRep fun i => (cmFactors i).mwRep)
        (piFDRep fun j : Fin numRM =>
          haveI : FiniteDimensional ℚ (rmFactors j).mwSpaceK :=
            Module.Finite.trans (rmField j) (rmFactors j).mwSpaceK
          invariantsFDRep (AlgEquiv.restrictNormalHom P)
            (AlgEquiv.restrictNormalHom_surjective (rmFactors j).K)
            (ratBaseChangeFDRep (rmRepQ j)))) ≅
      (prodFDRep (piFDRep fun i => (cmFactors i).mwRep) (piFDRep fun j => (rmFactors j).mwRep)) :=
    mkFDRepIso
      (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _)
        { toFun := fdrepHomLinear isoRM.hom
          invFun := fdrepHomLinear isoRM.inv
          map_add' := map_add _
          map_smul' := map_smul _
          left_inv := fun x => congrArg (fun f => fdrepHomLinear f x) isoRM.hom_inv_id
          right_inv := fun y => congrArg (fun f => fdrepHomLinear f y) isoRM.inv_hom_id })
      (fun g p => Prod.ext rfl (fdrep_hom_comm isoRM.hom g p.2))
  exact isoQ ≪≫ eProd

/-! ### Part 3: Center Extension Degree from Fixed Field & Kernel (`centerFinrank`) -/

/-- **Block 2 Theorem 2(a) (`centerFinrank_eq_index_of_fixedField`):**
For finite Galois `M / M₀` and `centerAct : H₁ →* (M ≃ₐ[M₀] M)` whose range has fixed field `⊥`,
`centerAct` is surjective and `Module.finrank M₀ M = (centerAct.ker).index` (eliminating the
separate `centerFinrank` hypothesis in `CyclicCMReductionData`). -/
theorem centerFinrank_eq_index_of_fixedField
    {M₀ M H₁ : Type} [Field M₀] [Field M] [Algebra M₀ M]
    [FiniteDimensional M₀ M] [IsGalois M₀ M] [Group H₁] [Finite H₁]
    (centerAct : H₁ →* (M ≃ₐ[M₀] M))
    (hfix : IntermediateField.fixedField (MonoidHom.range centerAct) = ⊥) :
    Function.Surjective centerAct ∧ Module.finrank M₀ M = (centerAct.ker).index := by
  have hrange : MonoidHom.range centerAct = ⊤ := by
    have h1 := (IsGalois.intermediateFieldEquivSubgroup (F := M₀) (E := M)).right_inv
      (MonoidHom.range centerAct)
    change IntermediateField.fixingSubgroup (IntermediateField.fixedField (MonoidHom.range centerAct)) =
      MonoidHom.range centerAct at h1
    rw [hfix, IntermediateField.fixingSubgroup_bot] at h1
    exact h1.symm
  have hsurj : Function.Surjective centerAct := MonoidHom.range_eq_top.mp hrange
  have heq : (H₁ ⧸ centerAct.ker) ≃* (M ≃ₐ[M₀] M) :=
    QuotientGroup.quotientKerEquivOfSurjective centerAct hsurj
  have hcard : Nat.card (H₁ ⧸ centerAct.ker) = Nat.card (M ≃ₐ[M₀] M) := Nat.card_congr heq.toEquiv
  have hgal : Nat.card (M ≃ₐ[M₀] M) = Module.finrank M₀ M :=
    IsGalois.card_aut_eq_finrank M₀ M
  exact ⟨hsurj, by rw [← hgal, ← hcard, Subgroup.index]⟩

/-- **Block 2 Theorem 2(b) (`centerFinrank_eq_index_of_rangeFixedField`):**
Without even supplying `M₀` separately: given a number field `M` and `centerAct : H₁ →* (M ≃ₐ[ℚ] M)`
from a finite group `H₁`, setting `M₀ := FixedPoints.subfield (MonoidHom.range centerAct) M`
yields `NumberField M₀` and `Module.finrank M₀ M = (centerAct.ker).index`! -/
theorem centerFinrank_eq_index_of_rangeFixedField
    {M H₁ : Type} [Field M] [NumberField M] [Group H₁] [Finite H₁]
    (centerAct : H₁ →* (M ≃ₐ[ℚ] M)) :
    let M₀ := FixedPoints.subfield (MonoidHom.range centerAct) M
    NumberField M₀ ∧ Module.finrank M₀ M = (centerAct.ker).index := by
  intro M₀
  have hNF : NumberField M₀ := ⟨⟩
  have hfin_gal : Module.finrank M₀ M = Nat.card (MonoidHom.range centerAct) := by
    have h1 := FixedPoints.finrank_eq_card (MonoidHom.range centerAct) M
    simpa [M₀, Nat.card_eq_fintype_card] using h1
  have hcard_range : Nat.card (MonoidHom.range centerAct) = (centerAct.ker).index := by
    have heq := QuotientGroup.quotientKerEquivRange centerAct
    rw [Subgroup.index, Nat.card_congr heq.toEquiv]
  exact ⟨hNF, hfin_gal.trans hcard_range⟩

/-! ### Part 4: Direct `Field` / `NumberField` / `IsCMField` on `fixedSubalgebra splitMatAut` -/

/-- Canonical `Field` structure directly on `fixedSubalgebra φ_mat` extending its existing `Ring`
structure (zero ring diamond!). -/
@[instance_reducible]
noncomputable def fixedSubalgebraField
    {M : Type} [Field M] {e₀ : ℕ} [NeZero e₀]
    (φ_mat : Matrix (Fin e₀) (Fin e₀) M ≃ₐ[M] Matrix (Fin e₀) (Fin e₀) M)
    (hdiv : ∀ X : Matrix (Fin e₀) (Fin e₀) M, φ_mat X = X → X ≠ 0 →
      ∃ Y : Matrix (Fin e₀) (Fin e₀) M, φ_mat Y = Y ∧ X * Y = 1 ∧ Y * X = 1) :
    Field (fixedSubalgebra φ_mat) :=
  let hcomm : ∀ a b : fixedSubalgebra φ_mat, a * b = b * a := fun a b =>
    Subtype.ext ((cm_step3_double_centralizer_division φ_mat hdiv).1 a.1 b.1 a.2 b.2)
  let hCommRing : CommRing (fixedSubalgebra φ_mat) :=
    { (inferInstance : Ring (fixedSubalgebra φ_mat)) with mul_comm := hcomm }
  { hCommRing with
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
    inv := fun a => if h : a = 0 then 0 else
      let hex := hdiv a.1 a.2 (fun h0 => h (Subtype.ext h0))
      ⟨hex.choose, hex.choose_spec.1⟩
    mul_inv_cancel := fun a ha => by
      change a * (if h : a = 0 then 0 else _) = 1
      simp only [ha, ↓reduceDIte]
      have hs := (hdiv a.1 a.2 (fun h0 => ha (Subtype.ext h0))).choose_spec
      exact Subtype.ext hs.2.1
    inv_zero := by change (if h : (0 : fixedSubalgebra φ_mat) = 0 then 0 else _) = 0; simp
    nnqsmul := _
    qsmul := _ }

/-- **Block 2 Theorem 3 (`step3_fixedSubalgebra_cm_field_direct`):**
Constructs the canonical `Field` (`fixedSubalgebraField`), `NumberField`, `IsCMField`,
`IsTotallyReal`, `Module.finrank M = e₀`, and inner generator `T` (`fixedSubalgebra φ_mat = M[T]`,
retaining the actual inner generator & Rosati involution) **DIRECTLY on `fixedSubalgebra φ_mat`**
from `(φ_mat, hdiv, dag, φ_R, hpos)` (eliminating separate supplied `splitCMField` & `splitMatIso`!). -/
theorem step3_fixedSubalgebra_cm_field_direct
    {M : Type} [Field M] [NumberField M] {e₀ g : ℕ} [NeZero e₀]
    (φ_mat : Matrix (Fin e₀) (Fin e₀) M ≃ₐ[M] Matrix (Fin e₀) (Fin e₀) M)
    (hdiv : ∀ X : Matrix (Fin e₀) (Fin e₀) M, φ_mat X = X → X ≠ 0 →
      ∃ Y : Matrix (Fin e₀) (Fin e₀) M, φ_mat Y = Y ∧ X * Y = 1 ∧ Y * X = 1)
    (dag : fixedSubalgebra φ_mat ≃ₐ[ℚ] fixedSubalgebra φ_mat)
    (hdag_inv : ∀ x, dag (dag x) = x)
    (φ_R : TensorProduct ℚ ℝ (fixedSubalgebra φ_mat) ≃ₐ[ℝ] (Fin g → ℂ))
    (hpos : HasPositiveTraceInvolution (transportedRealInvolution dag hdag_inv φ_R)) :
    let dagRing : fixedSubalgebra φ_mat ≃+* fixedSubalgebra φ_mat := dag.toRingEquiv
    Module.finrank M (fixedSubalgebra φ_mat) = e₀ ∧
    (∃ T : (Matrix (Fin e₀) (Fin e₀) M)ˣ,
      (∀ X, φ_mat X = (T : Matrix (Fin e₀) (Fin e₀) M) * X *
        ((T⁻¹ : (Matrix (Fin e₀) (Fin e₀) M)ˣ) : Matrix (Fin e₀) (Fin e₀) M)) ∧
      (∀ X, φ_mat X = X ↔ X ∈ Algebra.adjoin M {(T : Matrix (Fin e₀) (Fin e₀) M)})) ∧
    (∀ (x : fixedSubalgebra φ_mat) (i : Fin g),
      φ_R (1 ⊗ₜ[ℚ] dag x) i = star (φ_R (1 ⊗ₜ[ℚ] x) i)) ∧
    (letI : Field (fixedSubalgebra φ_mat) := fixedSubalgebraField φ_mat hdiv
     letI : CharZero (fixedSubalgebra φ_mat) :=
       charZero_of_injective_algebraMap (algebraMap M (fixedSubalgebra φ_mat)).injective
     let dagF : fixedSubalgebra φ_mat ≃ₐ[ℚ] fixedSubalgebra φ_mat :=
       { dagRing with
         commutes' := fun q => by
           change dagRing (q : fixedSubalgebra φ_mat) = (q : fixedSubalgebra φ_mat)
           exact map_ratCast dagRing.toRingHom q }
     let E' : Subfield (fixedSubalgebra φ_mat) := fixedSubfieldOfInvolution dagF
     NumberField (fixedSubalgebra φ_mat) ∧
     NumberField.IsTotallyReal E' ∧
     Module.finrank ℚ E' = g ∧
     NumberField.IsCMField (fixedSubalgebra φ_mat) ∧
     Module.finrank E' (fixedSubalgebra φ_mat) = 2 ∧
     IsEmpty (fixedSubalgebra φ_mat →+* ℝ) ∧
     (∃ x : fixedSubalgebra φ_mat, dag x ≠ x)) := by
  let dagRing : fixedSubalgebra φ_mat ≃+* fixedSubalgebra φ_mat := dag.toRingEquiv
  have hstep := cm_step3_double_centralizer_division φ_mat hdiv
  obtain ⟨_, T, hT_conj, hT_fix, hT_fin⟩ := hstep
  have hfin_M : Module.finrank M (fixedSubalgebra φ_mat) = e₀ := by
    have heq : fixedSubalgebra φ_mat = Algebra.adjoin M {(T : Matrix (Fin e₀) (Fin e₀) M)} := by
      ext X; exact hT_fix X
    rw [heq, hT_fin]
  -- Build `isoQ : fixedSubalgebra φ_mat ≃ₐ[ℚ] FixedDivAlg φ_mat hdiv` BEFORE introducing `Field`.
  let eRingSub : fixedSubalgebra φ_mat ≃+* FixedDivAlg φ_mat hdiv :=
    { toFun := fun A => ⟨A.1, A.2⟩
      invFun := fun A => ⟨A.val, A.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let isoQ : fixedSubalgebra φ_mat ≃ₐ[ℚ] FixedDivAlg φ_mat hdiv :=
    { eRingSub with
      commutes' := fun q => by
        change eRingSub (algebraMap ℚ (fixedSubalgebra φ_mat) q) = algebraMap ℚ (FixedDivAlg φ_mat hdiv) q
        have h1 : algebraMap ℚ (fixedSubalgebra φ_mat) q =
            algebraMap M (fixedSubalgebra φ_mat) (algebraMap ℚ M q) := rfl
        have h2 : algebraMap ℚ (FixedDivAlg φ_mat hdiv) q =
            algebraMap M (FixedDivAlg φ_mat hdiv) (algebraMap ℚ M q) :=
          (IsScalarTower.algebraMap_apply ℚ M (FixedDivAlg φ_mat hdiv) q)
        rw [h1, h2]; rfl }
  let eTensorSub :
      TensorProduct ℚ ℝ (FixedDivAlg φ_mat hdiv) ≃ₐ[ℝ] TensorProduct ℚ ℝ (fixedSubalgebra φ_mat) :=
    { toFun := Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) isoQ.symm.toAlgHom
      invFun := Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) isoQ.toAlgHom
      left_inv := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul r x => simp
        | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
      right_inv := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul r y => simp
        | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
      map_mul' := (Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) isoQ.symm.toAlgHom).map_mul
      map_add' := (Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) isoQ.symm.toAlgHom).map_add
      commutes' := fun r => by
        change (Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) isoQ.symm.toAlgHom) (r ⊗ₜ[ℚ] 1) = r ⊗ₜ[ℚ] 1
        simp }
  let φ_Div : TensorProduct ℚ ℝ (FixedDivAlg φ_mat hdiv) ≃ₐ[ℝ] (Fin g → ℂ) :=
    eTensorSub.trans φ_R
  let dagDiv : FixedDivAlg φ_mat hdiv ≃ₐ[ℚ] FixedDivAlg φ_mat hdiv :=
    isoQ.symm.trans (dag.trans isoQ)
  have hdagDiv_inv : ∀ y, dagDiv (dagDiv y) = y := fun y => by simp [dagDiv, hdag_inv]
  have htrans_div : transportedRealInvolution dagDiv hdagDiv_inv φ_Div =
      transportedRealInvolution dag hdag_inv φ_R := by
    apply AlgEquiv.ext; intro v
    have hconj : ∀ z : TensorProduct ℚ ℝ (FixedDivAlg φ_mat hdiv),
        eTensorSub (baseChangeInvolutionR dagDiv hdagDiv_inv z) =
          baseChangeInvolutionR dag hdag_inv (eTensorSub z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul r y => rfl
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    change φ_R (eTensorSub (baseChangeInvolutionR dagDiv hdagDiv_inv (eTensorSub.symm (φ_R.symm v)))) =
      φ_R (baseChangeInvolutionR dag hdag_inv (φ_R.symm v))
    rw [hconj, eTensorSub.apply_symm_apply]
  have hpos_div : HasPositiveTraceInvolution (transportedRealInvolution dagDiv hdagDiv_inv φ_Div) := by
    rwa [htrans_div]
  have hstar_sub : ∀ (x : fixedSubalgebra φ_mat) (i : Fin g),
      φ_R (1 ⊗ₜ[ℚ] dag x) i = star (φ_R (1 ⊗ₜ[ℚ] x) i) := by
    have hcm_div := cm_step3_rosati_forces_cm_field dagDiv hdagDiv_inv φ_Div hpos_div
    intro x i
    exact hcm_div.1 (isoQ x) i
  refine ⟨hfin_M, ⟨T, hT_conj, hT_fix⟩, hstar_sub, ?_⟩
  let _instF : Field (fixedSubalgebra φ_mat) := fixedSubalgebraField φ_mat hdiv
  have _instCZ : CharZero (fixedSubalgebra φ_mat) :=
    charZero_of_injective_algebraMap (algebraMap M (fixedSubalgebra φ_mat)).injective
  let dagF : fixedSubalgebra φ_mat ≃ₐ[ℚ] fixedSubalgebra φ_mat :=
    { dagRing with
      commutes' := fun q => by
        change dagRing (q : fixedSubalgebra φ_mat) = (q : fixedSubalgebra φ_mat)
        exact map_ratCast dagRing.toRingHom q }
  let eF : FixedDivAlg φ_mat hdiv ≃ₐ[ℚ] fixedSubalgebra φ_mat :=
    { eRingSub.symm with
      commutes' := fun q => by
        change eRingSub.symm (q : FixedDivAlg φ_mat hdiv) = (q : fixedSubalgebra φ_mat)
        exact map_ratCast eRingSub.symm.toRingHom q }
  have hfd_Q : FiniteDimensional ℚ (fixedSubalgebra φ_mat) :=
    eF.toLinearEquiv.finiteDimensional
  have hNF : NumberField (fixedSubalgebra φ_mat) := ⟨⟩
  let eTensor :
      TensorProduct ℚ ℝ (fixedSubalgebra φ_mat) ≃ₐ[ℝ] TensorProduct ℚ ℝ (FixedDivAlg φ_mat hdiv) :=
    { toFun := Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) eF.symm.toAlgHom
      invFun := Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) eF.toAlgHom
      left_inv := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul r x => simp
        | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
      right_inv := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul r y => simp
        | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
      map_mul' := (Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) eF.symm.toAlgHom).map_mul
      map_add' := (Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) eF.symm.toAlgHom).map_add
      commutes' := fun r => by
        change (Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) eF.symm.toAlgHom) (r ⊗ₜ[ℚ] 1) = r ⊗ₜ[ℚ] 1
        simp }
  let φ_RF : TensorProduct ℚ ℝ (fixedSubalgebra φ_mat) ≃ₐ[ℝ] (Fin g → ℂ) :=
    eTensor.trans φ_Div
  have hdagF_inv : ∀ x, dagF (dagF x) = x := hdag_inv
  have htrans_eq : transportedRealInvolution dagF hdagF_inv φ_RF =
      transportedRealInvolution dagDiv hdagDiv_inv φ_Div := by
    apply AlgEquiv.ext; intro v
    have hconj : ∀ z : TensorProduct ℚ ℝ (FixedDivAlg φ_mat hdiv),
        eTensor (baseChangeInvolutionR dagF hdagF_inv (eTensor.symm z)) =
          baseChangeInvolutionR dagDiv hdagDiv_inv z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul r y => rfl
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    change φ_Div (eTensor (baseChangeInvolutionR dagF hdagF_inv (eTensor.symm (φ_Div.symm v)))) =
      φ_Div (baseChangeInvolutionR dagDiv hdagDiv_inv (φ_Div.symm v))
    rw [hconj]
  have hposF : HasPositiveTraceInvolution (transportedRealInvolution dagF hdagF_inv φ_RF) := by
    rwa [htrans_eq]
  have hcm := cm_step3_rosati_forces_cm_field (M' := fixedSubalgebra φ_mat) dagF hdagF_inv φ_RF hposF
  exact ⟨hNF, hcm.2.1, hcm.2.2.1, hcm.2.2.2.1, hcm.2.2.2.2.1, hcm.2.2.2.2.2.1, hcm.2.2.2.2.2.2.1⟩

/-! ### Part 5: Constructing `centralizerEmbed` from a Faithful Real Hodge Action (`PaperInterfaces 465–485`) -/

/-- **Block 2 Theorem 4(a) (`centralizerEmbed_of_realHodgeAction`):**
Given a totally real number field `E`, a finite-dimensional `ℚ`-algebra `C` extending `E`,
`g = [E : ℚ]` two-dimensional real Hodge summands `W σ` (`σ : E →+* ℝ`) with complex structures
`J σ : Module.End ℝ (W σ)` (`J σ ∘ₗ J σ = -id`, `finrank ℝ (W σ) = 2`), and a faithful `ℝ`-algebra
action `act : ℝ ⊗_ℚ C →ₐ[ℝ] Module.End ℝ (∀ σ, W σ)` commuting with `J` and acting as `(σ e) • ·`
on `1 ⊗ₜ algebraMap E C e`, **constructs** `centralizerEmbed : ℝ ⊗_ℚ C →ₐ[ℝ] ((E →+* ℝ) → ℂ)`
and proves:
1. `Function.Injective centralizerEmbed`,
2. `∀ e σ, centralizerEmbed (1 ⊗ₜ[ℚ] algebraMap E C e) σ = (σ e : ℂ)`,
3. `∀ z v σ, act z v σ = (centralizerEmbed z σ).re • v σ + (centralizerEmbed z σ).im • J σ (v σ)`. -/
theorem centralizerEmbed_of_realHodgeAction
    {E C : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    [Ring C] [Algebra ℚ C] [Algebra E C] [IsScalarTower ℚ E C] [FiniteDimensional ℚ C]
    (W : (E →+* ℝ) → Type)
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module ℝ (W σ)]
    (hdim : ∀ σ : E →+* ℝ, Module.finrank ℝ (W σ) = 2)
    (J : ∀ σ : E →+* ℝ, Module.End ℝ (W σ))
    (hJ : ∀ σ : E →+* ℝ, J σ ∘ₗ J σ = -LinearMap.id)
    (act : TensorProduct ℚ ℝ C →ₐ[ℝ] Module.End ℝ (∀ σ : E →+* ℝ, W σ))
    (hact_inj : Function.Injective act)
    (hact_J : ∀ (z : TensorProduct ℚ ℝ C) (v : ∀ σ, W σ) (σ : E →+* ℝ),
      act z (fun τ => J τ (v τ)) σ = J σ (act z v σ))
    (hact_E : ∀ (e : E) (v : ∀ σ, W σ) (σ : E →+* ℝ),
      act (1 ⊗ₜ[ℚ] algebraMap E C e) v σ = (σ e) • v σ) :
    ∃ centralizerEmbed : TensorProduct ℚ ℝ C →ₐ[ℝ] ((E →+* ℝ) → ℂ),
      Function.Injective centralizerEmbed ∧
      (∀ (e : E) (σ : E →+* ℝ),
        centralizerEmbed (1 ⊗ₜ[ℚ] algebraMap E C e) σ = (σ e : ℂ)) ∧
      (∀ (z : TensorProduct ℚ ℝ C) (v : ∀ σ, W σ) (σ : E →+* ℝ),
        act z v σ =
          (centralizerEmbed z σ).re • v σ + (centralizerEmbed z σ).im • J σ (v σ)) := by
  have : ∀ σ : E →+* ℝ, FiniteDimensional ℝ (W σ) := fun σ =>
    Module.finite_of_finrank_eq_succ (hdim σ)
  -- Step 1: Every `W σ` has a nonzero vector `w₀ σ` and ℝ-basis `{w₀ σ, J σ (w₀ σ)}`.
  have hex_ne : ∀ σ : E →+* ℝ, ∃ w : W σ, w ≠ 0 := fun σ => by
    have hpos : 0 < Module.finrank ℝ (W σ) := by rw [hdim σ]; omega
    exact (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := W σ)).mp hpos
  let w₀ : ∀ σ : E →+* ℝ, W σ := fun σ => (hex_ne σ).choose
  have hw₀_ne : ∀ σ, w₀ σ ≠ 0 := fun σ => (hex_ne σ).choose_spec
  have hJ_sq : ∀ σ (w : W σ), J σ (J σ w) = -w := fun σ w => by
    have h := LinearMap.congr_fun (hJ σ) w
    simpa using h
  have hlin_ind : ∀ σ : E →+* ℝ, LinearIndependent ℝ ![w₀ σ, J σ (w₀ σ)] := by
    intro σ
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • w₀ σ + c 1 • J σ (w₀ σ) = 0 := by
      simpa [Fin.sum_univ_two] using hc
    have hJsum : c 0 • J σ (w₀ σ) - c 1 • w₀ σ = 0 := by
      have h1 := congrArg (J σ) hsum
      simp only [map_add, map_smul, hJ_sq, smul_neg, map_zero] at h1
      simpa [sub_eq_add_neg] using h1
    have hcomb : (c 0 ^ 2 + c 1 ^ 2) • w₀ σ = 0 := by
      have h1 := congrArg (fun x => c 0 • x) hsum
      have h2 := congrArg (fun x => c 1 • x) hJsum
      simp only [smul_add, smul_sub, smul_smul, smul_zero] at h1 h2
      have hdiff : ((c 0 * c 0) • w₀ σ + (c 0 * c 1) • J σ (w₀ σ)) -
          ((c 1 * c 0) • J σ (w₀ σ) - (c 1 * c 1) • w₀ σ) = 0 := by rw [h1, h2, sub_self]
      have hring : (c 0 ^ 2 + c 1 ^ 2) • w₀ σ =
          ((c 0 * c 0) • w₀ σ + (c 0 * c 1) • J σ (w₀ σ)) -
            ((c 1 * c 0) • J σ (w₀ σ) - (c 1 * c 1) • w₀ σ) := by
        rw [add_smul, sq, sq, mul_comm (c 1) (c 0)]
        abel
      rw [hring, hdiff]
    have hsq0 : c 0 ^ 2 + c 1 ^ 2 = 0 := (smul_eq_zero.mp hcomb).resolve_right (hw₀_ne σ)
    have hc0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    have hc1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  let bW : ∀ σ : E →+* ℝ, Module.Basis (Fin 2) ℝ (W σ) := fun σ =>
    basisOfLinearIndependentOfCardEqFinrank (hlin_ind σ) (by rw [Fintype.card_fin, hdim σ])
  have hbW0 : ∀ σ, bW σ 0 = w₀ σ := fun σ => by simp [bW]
  have hbW1 : ∀ σ, bW σ 1 = J σ (w₀ σ) := fun σ => by simp [bW]
  -- Step 2: `1 ⊗ₜ algebraMap E C e` is central in `ℝ ⊗_ℚ C`, so `act z` preserves every `σ`-summand!
  have hcentral_E : ∀ (z : TensorProduct ℚ ℝ C) (e : E),
      z * (1 ⊗ₜ[ℚ] algebraMap E C e) = (1 ⊗ₜ[ℚ] algebraMap E C e) * z := by
    intro z e
    induction z using TensorProduct.inductionOn with
    | tmul r c =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.commutes]
    | add z₁ z₂ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
  have hact_offdiag : ∀ (z : TensorProduct ℚ ℝ C) (σ₁ σ₂ : E →+* ℝ) (w : W σ₁),
      σ₁ ≠ σ₂ → act z (Pi.single σ₁ w) σ₂ = 0 := by
    intro z σ₁ σ₂ w hne
    have hex_e : ∃ e : E, σ₁ e ≠ σ₂ e := by
      by_contra hall; push Not at hall; exact hne (RingHom.ext hall)
    obtain ⟨e, he⟩ := hex_e
    have hcomm := congrArg (fun f => act f (Pi.single σ₁ w) σ₂) (hcentral_E z e)
    simp only [map_mul, Module.End.mul_apply] at hcomm
    have hlhs : act z (act (1 ⊗ₜ[ℚ] algebraMap E C e) (Pi.single σ₁ w)) σ₂ =
        (σ₁ e) • act z (Pi.single σ₁ w) σ₂ := by
      have hv : act (1 ⊗ₜ[ℚ] algebraMap E C e) (Pi.single σ₁ w) = (σ₁ e) • Pi.single σ₁ w := by
        ext τ
        rw [hact_E e (Pi.single σ₁ w) τ, Pi.smul_apply]
        by_cases hτ : τ = σ₁
        · subst hτ; simp
        · simp [Pi.single_eq_of_ne hτ]
      rw [hv, map_smul, Pi.smul_apply]
    have hrhs : act (1 ⊗ₜ[ℚ] algebraMap E C e) (act z (Pi.single σ₁ w)) σ₂ =
        (σ₂ e) • act z (Pi.single σ₁ w) σ₂ := hact_E e (act z (Pi.single σ₁ w)) σ₂
    rw [hlhs, hrhs] at hcomm
    have hsub : (σ₁ e - σ₂ e) • act z (Pi.single σ₁ w) σ₂ = 0 := by
      rw [sub_smul, sub_eq_zero]; exact hcomm
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr he)
  -- Step 3: Extract complex scalar `(a, b) : ℂ` at each `σ` from `act z (Pi.single σ (w₀ σ)) σ`.
  let embFun : TensorProduct ℚ ℝ C → ((E →+* ℝ) → ℂ) := fun z σ =>
    ⟨(bW σ).repr (act z (Pi.single σ (w₀ σ)) σ) 0,
     (bW σ).repr (act z (Pi.single σ (w₀ σ)) σ) 1⟩
  have hact_single : ∀ (z : TensorProduct ℚ ℝ C) (σ : E →+* ℝ) (w : W σ),
      act z (Pi.single σ w) σ = (embFun z σ).re • w + (embFun z σ).im • J σ w := by
    intro z σ w
    have h_on_w0 : act z (Pi.single σ (w₀ σ)) σ =
        (embFun z σ).re • w₀ σ + (embFun z σ).im • J σ (w₀ σ) := by
      conv_lhs => rw [← (bW σ).sum_repr (act z (Pi.single σ (w₀ σ)) σ)]
      rw [Fin.sum_univ_two, hbW0, hbW1]
    have h_on_Jw0 : act z (Pi.single σ (J σ (w₀ σ))) σ =
        (embFun z σ).re • J σ (w₀ σ) + (embFun z σ).im • J σ (J σ (w₀ σ)) := by
      have hpi : Pi.single (M := W) σ (J σ (w₀ σ)) = fun τ => J τ (Pi.single σ (w₀ σ) τ) := by
        ext τ
        by_cases hτ : τ = σ
        · subst hτ; simp
        · simp [Pi.single_eq_of_ne hτ]
      rw [hpi, hact_J z (Pi.single σ (w₀ σ)) σ, h_on_w0, map_add, map_smul, map_smul]
    have hw_exp : w = ((bW σ).repr w 0) • w₀ σ + ((bW σ).repr w 1) • J σ (w₀ σ) := by
      conv_lhs => rw [← (bW σ).sum_repr w]
      rw [Fin.sum_univ_two, hbW0, hbW1]
    conv_lhs => rw [hw_exp]
    rw [Pi.single_add, Pi.single_smul, Pi.single_smul, map_add, map_smul, map_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h_on_w0, h_on_Jw0]
    conv_rhs => rw [hw_exp]
    simp only [map_add, map_smul, smul_add, smul_smul]
    module
  have hact_all : ∀ (z : TensorProduct ℚ ℝ C) (v : ∀ σ, W σ) (σ : E →+* ℝ),
      act z v σ = (embFun z σ).re • v σ + (embFun z σ).im • J σ (v σ) := by
    intro z v σ
    have hv : v = ∑ τ : E →+* ℝ, Pi.single τ (v τ) := by ext τ; simp [Finset.sum_apply]
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single σ]
    · exact hact_single z σ (v σ)
    · intro τ _ hτσ; exact hact_offdiag z τ σ (v τ) hτσ
    · intro h; exact absurd (Finset.mem_univ σ) h
  -- Uniqueness of `(a, b)` on `w₀ σ`:
  have hcoeff_unique : ∀ (σ : E →+* ℝ) (c₁ c₂ : ℂ),
      c₁.re • w₀ σ + c₁.im • J σ (w₀ σ) = c₂.re • w₀ σ + c₂.im • J σ (w₀ σ) → c₁ = c₂ := by
    intro σ c₁ c₂ heq
    have h0 : (c₁.re - c₂.re) • w₀ σ + (c₁.im - c₂.im) • J σ (w₀ σ) = 0 := by
      have h : (c₁.re • w₀ σ + c₁.im • J σ (w₀ σ)) - (c₂.re • w₀ σ + c₂.im • J σ (w₀ σ)) = 0 :=
        sub_eq_zero.mpr heq
      rw [← h]; module
    have hlin := Fintype.linearIndependent_iff.mp (hlin_ind σ) ![c₁.re - c₂.re, c₁.im - c₂.im]
      (by simpa [Fin.sum_univ_two] using h0)
    exact Complex.ext (sub_eq_zero.mp (hlin 0)) (sub_eq_zero.mp (hlin 1))
  -- Build `centralizerEmbed : TensorProduct ℚ ℝ C →ₐ[ℝ] ((E →+* ℝ) → ℂ)`.
  let centralizerEmbed : TensorProduct ℚ ℝ C →ₐ[ℝ] ((E →+* ℝ) → ℂ) :=
    { toFun := embFun
      map_one' := funext fun σ => hcoeff_unique σ _ _ <| by
        rw [← hact_single 1 σ (w₀ σ), map_one]
        change (1 : Module.End ℝ (∀ τ, W τ)) (Pi.single σ (w₀ σ)) σ =
          (1 : ℂ).re • w₀ σ + (1 : ℂ).im • J σ (w₀ σ)
        simp only [Module.End.one_apply, Pi.single_eq_same, Complex.one_re, Complex.one_im,
          one_smul, zero_smul, add_zero]
      map_mul' := fun z₁ z₂ => funext fun σ => hcoeff_unique σ _ _ <| by
        rw [← hact_single (z₁ * z₂) σ (w₀ σ), map_mul, Module.End.mul_apply,
          hact_all z₁ _ σ, hact_single z₂ σ (w₀ σ), map_add, map_smul, map_smul, hJ_sq]
        simp only [Pi.mul_apply, Complex.mul_re, Complex.mul_im]
        module
      map_zero' := funext fun σ => hcoeff_unique σ _ _ <| by
        rw [← hact_single 0 σ (w₀ σ), map_zero]
        change (0 : W σ) = (0 : ℂ).re • w₀ σ + (0 : ℂ).im • J σ (w₀ σ)
        simp
      map_add' := fun z₁ z₂ => funext fun σ => hcoeff_unique σ _ _ <| by
        rw [← hact_single (z₁ + z₂) σ (w₀ σ), map_add, LinearMap.add_apply,
          Pi.add_apply, hact_single z₁ σ (w₀ σ), hact_single z₂ σ (w₀ σ)]
        simp only [Pi.add_apply, Complex.add_re, Complex.add_im, add_smul]
        abel
      commutes' := fun r => funext fun σ => hcoeff_unique σ _ _ <| by
        rw [← hact_single (algebraMap ℝ _ r) σ (w₀ σ), AlgHom.commutes]
        change (r • (LinearMap.id : Module.End ℝ (∀ τ, W τ))) (Pi.single σ (w₀ σ)) σ =
          (r : ℂ).re • w₀ σ + (r : ℂ).im • J σ (w₀ σ)
        simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, Pi.single_eq_same,
          Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] }
  refine ⟨centralizerEmbed, ?_, ?_, hact_all⟩
  · -- Injectivity: if `centralizerEmbed z₁ = centralizerEmbed z₂`, then `act z₁ = act z₂`.
    intro z₁ z₂ heq
    apply hact_inj
    apply LinearMap.ext; intro v; funext σ
    rw [hact_all z₁ v σ, hact_all z₂ v σ]
    exact congrArg (fun c : ℂ => c.re • v σ + c.im • J σ (v σ)) (congrFun heq σ)
  · -- `E`-compatibility: `centralizerEmbed (1 ⊗ₜ algebraMap E C e) σ = (σ e : ℂ)`.
    intro e σ
    apply hcoeff_unique σ
    change (embFun (1 ⊗ₜ[ℚ] algebraMap E C e) σ).re • w₀ σ +
        (embFun (1 ⊗ₜ[ℚ] algebraMap E C e) σ).im • J σ (w₀ σ) = _
    rw [← hact_single (1 ⊗ₜ[ℚ] algebraMap E C e) σ (w₀ σ), hact_E]
    simp only [Pi.single_eq_same, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]

/-- **Block 2 Theorem 4(b) (`centralizerEmbed_of_realHodgeAction_C`):**
Direct specialization of `centralizerEmbed_of_realHodgeAction` to `W σ = ℂ` with complex structure
`J σ = (Complex.I * ·)` (any faithful `ℝ`-algebra action of `ℝ ⊗_ℚ C` on `((E →+* ℝ) → ℂ)`
commuting with componentwise `ℂ`-scalar multiplication and extending `σ` on `E`). -/
theorem centralizerEmbed_of_realHodgeAction_C
    {E C : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    [Ring C] [Algebra ℚ C] [Algebra E C] [IsScalarTower ℚ E C] [FiniteDimensional ℚ C]
    (act : TensorProduct ℚ ℝ C →ₐ[ℝ] Module.End ℝ ((E →+* ℝ) → ℂ))
    (hact_inj : Function.Injective act)
    (hact_C : ∀ (z : TensorProduct ℚ ℝ C) (c : ℂ) (v : (E →+* ℝ) → ℂ) (σ : E →+* ℝ),
      act z (fun τ => c * v τ) σ = c * act z v σ)
    (hact_E : ∀ (e : E) (v : (E →+* ℝ) → ℂ) (σ : E →+* ℝ),
      act (1 ⊗ₜ[ℚ] algebraMap E C e) v σ = (σ e : ℂ) * v σ) :
    ∃ centralizerEmbed : TensorProduct ℚ ℝ C →ₐ[ℝ] ((E →+* ℝ) → ℂ),
      Function.Injective centralizerEmbed ∧
      (∀ (e : E) (σ : E →+* ℝ),
        centralizerEmbed (1 ⊗ₜ[ℚ] algebraMap E C e) σ = (σ e : ℂ)) ∧
      (∀ (z : TensorProduct ℚ ℝ C) (v : (E →+* ℝ) → ℂ) (σ : E →+* ℝ),
        act z v σ = centralizerEmbed z σ * v σ) := by
  let J : (E →+* ℝ) → Module.End ℝ ℂ := fun _ =>
    { toFun := fun w => Complex.I * w
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun r w => by
        change Complex.I * ((r : ℂ) * w) = (r : ℂ) * (Complex.I * w); ring }
  have hdim : ∀ _ : E →+* ℝ, Module.finrank ℝ ℂ = 2 := fun _ => Complex.finrank_real_complex
  have hJ : ∀ σ : E →+* ℝ, J σ ∘ₗ J σ = -LinearMap.id := fun _ =>
    LinearMap.ext fun w => by change Complex.I * (Complex.I * w) = -w; rw [← mul_assoc, Complex.I_mul_I]; ring
  obtain ⟨emb, hinj, hE, hall⟩ := centralizerEmbed_of_realHodgeAction (fun _ => ℂ) hdim J hJ act
    hact_inj (fun z v σ => hact_C z Complex.I v σ)
    (fun e v σ => by simpa [Complex.real_smul] using hact_E e v σ)
  refine ⟨emb, hinj, hE, fun z v σ => ?_⟩
  rw [hall z v σ]
  change ((emb z σ).re : ℂ) * v σ + ((emb z σ).im : ℂ) * (Complex.I * v σ) = emb z σ * v σ
  conv_rhs => rw [← Complex.re_add_im (emb z σ)]
  ring

end BSDArtinCMRM.Proofs
