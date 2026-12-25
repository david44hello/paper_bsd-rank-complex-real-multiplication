-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Proofs.RepTheoryCore
public import BSDArtinCMRM.Proofs.BaseChangeInvariants
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open CategoryTheory
open scoped BigOperators TensorProduct Classical

/-! ### Main Interface Reduction 1 (`BaseChangeSplitting.lean`): Complexification Splitting & Mordell–Weil Descent

Discharges three main-interface isomorphism assumptions in `PaperInterfaces.lean` purely from Mathlib:
1. **`ratBaseChange_res_iso`**: canonical `FDRep ℂ H` isomorphism
   `ratBaseChangeFDRep (ρQ.comp φ) ≅ resFDRep φ (ratBaseChangeFDRep ρQ)`, discharging
   `PotentiallyCMSystem.cyclicRed_mw` whenever `(cyclicRed H).mwRepQ = S.mwRepKQ.comp H.subtype`.
2. **`ratBaseChange_iso_piRealEmbeddings`**: for any totally real number field `E`, group `G`, and
   finite-dimensional `E`-representation `ρE : Representation E G W` with compatible `ℚ`-action `ρQ`,
   constructs the canonical `G`-equivariant `ℂ`-linear isomorphism
   `ratBaseChangeFDRep ρQ ≅ piFDRep (fun σ : E →+* ℝ => baseChangeFDRep (Complex.ofRealHom.comp σ) ρE)`
   via primitive-element Lagrange interpolation (`Field.exists_primitive_element ℚ E`) and
   `NumberField.Embeddings.card E ℂ`.
3. **`step3_mw_iso_of_orth_idempotents`**: derives the exact `CyclicCMReductionData.step3_mw_iso`
   decomposition
   `resFDRep H₀.subtype (ratBaseChangeFDRep ρQ_H₁) ≅ ⨁_{j, σ} baseChangeFDRep (ofRealHom ∘ σ) (splitRepE j)`
   directly from pairwise-orthogonal `H₀`-equivariant `ℚ`-idempotents `e_j` summing to `1` whose
   ranges carry totally real `E'_j`-module structures.
4. **`rm_ratMW_iso_mwRep`**: proves
   `invariantsFDRep (restrictNormalHom P) _ (ratBaseChangeFDRep ρQ) ≅ S.mwRep` for every
   `SelfAdjointRMSystem`, identifying the formal `⨁_σ V_{P, σ}` with the actual rational
   Mordell–Weil complexification `(A(P) ⊗_ℤ ℂ)`.
-/

/-! ### Part 1: Auxiliary `FDRep` Functoriality & `Finrank` Lemmas -/

/-- Complex base change commutes with restriction along any group homomorphism `φ : H →* G`
(discharges `PotentiallyCMSystem.cyclicRed_mw` when `(cyclicRed H).mwRepQ = S.mwRepKQ.comp H.subtype`). -/
noncomputable def ratBaseChange_res_iso {H G W : Type} [Group H] [Group G]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (φ : H →* G) (ρQ : Representation ℚ G W) :
    ratBaseChangeFDRep (ρQ.comp φ) ≅ resFDRep φ (ratBaseChangeFDRep ρQ) :=
  mkFDRepIso (LinearEquiv.refl ℂ (TensorProduct ℚ ℂ W)) (fun _ _ => rfl)

/-- `piFDRep` respects pointwise `FDRep ℂ G` isomorphisms. -/
noncomputable def piFDRep_iso_of_iso {G ι : Type} [Group G] [Fintype ι]
    {V W : ι → FDRep ℂ G} (e : ∀ i : ι, V i ≅ W i) :
    piFDRep V ≅ piFDRep W :=
  mkFDRepIso
    ({ toFun := fun (v : ∀ i, V i) i => fdrepHomLinear (e i).hom (v i)
       invFun := fun (w : ∀ i, W i) i => fdrepHomLinear (e i).inv (w i)
       map_add' := fun u v => funext fun i => map_add (fdrepHomLinear (e i).hom) (u i) (v i)
       map_smul' := fun c v => funext fun i => map_smul (fdrepHomLinear (e i).hom) c (v i)
       left_inv := fun v => funext fun i =>
         congrArg (fun f => fdrepHomLinear f (v i)) (e i).hom_inv_id
       right_inv := fun w => funext fun i =>
         congrArg (fun f => fdrepHomLinear f (w i)) (e i).inv_hom_id } : (∀ i, V i) ≃ₗ[ℂ] (∀ i, W i))
    (fun g v => funext fun i => fdrep_hom_comm (e i).hom g (v i))

/-- `invariantsFDRep π hsurj` respects `FDRep ℂ G_K` isomorphisms. -/
noncomputable def invariantsFDRep_iso_of_iso {G_K G_P : Type} [Group G_K] [Group G_P]
    (π : G_K →* G_P) (hsurj : Function.Surjective π) {V W : FDRep ℂ G_K} (e : V ≅ W) :
    invariantsFDRep π hsurj V ≅ invariantsFDRep π hsurj W :=
  mkFDRepIso
    ({ toFun := fun (v : Representation.invariants (V.ρ.comp π.ker.subtype)) =>
        ⟨fdrepHomLinear e.hom v.1, fun k => by
          have hc := fdrep_hom_comm e.hom (k : G_K) v.1
          have hv : V.ρ (k : G_K) v.1 = v.1 := v.2 k
          change W.ρ (k : G_K) (fdrepHomLinear e.hom v.1) = fdrepHomLinear e.hom v.1
          rw [← hc, hv]⟩
       invFun := fun (w : Representation.invariants (W.ρ.comp π.ker.subtype)) =>
        ⟨fdrepHomLinear e.inv w.1, fun k => by
          have hc := fdrep_hom_comm e.inv (k : G_K) w.1
          have hw : W.ρ (k : G_K) w.1 = w.1 := w.2 k
          change V.ρ (k : G_K) (fdrepHomLinear e.inv w.1) = fdrepHomLinear e.inv w.1
          rw [← hc, hw]⟩
       map_add' := fun u v => Subtype.ext (map_add (fdrepHomLinear e.hom) u.1 v.1)
       map_smul' := fun c v => Subtype.ext (map_smul (fdrepHomLinear e.hom) c v.1)
       left_inv := fun v => Subtype.ext <|
         congrArg (fun f => fdrepHomLinear f v.1) e.hom_inv_id
       right_inv := fun w => Subtype.ext <|
         congrArg (fun f => fdrepHomLinear f w.1) e.inv_hom_id } :
      Representation.invariants (V.ρ.comp π.ker.subtype) ≃ₗ[ℂ]
        Representation.invariants (W.ρ.comp π.ker.subtype))
    (fun g v => by
      obtain ⟨x, rfl⟩ := hsurj g
      apply Subtype.ext
      have hV := invariantsFDRep_act π hsurj V x v
      have hW := invariantsFDRep_act π hsurj W x
        ⟨fdrepHomLinear e.hom v.1, fun k => by
          have hc := fdrep_hom_comm e.hom (k : G_K) v.1
          have hv : V.ρ (k : G_K) v.1 = v.1 := v.2 k
          change W.ρ (k : G_K) (fdrepHomLinear e.hom v.1) = fdrepHomLinear e.hom v.1
          rw [← hc, hv]⟩
      have hc := fdrep_hom_comm e.hom x v.1
      exact (congrArg (fdrepHomLinear e.hom) hV).trans (hc.trans hW.symm))

/-- `invariantsFDRep π hsurj` commutes canonically with finite products `piFDRep`. -/
noncomputable def invariantsFDRep_pi_iso {G_K G_P ι : Type} [Group G_K] [Group G_P] [Fintype ι]
    (π : G_K →* G_P) (hsurj : Function.Surjective π) (V : ι → FDRep ℂ G_K) :
    invariantsFDRep π hsurj (piFDRep V) ≅ piFDRep (fun i => invariantsFDRep π hsurj (V i)) :=
  mkFDRepIso
    ({ toFun := fun (v : Representation.invariants ((piFDRep V).ρ.comp π.ker.subtype)) i =>
        ⟨v.1 i, fun k => congrFun (v.2 k) i⟩
       invFun := fun (w : ∀ i, Representation.invariants ((V i).ρ.comp π.ker.subtype)) =>
        ⟨fun i => (w i).1, fun k => funext fun i => (w i).2 k⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       left_inv := fun _ => Subtype.ext rfl
       right_inv := fun _ => funext fun _ => rfl } :
      Representation.invariants ((piFDRep V).ρ.comp π.ker.subtype) ≃ₗ[ℂ]
        (∀ i, Representation.invariants ((V i).ρ.comp π.ker.subtype)))
    (fun g v => by
      obtain ⟨x, rfl⟩ := hsurj g
      funext i
      apply Subtype.ext
      have hL := congrFun (invariantsFDRep_act π hsurj (piFDRep V) x v) i
      have hR := invariantsFDRep_act π hsurj (V i) x ⟨v.1 i, fun k => congrFun (v.2 k) i⟩
      exact hL.trans hR.symm)

/-- For any field `K` with `[Algebra K ℂ]` and finite-dimensional `K`-space `W`,
`finrank ℂ (ℂ ⊗_K W) = finrank K W`. -/
lemma finrank_tensorProduct_complex {K W : Type} [Field K] [Algebra K ℂ]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Module.finrank ℂ (TensorProduct K ℂ W) = Module.finrank K W := by
  let b := Module.finBasis K W
  have h := Module.finrank_eq_card_basis (b.baseChange ℂ)
  simp [h]

/-- For a totally real number field `E`, real embeddings `E →+* ℝ` are in bijection with complex
embeddings `E →+* ℂ`, hence `Fintype.card (E →+* ℝ) = Module.finrank ℚ E`. -/
lemma card_realEmbeddings_eq_finrank {E : Type} [Field E] [NumberField E]
    [NumberField.IsTotallyReal E] :
    Fintype.card (E →+* ℝ) = Module.finrank ℚ E := by
  have hreal_of : ∀ (φ : E →+* ℂ) (x : E), (φ x).im = 0 := by
    intro φ x
    have hconj : NumberField.ComplexEmbedding.conjugate φ = φ :=
      NumberField.ComplexEmbedding.isReal_iff.mp
        (NumberField.IsTotallyReal.complexEmbedding_isReal φ)
    have hx : star (φ x) = φ x := DFunLike.congr_fun hconj x
    exact Complex.conj_eq_iff_im.mp hx
  let e : (E →+* ℝ) ≃ (E →+* ℂ) :=
    { toFun := fun σ => Complex.ofRealHom.comp σ
      invFun := fun φ =>
        { toFun := fun x => (φ x).re
          map_one' := by simp
          map_mul' := fun x y => by simp [Complex.mul_re, hreal_of φ x, hreal_of φ y]
          map_zero' := by simp
          map_add' := fun x y => by simp }
      left_inv := fun σ => by ext x; simp
      right_inv := fun φ => by
        ext x
        exact Complex.ext (by simp) (by simp [hreal_of φ x]) }
  rw [Fintype.card_congr e, NumberField.Embeddings.card E ℂ]

/-! ### Part 2: Canonical Totally-Real Complexification Splitting (`ratBaseChange_iso_piRealEmbeddings`) -/

/-- **Main Step 1(a) — Canonical `G`-Equivariant Complexification Splitting for Totally Real `E`:**
For any totally real number field `E`, group `G`, and finite-dimensional `E`-representation
`ρE : Representation E G W` with compatible `ℚ`-representation `ρQ` (`∀ g w, ρQ g w = ρE g w`),
there is an explicit `FDRep ℂ G` isomorphism
`ratBaseChangeFDRep ρQ ≅ piFDRep (fun σ : E →+* ℝ => baseChangeFDRep (Complex.ofRealHom.comp σ) ρE)`. -/
noncomputable def ratBaseChange_iso_piRealEmbeddings
    {E G W : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    [Group G] [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
    [FiniteDimensional E W]
    (ρE : Representation E G W) (ρQ : Representation ℚ G W)
    (hcompat : ∀ g w, ρQ g w = ρE g w) :
    haveI : FiniteDimensional ℚ W := Module.Finite.trans E W
    ratBaseChangeFDRep ρQ ≅
      piFDRep (fun σ : E →+* ℝ => baseChangeFDRep (Complex.ofRealHom.comp σ) ρE) := by
  have : FiniteDimensional ℚ W := Module.Finite.trans E W
  let compMap : ∀ σ : E →+* ℝ,
      TensorProduct ℚ ℂ W →ₗ[ℂ] (baseChangeFDRep (Complex.ofRealHom.comp σ) ρE) := fun σ =>
    letI : Algebra E ℂ := (Complex.ofRealHom.comp σ).toAlgebra
    let bil : ℂ →ₗ[ℚ] W →ₗ[ℚ] TensorProduct E ℂ W :=
      { toFun := fun c =>
          { toFun := fun w => c ⊗ₜ[E] w
            map_add' := fun w₁ w₂ => TensorProduct.tmul_add c w₁ w₂
            map_smul' := fun q w => by
              have hq : q • w = (algebraMap ℚ E q) • w := (algebraMap_smul E q w).symm
              have hsc : (algebraMap ℚ E q) • c = q • c := by
                rw [Algebra.smul_def, Algebra.smul_def]
                change (Complex.ofRealHom.comp σ) (algebraMap ℚ E q) * c = (algebraMap ℚ ℂ q) * c
                simp
              rw [hq, ← TensorProduct.smul_tmul, hsc, RingHom.id_apply, ← TensorProduct.smul_tmul'] }
        map_add' := fun c₁ c₂ => by ext w; exact TensorProduct.add_tmul c₁ c₂ w
        map_smul' := fun q c => by
          ext w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          exact (TensorProduct.smul_tmul' q c w).symm }
    let fQ : TensorProduct ℚ ℂ W →ₗ[ℚ] TensorProduct E ℂ W := TensorProduct.lift bil
    let fC : TensorProduct ℚ ℂ W →ₗ[ℂ] TensorProduct E ℂ W :=
      { toFun := fQ
        map_add' := fQ.map_add
        map_smul' := fun z t => by
          induction t using TensorProduct.inductionOn with
          | tmul c w =>
            change fQ ((z * c) ⊗ₜ[ℚ] w) = z • fQ (c ⊗ₜ[ℚ] w)
            simp [fQ, bil, TensorProduct.smul_tmul', smul_eq_mul]
          | add t₁ t₂ h₁ h₂ =>
            rw [smul_add, map_add, map_add, h₁, h₂, smul_add] }
    fC
  let Φ : TensorProduct ℚ ℂ W →ₗ[ℂ]
      (∀ σ : E →+* ℝ, baseChangeFDRep (Complex.ofRealHom.comp σ) ρE) :=
    LinearMap.pi compMap
  have hΦ_tmul : ∀ (c : ℂ) (w : W) (σ : E →+* ℝ),
      Φ (c ⊗ₜ[ℚ] w) σ =
        letI : Algebra E ℂ := (Complex.ofRealHom.comp σ).toAlgebra
        c ⊗ₜ[E] w := fun _ _ _ => rfl
  have hΦ_surj : Function.Surjective Φ := by
    obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ E
    have hα_inj : Function.Injective (fun σ : E →+* ℝ => σ α) := by
      intro σ₁ σ₂ heq
      have h1 : σ₁.toRatAlgHom = σ₂.toRatAlgHom := by
        apply AlgHom.ext_of_adjoin_eq_top (s := ({α} : Set E))
        · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (Algebra.IsAlgebraic.isAlgebraic α)]
          simp [hα]
        · intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          exact heq
      ext x
      exact DFunLike.congr_fun h1 x
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro y _
    have hy_sum : y = ∑ σ₀ : E →+* ℝ, Pi.single σ₀ (y σ₀) := by
      ext σ
      simp [Finset.sum_apply]
    rw [hy_sum]
    refine Submodule.sum_mem _ fun σ₀ _ => ?_
    let _ : Algebra E ℂ := (Complex.ofRealHom.comp σ₀).toAlgebra
    induction y σ₀ using TensorProduct.inductionOn with
    | add u v hu hv =>
      let u' : baseChangeFDRep (Complex.ofRealHom.comp σ₀) ρE := u
      let v' : baseChangeFDRep (Complex.ofRealHom.comp σ₀) ρE := v
      rcases hu with ⟨xu, hxu⟩
      rcases hv with ⟨xv, hxv⟩
      refine ⟨xu + xv, ?_⟩
      ext σ
      rw [map_add, Pi.add_apply, hxu, hxv]
      by_cases hσ : σ = σ₀
      · subst hσ
        change Pi.single (M := fun τ : E →+* ℝ => baseChangeFDRep (Complex.ofRealHom.comp τ) ρE) σ u' σ +
          Pi.single (M := fun τ : E →+* ℝ => baseChangeFDRep (Complex.ofRealHom.comp τ) ρE) σ v' σ =
          Pi.single (M := fun τ : E →+* ℝ => baseChangeFDRep (Complex.ofRealHom.comp τ) ρE) σ (u' + v') σ
        rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
      · change Pi.single (M := fun τ : E →+* ℝ => baseChangeFDRep (Complex.ofRealHom.comp τ) ρE) σ₀ u' σ +
          Pi.single (M := fun τ : E →+* ℝ => baseChangeFDRep (Complex.ofRealHom.comp τ) ρE) σ₀ v' σ =
          Pi.single (M := fun τ : E →+* ℝ => baseChangeFDRep (Complex.ofRealHom.comp τ) ρE) σ₀ (u' + v') σ
        rw [Pi.single_eq_of_ne hσ, Pi.single_eq_of_ne hσ, Pi.single_eq_of_ne hσ, add_zero]
    | tmul c w =>
      let P : Polynomial ℂ :=
        ∏ σ ∈ Finset.univ.erase σ₀,
          (((σ₀ α : ℂ) - (σ α : ℂ))⁻¹ • (Polynomial.X - Polynomial.C (σ α : ℂ)))
      have hP_eval : ∀ σ : E →+* ℝ, P.eval (σ α : ℂ) = if σ = σ₀ then 1 else 0 := by
        intro σ
        simp only [P, Polynomial.eval_prod, Polynomial.eval_smul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]
        by_cases hσ : σ = σ₀
        · subst hσ
          simp only [↓reduceIte]
          refine Finset.prod_eq_one fun τ hτ => ?_
          have hne : τ ≠ σ := (Finset.mem_erase.mp hτ).1
          have hαne : (σ α : ℂ) - (τ α : ℂ) ≠ 0 := by
            intro h0
            have hre : σ α = τ α := by
              have := congrArg Complex.re h0
              simpa using sub_eq_zero.mp this
            exact hne (hα_inj hre.symm)
          exact inv_mul_cancel₀ hαne
        · simp only [hσ, ↓reduceIte]
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hσ, Finset.mem_univ σ⟩) ?_
          simp
      refine ⟨∑ k ∈ P.support, (c * P.coeff k) ⊗ₜ[ℚ] (α ^ k • w), ?_⟩
      ext σ
      let _ : Algebra E ℂ := (Complex.ofRealHom.comp σ).toAlgebra
      have hstep :
          Φ (∑ k ∈ P.support, (c * P.coeff k) ⊗ₜ[ℚ] (α ^ k • w)) σ =
            (c * P.eval (σ α : ℂ)) ⊗ₜ[E] w := by
        rw [map_sum, Finset.sum_apply]
        have hterm : ∀ k ∈ P.support,
            Φ ((c * P.coeff k) ⊗ₜ[ℚ] (α ^ k • w)) σ =
              ((c * P.coeff k) * (σ α : ℂ) ^ k) ⊗ₜ[E] w := by
          intro k _
          have hsc : (α ^ k) • (c * P.coeff k) = (c * P.coeff k) * (σ α : ℂ) ^ k := by
            change (Complex.ofRealHom.comp σ) (α ^ k) * (c * P.coeff k) = _
            simp [map_pow, mul_comm]
          change (c * P.coeff k) ⊗ₜ[E] (α ^ k • w) = _
          rw [← TensorProduct.smul_tmul, hsc]
        have hsum_eq :
            ∑ k ∈ P.support, ((c * P.coeff k) * (σ α : ℂ) ^ k) ⊗ₜ[E] w =
              (c * P.eval (σ α : ℂ)) ⊗ₜ[E] w := by
          rw [← TensorProduct.sum_tmul, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
        exact (Finset.sum_congr rfl hterm).trans hsum_eq
      rw [hstep, hP_eval σ]
      by_cases hσ : σ = σ₀
      · subst hσ
        simp only [↓reduceIte, mul_one]
        exact (Pi.single_eq_same
          (M := fun τ : E →+* ℝ => baseChangeFDRep (Complex.ofRealHom.comp τ) ρE) σ _).symm
      · simp only [hσ, ↓reduceIte, mul_zero, TensorProduct.zero_tmul]
        exact (Pi.single_eq_of_ne
          (M := fun τ : E →+* ℝ => baseChangeFDRep (Complex.ofRealHom.comp τ) ρE) hσ _).symm
  have hfin_eq :
      Module.finrank ℂ (TensorProduct ℚ ℂ W) =
        Module.finrank ℂ (∀ σ : E →+* ℝ, baseChangeFDRep (Complex.ofRealHom.comp σ) ρE) := by
    rw [finrank_tensorProduct_complex, Module.finrank_pi_fintype]
    have hterm : ∀ σ : E →+* ℝ,
        Module.finrank ℂ (baseChangeFDRep (Complex.ofRealHom.comp σ) ρE) =
          Module.finrank E W := fun σ => by
      let _ : Algebra E ℂ := (Complex.ofRealHom.comp σ).toAlgebra
      exact finrank_tensorProduct_complex
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_realEmbeddings_eq_finrank]
    exact (Module.finrank_mul_finrank ℚ E W).symm
  have hΦ_bij : Function.Bijective Φ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hΦ_surj, hΦ_surj⟩
  have hΦ_equiv : ∀ (g : G) (t : TensorProduct ℚ ℂ W),
      Φ (LinearMap.baseChange ℂ (ρQ g) t) =
        fun σ : E →+* ℝ => (baseChangeFDRep (Complex.ofRealHom.comp σ) ρE).ρ g (Φ t σ) := by
    intro g t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂]
      funext σ
      simp [map_add]
    | tmul c w =>
      funext σ
      let _ : Algebra E ℂ := (Complex.ofRealHom.comp σ).toAlgebra
      change Φ (c ⊗ₜ[ℚ] ρQ g w) σ = c ⊗ₜ[E] ρE g w
      rw [hΦ_tmul, hcompat g w]
  exact mkFDRepIso (LinearEquiv.ofBijective Φ hΦ_bij) hΦ_equiv

/-! ### Part 3: Step 3 Orthogonal Idempotent Decomposition (`step3_mw_iso_of_orth_idempotents`) -/

/-- Complex base change of a `ℚ`-representation splits along any finite family of pairwise-orthogonal
`H₀`-equivariant `ℚ`-idempotents summing to `1`. -/
noncomputable def ratBaseChange_iso_pi_of_orth_idempotents
    {H₀ V : Type} [Group H₀] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρQ : Representation ℚ H₀ V) {m : ℕ} (e : Fin m → Module.End ℚ V)
    (he_idem : ∀ j, e j * e j = e j)
    (he_orth : ∀ j₁ j₂, j₁ ≠ j₂ → e j₁ * e j₂ = 0)
    (he_sum : ∑ j : Fin m, e j = 1)
    (he_comm : ∀ (h : H₀) (j : Fin m) (v : V), ρQ h (e j v) = e j (ρQ h v)) :
    let subRep : ∀ j : Fin m, Representation ℚ H₀ (LinearMap.range (e j)) := fun j =>
      { toFun := fun h =>
          { toFun := fun x =>
              ⟨ρQ h x.1, by
                rcases x.2 with ⟨v, hv⟩
                exact ⟨ρQ h v, by rw [← he_comm h j v, hv]⟩⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
        map_one' := by ext x; simp
        map_mul' := fun h₁ h₂ => by ext x; simp [map_mul] }
    ratBaseChangeFDRep ρQ ≅ piFDRep (fun j : Fin m => ratBaseChangeFDRep (subRep j)) := by
  intro subRep
  let Φ : TensorProduct ℚ ℂ V →ₗ[ℂ] (∀ j : Fin m, TensorProduct ℚ ℂ (LinearMap.range (e j))) :=
    LinearMap.pi fun j =>
      LinearMap.baseChange ℂ
        ({ toFun := fun v => ⟨e j v, ⟨v, rfl⟩⟩
           map_add' := fun u v => Subtype.ext (map_add (e j) u v)
           map_smul' := fun q v => Subtype.ext (map_smul (e j) q v) } : V →ₗ[ℚ] LinearMap.range (e j))
  let Ψ : (∀ j : Fin m, TensorProduct ℚ ℂ (LinearMap.range (e j))) →ₗ[ℂ] TensorProduct ℚ ℂ V :=
    ∑ j : Fin m, (LinearMap.baseChange ℂ (LinearMap.range (e j)).subtype).comp (LinearMap.proj j)
  have hΨΦ : ∀ t : TensorProduct ℚ ℂ V, Ψ (Φ t) = t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | tmul c v =>
      simp only [Ψ, Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.pi_apply, LinearMap.baseChange_tmul, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.coe_subtype]
      rw [← TensorProduct.tmul_sum]
      congr 1
      have h := congrArg (fun T : Module.End ℚ V => T v) he_sum
      simpa [LinearMap.sum_apply] using h
  have hΦΨ : ∀ f : ∀ j : Fin m, TensorProduct ℚ ℂ (LinearMap.range (e j)), Φ (Ψ f) = f := by
    intro f
    have hf_sum : f = ∑ k : Fin m, Pi.single k (f k) := by
      ext j; simp [Finset.sum_apply]
    rw [hf_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    induction f k using TensorProduct.inductionOn with
    | add u v hu hv =>
      rw [Pi.single_add, map_add, map_add, hu, hv]
    | tmul c x =>
      have hΨ_single :
          Ψ (Pi.single (M := fun j : Fin m => TensorProduct ℚ ℂ (LinearMap.range (e j)))
              k (c ⊗ₜ[ℚ] x)) = c ⊗ₜ[ℚ] x.1 := by
        simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      rw [hΨ_single]
      ext j
      change c ⊗ₜ[ℚ] (⟨e j x.1, ⟨x.1, rfl⟩⟩ : LinearMap.range (e j)) =
        Pi.single (M := fun j : Fin m => TensorProduct ℚ ℂ (LinearMap.range (e j))) k (c ⊗ₜ[ℚ] x) j
      by_cases hjk : j = k
      · subst hjk
        simp only [Pi.single_eq_same]
        congr 1
        apply Subtype.ext
        rcases x.2 with ⟨v, hv⟩
        rw [← hv]
        exact congrArg (fun T : Module.End ℚ V => T v) (he_idem j)
      · simp only [Pi.single_eq_of_ne hjk]
        have hzero : (⟨e j x.1, ⟨x.1, rfl⟩⟩ : LinearMap.range (e j)) = 0 := by
          apply Subtype.ext
          rcases x.2 with ⟨v, hv⟩
          rw [← hv]
          exact congrArg (fun T : Module.End ℚ V => T v) (he_orth j k hjk)
        rw [hzero, TensorProduct.tmul_zero]
  have hΦ_equiv : ∀ (h : H₀) (t : TensorProduct ℚ ℂ V),
      Φ (LinearMap.baseChange ℂ (ρQ h) t) =
        fun j : Fin m => LinearMap.baseChange ℂ (subRep j h) (Φ t j) := by
    intro h t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂]
      funext j
      simp [map_add]
    | tmul c v =>
      funext j
      change c ⊗ₜ[ℚ] (⟨e j (ρQ h v), _⟩ : LinearMap.range (e j)) =
        c ⊗ₜ[ℚ] (⟨ρQ h (e j v), _⟩ : LinearMap.range (e j))
      congr 1
      exact Subtype.ext (he_comm h j v).symm
  exact mkFDRepIso (LinearEquiv.ofLinearMap Φ Ψ (LinearMap.ext hΦΨ) (LinearMap.ext hΨΦ)) hΦ_equiv

/-- **Main Step 1(b) — Discharges `CyclicCMReductionData.step3_mw_iso` from Orthogonal Idempotents:**
Given an `H₁`-representation `ρQ_H₁` over `ℚ`, a subgroup `H₀ ≤ H₁`, pairwise-orthogonal
`H₀`-equivariant `ℚ`-idempotents `e_j` (`j : Fin m`) summing to `1`, and totally real number
fields `E'_j` acting on `LinearMap.range (e_j)` compatibly with `ℚ` and `H₀` (`splitRepE j`),
constructs the exact `CyclicCMReductionData.step3_mw_iso` isomorphism:
`resFDRep H₀.subtype (ratBaseChangeFDRep ρQ_H₁) ≅ piFDRep fun j => piFDRep fun σ => baseChangeFDRep (ofRealHom ∘ σ) (splitRepE j)`. -/
noncomputable def step3_mw_iso_of_orth_idempotents
    {H₁ V : Type} [Group H₁] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρQ_H₁ : Representation ℚ H₁ V) (H₀ : Subgroup H₁)
    {m : ℕ} (e : Fin m → Module.End ℚ V)
    (he_idem : ∀ j, e j * e j = e j)
    (he_orth : ∀ j₁ j₂, j₁ ≠ j₂ → e j₁ * e j₂ = 0)
    (he_sum : ∑ j : Fin m, e j = 1)
    (he_comm : ∀ (h : H₀) (j : Fin m) (v : V), ρQ_H₁ (h : H₁) (e j v) = e j (ρQ_H₁ (h : H₁) v))
    (E' : Fin m → Type) [∀ j, Field (E' j)] [∀ j, NumberField (E' j)]
    [∀ j, NumberField.IsTotallyReal (E' j)]
    [∀ j, Module (E' j) (LinearMap.range (e j))]
    [∀ j, IsScalarTower ℚ (E' j) (LinearMap.range (e j))]
    [∀ j, FiniteDimensional (E' j) (LinearMap.range (e j))]
    (splitRepE : ∀ j : Fin m, Representation (E' j) H₀ (LinearMap.range (e j)))
    (hsplit_compat : ∀ (j : Fin m) (h : H₀) (x : LinearMap.range (e j)),
      (splitRepE j h x).1 = ρQ_H₁ (h : H₁) x.1) :
    resFDRep H₀.subtype (ratBaseChangeFDRep ρQ_H₁) ≅
      piFDRep (fun j : Fin m =>
        piFDRep (fun σ : E' j →+* ℝ =>
          baseChangeFDRep (Complex.ofRealHom.comp σ) (splitRepE j))) := by
  have iso1 : resFDRep H₀.subtype (ratBaseChangeFDRep ρQ_H₁) ≅
      ratBaseChangeFDRep (ρQ_H₁.comp H₀.subtype) :=
    (ratBaseChange_res_iso H₀.subtype ρQ_H₁).symm
  let iso2 := ratBaseChange_iso_pi_of_orth_idempotents (ρQ_H₁.comp H₀.subtype) e
    he_idem he_orth he_sum he_comm
  let iso3 := piFDRep_iso_of_iso fun j : Fin m =>
    ratBaseChange_iso_piRealEmbeddings (E := E' j) (splitRepE j)
      ({ toFun := fun h =>
          { toFun := fun x =>
              ⟨ρQ_H₁ (h : H₁) x.1, by
                rcases x.2 with ⟨v, hv⟩
                exact ⟨ρQ_H₁ (h : H₁) v, by rw [← he_comm h j v, hv]⟩⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
         map_one' := by ext x; simp
         map_mul' := fun h₁ h₂ => by ext x; simp [map_mul] } :
        Representation ℚ H₀ (LinearMap.range (e j)))
      (fun h x => Subtype.ext (hsplit_compat j h x).symm)
  exact iso1 ≪≫ iso2 ≪≫ iso3

/-! ### Part 4: Rational Mordell–Weil Complexification on `SelfAdjointRMSystem` (`rm_ratMW_iso_mwRep`) -/

/-- **Main Step 1(c) — Rational-to-Per-Embedding Mordell–Weil Identification (`rm_ratMW_iso_mwRep`):**
For any `SelfAdjointRMSystem F R P E` (with `ℚ`-action on `S.mwSpaceK` compatible with `E` and
`S.mwRepE`), the `Gal(K/P)`-invariants of the rational complexification `ℂ ⊗_ℚ A(K)` are
canonically isomorphic as a `FDRep ℂ (P ≃ₐ[F] P)` to `S.mwRep = ⨁_{σ : E ↪ ℝ} V_{P, σ}`. -/
noncomputable def rm_ratMW_iso_mwRep {F R P E : Type}
    [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E)
    [Module ℚ S.mwSpaceK] [IsScalarTower ℚ E S.mwSpaceK]
    (ρQ : Representation ℚ (S.K ≃ₐ[F] S.K) S.mwSpaceK)
    (hcompat : ∀ g w, ρQ g w = S.mwRepE g w) :
    haveI : FiniteDimensional ℚ S.mwSpaceK := Module.Finite.trans E S.mwSpaceK
    invariantsFDRep (AlgEquiv.restrictNormalHom P) (AlgEquiv.restrictNormalHom_surjective S.K)
      (ratBaseChangeFDRep ρQ) ≅ S.mwRep := by
  have : FiniteDimensional ℚ S.mwSpaceK := Module.Finite.trans E S.mwSpaceK
  let isoK := ratBaseChange_iso_piRealEmbeddings S.mwRepE ρQ hcompat
  let isoInv := invariantsFDRep_iso_of_iso (AlgEquiv.restrictNormalHom P)
    (AlgEquiv.restrictNormalHom_surjective S.K) isoK
  let isoPi := invariantsFDRep_pi_iso (AlgEquiv.restrictNormalHom P)
    (AlgEquiv.restrictNormalHom_surjective S.K) S.mwRepSigmaK
  exact isoInv ≪≫ isoPi

end BSDArtinCMRM.Proofs
