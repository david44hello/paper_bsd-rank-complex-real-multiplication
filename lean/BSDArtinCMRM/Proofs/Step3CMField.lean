-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Proofs.AlgebraicReductionsB
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.NumberTheory.NumberField.CMField

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators TensorProduct

/-! ### Theorem 2.4 Step 3 — Complete CM-Field & Totally-Real Fixed-Subfield Deduction

Connects `cm_step3_double_centralizer_division` (commutativity and `M`-degree `e₀` of the fixed
division algebra `D₀ = fixedSubalgebra φ_mat = { X ∈ M_{e₀}(M) | φ_mat X = X }`) and
`cm_step3_rosati_positivity_cm` (positive-trace `ℝ`-involution on `Fin g → ℂ` equals componentwise
complex conjugation) to deduce the full `NumberField.IsTotallyReal E'` and `NumberField.IsCMField`
instances (frozen `manuscript.tex` L644–695):
1. Given the supplied real splitting `φ : ℝ ⊗_ℚ M' ≃ₐ[ℝ] (Fin g → ℂ)` and `HasPositiveTraceInvolution`
   on the transported involution `transportedRealInvolution dag hdag_inv φ` on the real tensor
   product, proves `φ (1 ⊗ dag x) i = star (φ (1 ⊗ x) i)` for all `x : M'` and `i : Fin g`.
2. Defines `E' := fixedSubfieldOfInvolution dag` (`{ x : M' | dag x = x }`, the exact totally real
   field matching `CyclicCMReductionData.splitField`) and proves `NumberField.IsTotallyReal E'`
   with `[E' : ℚ] = g`.
3. Proves `NumberField.IsCMField M'` (the intermediate CM field), `[M' : E'] = 2`,
   `IsEmpty (M' →+* ℝ)`, and that `dag` is the unique nontrivial `E'`-automorphism of `M'`.
4. Connects end-to-end to `cm_step3_double_centralizer_division` directly on the fixed subalgebra
   `fixedSubalgebra φ_mat` before proving commutativity (with ZERO `Proofs` dependencies in
   statement types!). -/

/-- **Theorem 2.4 Step 3 (Complete CM-Field & Totally-Real Fixed-Subfield Deduction)**
(`thm:cm-cyclic-red`, frozen `manuscript.tex` L650–695):
Let `M'` be a number field with a `ℚ`-algebra involution `dag : M' ≃ₐ[ℚ] M'` (`dag ∘ dag = id`)
and an `ℝ`-algebra isomorphism `φ : ℝ ⊗_ℚ M' ≃ₐ[ℝ] (Fin g → ℂ)` whose transported involution
`dagR = transportedRealInvolution dag hdag_inv φ` satisfies `HasPositiveTraceInvolution dagR`.
Let `E' = fixedSubfieldOfInvolution dag`. Then:
1. `φ (1 ⊗ dag x) i = star (φ (1 ⊗ x) i)` for every `x : M'` and `i : Fin g`;
2. `E'` is a totally real number field (`NumberField.IsTotallyReal E'`) of degree `[E' : ℚ] = g`;
3. `M'` is a CM number field (`NumberField.IsCMField M'`) with `[M' : E'] = 2` and
   `IsEmpty (M' →+* ℝ)`;
4. `dag` is nontrivial (`∃ x, dag x ≠ x`) and is the unique nontrivial `E'`-automorphism of `M'`. -/
theorem cm_step3_rosati_forces_cm_field
    {M' : Type} [Field M'] [NumberField M'] {g : ℕ}
    (dag : M' ≃ₐ[ℚ] M') (hdag_inv : ∀ x : M', dag (dag x) = x)
    (φ : TensorProduct ℚ ℝ M' ≃ₐ[ℝ] (Fin g → ℂ))
    (hpos : HasPositiveTraceInvolution (transportedRealInvolution dag hdag_inv φ)) :
    let E' := fixedSubfieldOfInvolution dag
    (∀ (x : M') (i : Fin g), φ (1 ⊗ₜ[ℚ] dag x) i = star (φ (1 ⊗ₜ[ℚ] x) i)) ∧
    NumberField.IsTotallyReal E' ∧
    Module.finrank ℚ E' = g ∧
    NumberField.IsCMField M' ∧
    Module.finrank E' M' = 2 ∧
    IsEmpty (M' →+* ℝ) ∧
    (∃ x : M', dag x ≠ x) ∧
    (∀ σ : M' ≃ₐ[E'] M', σ = AlgEquiv.refl ∨ ∀ x : M', σ x = dag x) := by
  classical
  intro E'
  -- Step 1: Rosati positivity forces transported involution = componentwise star.
  have hdag_star : ∀ (x : M') (i : Fin g), φ (1 ⊗ₜ[ℚ] dag x) i = star (φ (1 ⊗ₜ[ℚ] x) i) := by
    intro x i
    have h1 := cm_step3_rosati_positivity_cm (transportedRealInvolution dag hdag_inv φ) hpos
      (φ (1 ⊗ₜ[ℚ] x)) i
    have h2 : transportedRealInvolution dag hdag_inv φ (φ (1 ⊗ₜ[ℚ] x)) = φ (1 ⊗ₜ[ℚ] dag x) := by
      simp [transportedRealInvolution, baseChangeInvolutionR]
    rwa [h2] at h1
  -- Step 2: Compute [M' : ℚ] = 2 * g and classify all 2 * g complex embeddings of M'.
  have hfin_M' : Module.finrank ℚ M' = 2 * g := by
    have hbase : Module.finrank ℝ (TensorProduct ℚ ℝ M') = Module.finrank ℚ M' := by
      let b := Module.finBasis ℚ M'
      rw [Module.finrank_eq_card_basis (b.baseChange ℝ), Module.finrank_eq_card_basis b]
      simp
    have hphi : Module.finrank ℝ (TensorProduct ℚ ℝ M') = Module.finrank ℝ (Fin g → ℂ) :=
      φ.toLinearEquiv.finrank_eq
    have hfinC : Module.finrank ℝ (Fin g → ℂ) = 2 * g := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Complex.finrank_real_complex, mul_comm]
    omega
  have hg_pos : 0 < g := by
    have hpos_M' : 0 < Module.finrank ℚ M' := Module.finrank_pos
    omega
  let emb : Fin g → (M' →+* ℂ) := fun i =>
    { toFun := fun x => φ (1 ⊗ₜ[ℚ] x) i
      map_one' := by
        have h1 : (1 : TensorProduct ℚ ℝ M') = 1 ⊗ₜ[ℚ] (1 : M') := rfl
        rw [← h1, map_one]; rfl
      map_mul' := fun x y => by
        have hm : (1 : ℝ) ⊗ₜ[ℚ] (x * y) = ((1 : ℝ) ⊗ₜ[ℚ] x) * ((1 : ℝ) ⊗ₜ[ℚ] y) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hm, map_mul]; rfl
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]; rfl
      map_add' := fun x y => by rw [TensorProduct.tmul_add, map_add]; rfl }
  let conjEmb : Fin g → (M' →+* ℂ) := fun i => (starRingEnd ℂ).comp (emb i)
  have hphi_linear : ∀ (z : TensorProduct ℚ ℝ M') (i : Fin g),
      ∃ (r_fn : Fin g → ℂ), r_fn = φ z := fun z _ => ⟨φ z, rfl⟩
  have hemb_inj : Function.Injective emb := by
    intro i j hij
    by_contra hne
    have hall : ∀ z : TensorProduct ℚ ℝ M', φ z i = φ z j := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul r x =>
        have hrx : r ⊗ₜ[ℚ] x = r • ((1 : ℝ) ⊗ₜ[ℚ] x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hrx, map_smul]
        have hx : φ (1 ⊗ₜ[ℚ] x) i = φ (1 ⊗ₜ[ℚ] x) j := RingHom.congr_fun hij x
        change r • φ (1 ⊗ₜ[ℚ] x) i = r • φ (1 ⊗ₜ[ℚ] x) j
        rw [hx]
      | add z₁ z₂ h₁ h₂ =>
        rw [map_add]
        change φ z₁ i + φ z₂ i = φ z₁ j + φ z₂ j
        rw [h₁, h₂]
    have hcontra := hall (φ.symm (Pi.single i (1 : ℂ)))
    rw [φ.apply_symm_apply] at hcontra
    simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at hcontra
  have hemb_ne_conj : ∀ i j : Fin g, emb i ≠ conjEmb j := by
    intro i j hij
    have hall : ∀ z : TensorProduct ℚ ℝ M', φ z i = star (φ z j) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul r x =>
        have hrx : r ⊗ₜ[ℚ] x = r • ((1 : ℝ) ⊗ₜ[ℚ] x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hrx, map_smul]
        have hx : φ (1 ⊗ₜ[ℚ] x) i = star (φ (1 ⊗ₜ[ℚ] x) j) := RingHom.congr_fun hij x
        change (r : ℂ) * φ (1 ⊗ₜ[ℚ] x) i = star ((r : ℂ) * φ (1 ⊗ₜ[ℚ] x) j)
        rw [hx, star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal]
      | add z₁ z₂ h₁ h₂ =>
        rw [map_add]
        change φ z₁ i + φ z₂ i = star (φ z₁ j + φ z₂ j)
        rw [h₁, h₂, star_add]
    by_cases hij_eq : i = j
    · subst hij_eq
      have hcontra := hall (φ.symm (Pi.single i Complex.I))
      rw [φ.apply_symm_apply] at hcontra
      simp [Pi.single_eq_same] at hcontra
      have him := congrArg Complex.im hcontra
      norm_num at him
    · have hcontra := hall (φ.symm (Pi.single i (1 : ℂ)))
      rw [φ.apply_symm_apply] at hcontra
      simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij_eq)] at hcontra
  let allEmb : Fin g ⊕ Fin g → (M' →+* ℂ) := Sum.elim emb conjEmb
  have hallEmb_inj : Function.Injective allEmb := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hemb_inj h)
    · exact (hemb_ne_conj i j h).elim
    · exact (hemb_ne_conj j i h.symm).elim
    · refine congrArg Sum.inr (hemb_inj ?_)
      ext x
      have hx := congrArg (starRingEnd ℂ) (RingHom.congr_fun h x)
      simpa [allEmb, conjEmb] using hx
  have hallEmb_surj : Function.Surjective allEmb := by
    refine (Fintype.bijective_iff_injective_and_card allEmb).mpr ⟨hallEmb_inj, ?_⟩ |>.2
    rw [Fintype.card_sum, Fintype.card_fin, NumberField.Embeddings.card M' ℂ, hfin_M']
    omega
  -- Step 3: Every complex embedding ψ : M' →+* ℂ satisfies ψ (dag x) = star (ψ x) and is non-real.
  have hall_conj : ∀ (ψ : M' →+* ℂ) (x : M'), ψ (dag x) = star (ψ x) := by
    intro ψ x
    obtain ⟨s, rfl⟩ := hallEmb_surj ψ
    rcases s with i | i
    · exact hdag_star x i
    · change star (φ (1 ⊗ₜ[ℚ] dag x) i) = star (star (φ (1 ⊗ₜ[ℚ] x) i))
      rw [hdag_star x i]
  have hall_not_real : ∀ ψ : M' →+* ℂ, ¬ NumberField.ComplexEmbedding.IsReal ψ := by
    intro ψ hreal
    have hconj_eq : (starRingEnd ℂ).comp ψ = ψ :=
      NumberField.ComplexEmbedding.isReal_iff.mp hreal
    obtain ⟨s, rfl⟩ := hallEmb_surj ψ
    rcases s with i | i
    · exact hemb_ne_conj i i hconj_eq.symm
    · apply hemb_ne_conj i i
      ext x
      have hx := congrArg (starRingEnd ℂ) (RingHom.congr_fun hconj_eq x)
      exact (by simpa [allEmb, conjEmb] using hx : starRingEnd ℂ (emb i x) = emb i x).symm
  have hM'_tc : NumberField.IsTotallyComplex M' :=
    ⟨fun v => NumberField.InfinitePlace.not_isReal_iff_isComplex.mp fun hr =>
      hall_not_real v.embedding (NumberField.InfinitePlace.isReal_iff.mp hr)⟩
  have hM'_no_real : IsEmpty (M' →+* ℝ) :=
    ⟨fun τ => hall_not_real (Complex.ofRealHom.comp τ)
      (NumberField.ComplexEmbedding.isReal_iff.mpr (by ext x; simp))⟩
  -- Step 4: dag ≠ id, find nonzero skew β with dag β = -β, and prove [M' : E'] = 2, [E' : ℚ] = g.
  have hdag_nontriv : ∃ x : M', dag x ≠ x := by
    by_contra hall
    push Not at hall
    let i0 : Fin g := ⟨0, hg_pos⟩
    apply hemb_ne_conj i0 i0
    ext x
    have h1 := hdag_star x i0
    rw [hall x] at h1
    exact h1
  obtain ⟨α, hα⟩ := hdag_nontriv
  let β : M' := α - dag α
  have hβ_ne : β ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  have hβ_skew : dag β = -β := by
    dsimp only [β]
    rw [map_sub, hdag_inv α, neg_sub]
  have htwo_ne : (2 : M') ≠ 0 := two_ne_zero
  -- Build explicit E'-basis of M' of cardinality 2: {1, β}.
  let pairEquiv : (Fin 2 → E') ≃ₗ[E'] M' :=
    { toFun := fun c => (c 0 : M') + (c 1 : M') * β
      invFun := fun x =>
        ![⟨(x + dag x) / 2, by
            change dag ((x + dag x) / 2) = (x + dag x) / 2
            rw [map_div₀, map_add, hdag_inv x, map_ofNat, add_comm]⟩,
          ⟨(x - dag x) / (2 * β), by
            change dag ((x - dag x) / (2 * β)) = (x - dag x) / (2 * β)
            rw [map_div₀, map_sub, hdag_inv x, map_mul, map_ofNat, hβ_skew]
            field_simp [htwo_ne, hβ_ne]
            ring⟩]
      map_add' := fun u v => by simp only [Pi.add_apply, Subfield.coe_add]; ring
      map_smul' := fun s v => by
        change ((s * v 0 : E') : M') + ((s * v 1 : E') : M') * β =
          (s : M') * ((v 0 : M') + (v 1 : M') * β)
        simp only [Subfield.coe_mul]; ring
      left_inv := fun c => by
        ext k
        fin_cases k
        · change ((c 0 : M') + (c 1 : M') * β + dag ((c 0 : M') + (c 1 : M') * β)) / 2 = (c 0 : M')
          rw [map_add, map_mul, (c 0).2, (c 1).2, hβ_skew]
          field_simp [htwo_ne]; ring
        · change ((c 0 : M') + (c 1 : M') * β - dag ((c 0 : M') + (c 1 : M') * β)) / (2 * β) =
            (c 1 : M')
          rw [map_add, map_mul, (c 0).2, (c 1).2, hβ_skew]
          field_simp [htwo_ne, hβ_ne]; ring
      right_inv := fun x => by
        change (x + dag x) / 2 + (x - dag x) / (2 * β) * β = x
        field_simp [htwo_ne, hβ_ne]; ring }
  have hfin_quad : Module.finrank E' M' = 2 := by
    rw [← pairEquiv.finrank_eq, Module.finrank_fin_fun]
  have hfin_E' : Module.finrank ℚ E' = g := by
    have hmul := Module.finrank_mul_finrank ℚ E' M'
    rw [hfin_quad, hfin_M'] at hmul
    omega
  -- Step 5: E' is a totally real number field.
  have hE'_tr : NumberField.IsTotallyReal E' := by
    refine ⟨fun v => NumberField.InfinitePlace.isReal_iff.mpr
      (NumberField.ComplexEmbedding.isReal_iff.mpr ?_)⟩
    let _ : Algebra E' ℂ := v.embedding.toAlgebra
    have : FiniteDimensional E' M' := Module.finite_of_finrank_pos (by omega)
    have : Algebra.IsAlgebraic E' M' := Algebra.IsAlgebraic.of_finite E' M'
    let psiExt : M' →ₐ[E'] ℂ := IsAlgClosed.lift
    ext x
    have hcomp : psiExt (x : M') = v.embedding x := psiExt.commutes x
    have hconj_x : psiExt (dag (x : M')) = star (psiExt (x : M')) :=
      hall_conj psiExt.toRingHom (x : M')
    change star (v.embedding x) = v.embedding x
    rw [← hcomp, ← hconj_x, x.2]
  -- Step 6: M' is a CM field via NumberField.IsCMField.ofCMExtension.
  have : NumberField.IsTotallyReal E' := hE'_tr
  have : NumberField.IsTotallyComplex M' := hM'_tc
  have : Algebra.IsQuadraticExtension E' M' := ⟨hfin_quad⟩
  have hM'_cm : NumberField.IsCMField M' := NumberField.IsCMField.ofCMExtension E' M'
  -- Step 7: dag is the unique nontrivial E'-automorphism of M'.
  have hdag_unique : ∀ σ : M' ≃ₐ[E'] M', σ = AlgEquiv.refl ∨ ∀ x : M', σ x = dag x := by
    intro σ
    have hσE : ∀ c : E', σ (c : M') = (c : M') := fun c => σ.commutes c
    have hβ2_mem : β ^ 2 ∈ E' := by
      change dag (β ^ 2) = β ^ 2
      rw [map_pow, hβ_skew, neg_sq]
    have hσβ2 : (σ β) ^ 2 = β ^ 2 := by
      rw [← map_pow]
      exact hσE ⟨β ^ 2, hβ2_mem⟩
    have hfac : (σ β - β) * (σ β + β) = 0 := by linear_combination hσβ2
    rcases mul_eq_zero.mp hfac with hposβ | hnegβ
    · left
      ext x
      have hx : x = (pairEquiv.symm x 0 : M') + (pairEquiv.symm x 1 : M') * β :=
        (pairEquiv.apply_symm_apply x).symm
      change σ x = x
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      rw [map_add, map_mul, hσE (pairEquiv.symm x 0), hσE (pairEquiv.symm x 1),
        sub_eq_zero.mp hposβ]
    · right
      intro x
      have hx : x = (pairEquiv.symm x 0 : M') + (pairEquiv.symm x 1 : M') * β :=
        (pairEquiv.apply_symm_apply x).symm
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      rw [map_add, map_mul, map_add, map_mul, hσE (pairEquiv.symm x 0), hσE (pairEquiv.symm x 1),
        (pairEquiv.symm x 0).2, (pairEquiv.symm x 1).2,
        eq_neg_of_add_eq_zero_left hnegβ, hβ_skew]
  exact ⟨hdag_star, hE'_tr, hfin_E', hM'_cm, hfin_quad, hM'_no_real, ⟨α, hα⟩, hdag_unique⟩

/-- The fixed division algebra `D₀ = { X ∈ M_{e₀}(M) | φ_mat X = X }` as a dedicated internal
carrier type parameterized by `(φ_mat, hdiv)`, equipped with its deduced commutative `Field`,
`CharZero`, `Algebra M`, and `NumberField` instances (explicitly identified with
`fixedSubalgebra φ_mat` via `FixedDivAlg.algEquivSubalgebra`). -/
@[ext]
structure FixedDivAlg {M : Type} [Field M] {e₀ : ℕ} [NeZero e₀]
    (φ_mat : Matrix (Fin e₀) (Fin e₀) M ≃ₐ[M] Matrix (Fin e₀) (Fin e₀) M)
    (hdiv : ∀ X : Matrix (Fin e₀) (Fin e₀) M, φ_mat X = X → X ≠ 0 →
      ∃ Y : Matrix (Fin e₀) (Fin e₀) M, φ_mat Y = Y ∧ X * Y = 1 ∧ Y * X = 1) : Type where
  val : Matrix (Fin e₀) (Fin e₀) M
  prop : φ_mat val = val

section FixedDivAlgInstances

variable {M : Type} [Field M] {e₀ : ℕ} [NeZero e₀]
  {φ_mat : Matrix (Fin e₀) (Fin e₀) M ≃ₐ[M] Matrix (Fin e₀) (Fin e₀) M}
  {hdiv : ∀ X : Matrix (Fin e₀) (Fin e₀) M, φ_mat X = X → X ≠ 0 →
    ∃ Y : Matrix (Fin e₀) (Fin e₀) M, φ_mat Y = Y ∧ X * Y = 1 ∧ Y * X = 1}

/-- Bijection between `FixedDivAlg φ_mat hdiv` and `fixedSubalgebra φ_mat`. -/
def FixedDivAlg.equivSubalgebra : FixedDivAlg φ_mat hdiv ≃ fixedSubalgebra φ_mat where
  toFun A := ⟨A.val, A.prop⟩
  invFun A := ⟨A.1, A.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : CommRing (FixedDivAlg φ_mat hdiv) :=
  let instRing : Ring (FixedDivAlg φ_mat hdiv) :=
    FixedDivAlg.equivSubalgebra.ring
  { instRing with
    mul_comm := fun A B => FixedDivAlg.ext
      ((cm_step3_double_centralizer_division φ_mat hdiv).1 A.val B.val A.prop B.prop) }

noncomputable instance : Field (FixedDivAlg φ_mat hdiv) := by
  classical
  exact
    { (inferInstance : CommRing (FixedDivAlg φ_mat hdiv)) with
      exists_pair_ne := ⟨⟨0, map_zero φ_mat⟩, ⟨1, map_one φ_mat⟩,
        fun h => zero_ne_one (congrArg FixedDivAlg.val h)⟩
      inv := fun A => if h : A = 0 then 0 else
        let hex := hdiv A.val A.prop (fun h0 => h (FixedDivAlg.ext h0))
        ⟨hex.choose, hex.choose_spec.1⟩
      mul_inv_cancel := fun A hA => by
        change A * (if h : A = 0 then 0 else _) = 1
        simp only [hA, ↓reduceDIte]
        have hspec := (hdiv A.val A.prop (fun h0 => hA (FixedDivAlg.ext h0))).choose_spec
        exact FixedDivAlg.ext hspec.2.1
      inv_zero := by
        change (if h : (0 : FixedDivAlg φ_mat hdiv) = 0 then 0 else _) = 0
        simp
      nnqsmul := _
      qsmul := _ }

noncomputable instance : Algebra M (FixedDivAlg φ_mat hdiv) :=
  RingHom.toAlgebra
    { toFun := fun c => ⟨algebraMap M (Matrix (Fin e₀) (Fin e₀) M) c, φ_mat.commutes c⟩
      map_one' := FixedDivAlg.ext (map_one _)
      map_mul' := fun a b => FixedDivAlg.ext (map_mul _ a b)
      map_zero' := FixedDivAlg.ext (map_zero _)
      map_add' := fun a b => FixedDivAlg.ext (map_add _ a b) }

instance [CharZero M] : CharZero (FixedDivAlg φ_mat hdiv) :=
  charZero_of_injective_algebraMap (algebraMap M (FixedDivAlg φ_mat hdiv)).injective

instance [CharZero M] : IsScalarTower ℚ M (FixedDivAlg φ_mat hdiv) :=
  IsScalarTower.of_algebraMap_eq fun q => by
    have h1 : algebraMap ℚ (FixedDivAlg φ_mat hdiv) q = (q : FixedDivAlg φ_mat hdiv) := rfl
    have h2 : algebraMap M (FixedDivAlg φ_mat hdiv) (algebraMap ℚ M q) =
        (q : FixedDivAlg φ_mat hdiv) := by
      rw [eq_ratCast, map_ratCast]
    exact h1.trans h2.symm

/-- `M`-linear equivalence identifying `FixedDivAlg φ_mat hdiv` with `fixedSubalgebra φ_mat`. -/
noncomputable def FixedDivAlg.linearEquivSubalgebra :
    FixedDivAlg φ_mat hdiv ≃ₗ[M] fixedSubalgebra φ_mat where
  toFun A := ⟨A.val, A.prop⟩
  invFun A := ⟨A.1, A.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c A := Subtype.ext (by
    change algebraMap M (Matrix (Fin e₀) (Fin e₀) M) c * A.val = c • A.val
    rw [Algebra.smul_def])

instance [NumberField M] : NumberField (FixedDivAlg φ_mat hdiv) := by
  have hfd_M : FiniteDimensional M (FixedDivAlg φ_mat hdiv) :=
    (FixedDivAlg.linearEquivSubalgebra (φ_mat := φ_mat) (hdiv := hdiv)).symm.finiteDimensional
  have hfd_Q : FiniteDimensional ℚ (FixedDivAlg φ_mat hdiv) :=
    FiniteDimensional.trans ℚ M (FixedDivAlg φ_mat hdiv)
  exact ⟨⟩

/-- `M`-algebra equivalence identifying `fixedSubalgebra φ_mat` with `FixedDivAlg φ_mat hdiv`. -/
noncomputable def FixedDivAlg.algEquivFromSubalgebra :
    fixedSubalgebra φ_mat ≃ₐ[M] FixedDivAlg φ_mat hdiv where
  toFun A := ⟨A.1, A.2⟩
  invFun A := ⟨A.val, A.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end FixedDivAlgInstances

/-- **Theorem 2.4 Step 3 (Challenge-Independent End-to-End Division-Algebra-to-CM-Field Deduction)**
(`thm:cm-cyclic-red`, frozen `manuscript.tex` L628–695):
Stated directly on the raw `Subalgebra M (Matrix (Fin e₀) (Fin e₀) M)` `fixedSubalgebra φ_mat`
with ZERO `Proofs` dependencies in the statement signature!
Given a number field `M`, `e₀ ≥ 1`, an `M`-algebra automorphism `φ_mat` of `M_{e₀}(M)` whose fixed
subalgebra `D₀ = fixedSubalgebra φ_mat` is a division ring (`hdiv`), a `ℚ`-algebra involution
`dag : D₀ ≃ₐ[ℚ] D₀`, and an `ℝ`-algebra isomorphism `φ_R : ℝ ⊗_ℚ D₀ ≃ₐ[ℝ] (Fin g → ℂ)` with
supplied `HasPositiveTraceInvolution` on `transportedRealInvolution dag hdag_inv φ_R`, proves that
`D₀` is `M`-algebra isomorphic (`iso : fixedSubalgebra φ_mat ≃ₐ[M] M'`) to a CM number field `M'`
such that, transporting `dag` to `dagM'` on `M'` and setting `E' = fixedSubfieldOfInvolution dagM'`:
1. `[M' : M] = e₀`;
2. `φ_R (1 ⊗ dag x) i = star (φ_R (1 ⊗ x) i)` for all `x : fixedSubalgebra φ_mat`, `i : Fin g`;
3. `E'` is a totally real number field (`NumberField.IsTotallyReal E'`) of degree `[E' : ℚ] = g`;
4. `M'` is a CM number field (`NumberField.IsCMField M'`) with `[M' : E'] = 2`,
   `IsEmpty (M' →+* ℝ)`, and `dagM'` as the unique nontrivial `E'`-automorphism of `M'`. -/
theorem cm_step3_fixed_division_algebra_is_cm_field
    {M : Type} [Field M] [NumberField M] {e₀ g : ℕ} [NeZero e₀]
    (φ_mat : Matrix (Fin e₀) (Fin e₀) M ≃ₐ[M] Matrix (Fin e₀) (Fin e₀) M)
    (hdiv : ∀ X : Matrix (Fin e₀) (Fin e₀) M, φ_mat X = X → X ≠ 0 →
      ∃ Y : Matrix (Fin e₀) (Fin e₀) M, φ_mat Y = Y ∧ X * Y = 1 ∧ Y * X = 1)
    (dag : fixedSubalgebra φ_mat ≃ₐ[ℚ] fixedSubalgebra φ_mat)
    (hdag_inv : ∀ x, dag (dag x) = x)
    (φ_R : TensorProduct ℚ ℝ (fixedSubalgebra φ_mat) ≃ₐ[ℝ] (Fin g → ℂ))
    (hpos : HasPositiveTraceInvolution (transportedRealInvolution dag hdag_inv φ_R)) :
    ∃ (M' : Type) (_ : Field M') (_ : NumberField M') (_ : Algebra M M')
      (_ : IsScalarTower ℚ M M') (iso : fixedSubalgebra φ_mat ≃ₐ[M] M'),
      let dagM' : M' ≃ₐ[ℚ] M' :=
        (iso.restrictScalars ℚ).symm.trans (dag.trans (iso.restrictScalars ℚ))
      let E' := fixedSubfieldOfInvolution dagM'
      Module.finrank M M' = e₀ ∧
      (∀ (x : fixedSubalgebra φ_mat) (i : Fin g),
        φ_R (1 ⊗ₜ[ℚ] dag x) i = star (φ_R (1 ⊗ₜ[ℚ] x) i)) ∧
      NumberField.IsTotallyReal E' ∧
      Module.finrank ℚ E' = g ∧
      NumberField.IsCMField M' ∧
      Module.finrank E' M' = 2 ∧
      IsEmpty (M' →+* ℝ) ∧
      (∃ x : M', dagM' x ≠ x) ∧
      (∀ σ : M' ≃ₐ[E'] M', σ = AlgEquiv.refl ∨ ∀ x : M', σ x = dagM' x) := by
  let M' := FixedDivAlg φ_mat hdiv
  let iso : fixedSubalgebra φ_mat ≃ₐ[M] M' := FixedDivAlg.algEquivFromSubalgebra
  let isoQ : fixedSubalgebra φ_mat ≃ₐ[ℚ] M' := iso.restrictScalars ℚ
  let dagM' : M' ≃ₐ[ℚ] M' := isoQ.symm.trans (dag.trans isoQ)
  have hdagM'_inv : ∀ y : M', dagM' (dagM' y) = y := fun y => by
    simp [dagM', hdag_inv]
  let baseIsoR : TensorProduct ℚ ℝ (fixedSubalgebra φ_mat) ≃ₐ[ℝ] TensorProduct ℚ ℝ M' :=
    { toFun := Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) isoQ.toAlgHom
      invFun := Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) isoQ.symm.toAlgHom
      left_inv := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul r x => simp
        | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
      right_inv := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul r y => simp
        | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
      map_mul' := (Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) isoQ.toAlgHom).map_mul
      map_add' := (Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) isoQ.toAlgHom).map_add
      commutes' := fun r => by
        change (Algebra.TensorProduct.map (AlgHom.id ℚ ℝ) isoQ.toAlgHom) (r ⊗ₜ[ℚ] 1) = r ⊗ₜ[ℚ] 1
        simp }
  let φ_M' : TensorProduct ℚ ℝ M' ≃ₐ[ℝ] (Fin g → ℂ) := baseIsoR.symm.trans φ_R
  have htrans_eq : transportedRealInvolution dagM' hdagM'_inv φ_M' =
      transportedRealInvolution dag hdag_inv φ_R := by
    apply AlgEquiv.ext
    intro v
    have hconj : ∀ z : TensorProduct ℚ ℝ (fixedSubalgebra φ_mat),
        baseIsoR.symm (baseChangeInvolutionR dagM' hdagM'_inv (baseIsoR z)) =
          baseChangeInvolutionR dag hdag_inv z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul r x =>
        change (r : ℝ) ⊗ₜ[ℚ] isoQ.symm (dagM' (isoQ x)) = r ⊗ₜ[ℚ] dag x
        simp [dagM']
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    change φ_R (baseIsoR.symm (baseChangeInvolutionR dagM' hdagM'_inv (baseIsoR (φ_R.symm v)))) =
      φ_R (baseChangeInvolutionR dag hdag_inv (φ_R.symm v))
    rw [hconj]
  have hpos_M' : HasPositiveTraceInvolution (transportedRealInvolution dagM' hdagM'_inv φ_M') := by
    rwa [htrans_eq]
  have hcm := cm_step3_rosati_forces_cm_field dagM' hdagM'_inv φ_M' hpos_M'
  have hstep := cm_step3_double_centralizer_division φ_mat hdiv
  obtain ⟨_, T, _, hfix_iff, hfin_T⟩ := hstep
  have hfin_M' : Module.finrank M M' = e₀ := by
    have heq : fixedSubalgebra φ_mat =
        Algebra.adjoin M {(T : Matrix (Fin e₀) (Fin e₀) M)} := by
      ext X; exact hfix_iff X
    rw [(FixedDivAlg.linearEquivSubalgebra (φ_mat := φ_mat) (hdiv := hdiv)).finrank_eq, heq, hfin_T]
  refine ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, iso,
    hfin_M', ?_, hcm.2.1, hcm.2.2.1, hcm.2.2.2.1, hcm.2.2.2.2.1, hcm.2.2.2.2.2.1,
    hcm.2.2.2.2.2.2.1, hcm.2.2.2.2.2.2.2⟩
  intro x i
  have hx := hcm.1 (iso x) i
  have h1 : φ_M' (1 ⊗ₜ[ℚ] dagM' (iso x)) i = φ_R (1 ⊗ₜ[ℚ] dag x) i := by
    change φ_R (baseIsoR.symm (1 ⊗ₜ[ℚ] dagM' (iso x))) i = φ_R (1 ⊗ₜ[ℚ] dag x) i
    have harg : baseIsoR.symm ((1 : ℝ) ⊗ₜ[ℚ] dagM' (iso x)) = (1 : ℝ) ⊗ₜ[ℚ] dag x := by
      change (1 : ℝ) ⊗ₜ[ℚ] isoQ.symm (dagM' (isoQ x)) = (1 : ℝ) ⊗ₜ[ℚ] dag x
      simp [dagM']
    rw [harg]
  have h2 : φ_M' (1 ⊗ₜ[ℚ] iso x) i = φ_R (1 ⊗ₜ[ℚ] x) i := by
    change φ_R (baseIsoR.symm (1 ⊗ₜ[ℚ] iso x)) i = φ_R (1 ⊗ₜ[ℚ] x) i
    have harg : baseIsoR.symm ((1 : ℝ) ⊗ₜ[ℚ] iso x) = (1 : ℝ) ⊗ₜ[ℚ] x := by
      change (1 : ℝ) ⊗ₜ[ℚ] isoQ.symm (isoQ x) = (1 : ℝ) ⊗ₜ[ℚ] x
      simp
    rw [harg]
  rwa [h1, h2] at hx

end BSDArtinCMRM.Proofs
