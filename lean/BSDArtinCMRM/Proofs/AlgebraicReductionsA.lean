-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators

/-! ### Helper Lemmas -/

/-- The canonical right inclusion `c ↦ 1 ⊗ₜ c` from a `ℚ`-algebra `C` into `ℝ ⊗_ℚ C` is
injective. -/
private lemma includeRight_rat_real_injective {C : Type*} [Ring C] [Algebra ℚ C] :
    Function.Injective (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℝ) (B := C)) := by
  have hker : LinearMap.ker (Algebra.linearMap ℚ ℝ) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective
  obtain ⟨φ, hφ_comp⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective hker
  have hφ : φ 1 = 1 := by
    have := LinearMap.congr_fun hφ_comp (1 : ℚ)
    simpa using this
  let ψ : TensorProduct ℚ ℝ C →ₗ[ℚ] C :=
    (TensorProduct.lid ℚ C).toLinearMap.comp (LinearMap.rTensor C φ)
  intro c₁ c₂ h
  have hψ : ψ (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℝ) (B := C) c₁) =
      ψ (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℝ) (B := C) c₂) :=
    congrArg ψ h
  change (φ 1) • c₁ = (φ 1) • c₂ at hψ
  rwa [hφ, one_smul, one_smul] at hψ

/-- For a totally real number field `E`, the cardinality of real embeddings `E →+* ℝ` equals
`finrank ℚ E`. -/
private lemma card_realEmbeddings_eq_finrank
    {E : Type*} [Field E] [NumberField E] [NumberField.IsTotallyReal E] :
    Fintype.card (E →+* ℝ) = Module.finrank ℚ E := by
  let e : (E →+* ℝ) ≃ (E →+* ℂ) :=
    { toFun := fun σ => Complex.ofRealHom.comp σ
      invFun := fun φ =>
        NumberField.ComplexEmbedding.IsReal.embedding
          (NumberField.IsTotallyReal.complexEmbedding_isReal φ)
      left_inv := fun σ => by
        ext x
        apply Complex.ofReal_injective
        simp
      right_inv := fun φ => by
        ext x
        simp }
  rw [Fintype.card_congr e, NumberField.Embeddings.card E ℂ]


/-! ### Section 2 — Unconditional Pure-Mathlib Algebraic Reductions -/

/-- **Proposition 2.3** (`prop:rm-dichotomy`, Self-adjoint RM dichotomy over an arbitrary base
field). -/
theorem prop_rm_dichotomy
    {E C : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    [Ring C] [Algebra ℚ C] [Algebra E C] [IsScalarTower ℚ E C] [FiniteDimensional ℚ C]
    (ι : TensorProduct ℚ ℝ C →ₐ[ℝ] ((E →+* ℝ) → ℂ))
    (hι_inj : Function.Injective ι)
    (hι_E : ∀ (x : E) (σ : E →+* ℝ),
      ι (TensorProduct.tmul ℚ (1 : ℝ) (algebraMap E C x)) σ = (σ x : ℂ)) :
    (∀ a b : C, a * b = b * a) ∧
    (Module.finrank E C = 1 ∨ Module.finrank E C = 2) ∧
    ((Module.finrank E C = 1 ∧ Function.Bijective (algebraMap E C)) ∨
     (Module.finrank E C = 2 ∧ IsField C ∧
      Module.finrank ℚ C = 2 * Module.finrank ℚ E ∧
      IsEmpty (C →+* ℝ))) := by
  classical
  let f : C →+* ((E →+* ℝ) → ℂ) :=
    ι.toRingHom.comp (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℝ) (B := C)).toRingHom
  have hf_inj : Function.Injective f := hι_inj.comp includeRight_rat_real_injective
  have hf_E : ∀ (x : E) (σ : E →+* ℝ), f (algebraMap E C x) σ = (σ x : ℂ) := hι_E
  have hcomm : ∀ a b : C, a * b = b * a := fun a b =>
    hf_inj (by simp only [map_mul, mul_comm])
  have hcardE : Fintype.card (E →+* ℝ) = Module.finrank ℚ E := card_realEmbeddings_eq_finrank
  have hne_emb : Nonempty (E →+* ℝ) := by
    have hpos : 0 < Fintype.card (E →+* ℝ) := by
      rw [hcardE]
      exact Module.finrank_pos
    exact Fintype.card_pos_iff.mp hpos
  have : Nontrivial C := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    obtain ⟨σ₀⟩ := hne_emb
    have := congrFun (congrArg f h01) σ₀
    simp at this
  have hfin_tens : Module.finrank ℝ (TensorProduct ℚ ℝ C) = Module.finrank ℚ C := by
    let b := Module.finBasis ℚ C
    have hbc := b.baseChange ℝ
    rw [Module.finrank_eq_card_basis hbc, Fintype.card_fin]
  have hfin_cod : Module.finrank ℝ ((E →+* ℝ) → ℂ) = 2 * Module.finrank ℚ E := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Complex.finrank_real_complex, hcardE, mul_comm]
  have hle_tens : Module.finrank ℝ (TensorProduct ℚ ℝ C) ≤ Module.finrank ℝ ((E →+* ℝ) → ℂ) :=
    LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) hι_inj
  have hmul_rank : Module.finrank ℚ E * Module.finrank E C = Module.finrank ℚ C :=
    Module.finrank_mul_finrank ℚ E C
  have hposE : 0 < Module.finrank ℚ E := Module.finrank_pos
  have hEC_le : Module.finrank E C ≤ 2 := by
    have : Module.finrank ℚ E * Module.finrank E C ≤ Module.finrank ℚ E * 2 := by
      rw [hmul_rank, ← hfin_tens, mul_comm _ 2, ← hfin_cod]
      exact hle_tens
    exact Nat.le_of_mul_le_mul_left this hposE
  have : FiniteDimensional E C := FiniteDimensional.right ℚ E C
  have hEC_pos : 0 < Module.finrank E C := Module.finrank_pos
  have hEC_12 : Module.finrank E C = 1 ∨ Module.finrank E C = 2 := by omega
  refine ⟨hcomm, hEC_12, ?_⟩
  rcases hEC_12 with h1 | h2
  · left
    refine ⟨h1, ?_⟩
    have hinj_alg : Function.Injective (Algebra.linearMap E C) :=
      (algebraMap E C).injective
    have hfin_eq : Module.finrank E E = Module.finrank E C := by
      rw [Module.finrank_self, h1]
    exact ⟨hinj_alg, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj_alg⟩
  · right
    have hfinQC : Module.finrank ℚ C = 2 * Module.finrank ℚ E := by
      rw [← hmul_rank, h2, mul_comm]
    have hι_surj : Function.Surjective ι := by
      have hEq : Module.finrank ℝ (TensorProduct ℚ ℝ C) = Module.finrank ℝ ((E →+* ℝ) → ℂ) := by
        rw [hfin_tens, hfinQC, hfin_cod]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ι.toLinearMap) hEq).mp hι_inj
    have hnot_real_of_not_mem : ∀ (c : C), (∀ x : E, algebraMap E C x ≠ c) →
        ∀ σ : E →+* ℝ, (f c σ).im ≠ 0 := by
      intro c hc σ hreal
      have hspan : ∀ y : C, ∃ r s : E, y = r • (1 : C) + s • c := by
        have hli : LinearIndependent E (![(1 : C), c]) := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hg' : g 0 • (1 : C) + g 1 • c = 0 := by
            simpa [Fin.sum_univ_two] using hg
          have hg1 : g 1 = 0 := by
            by_contra h1ne
            have hceq : c = (-(g 1)⁻¹ * g 0) • (1 : C) := by
              have hmul : (g 1)⁻¹ • (g 0 • (1 : C) + g 1 • c) = 0 := by rw [hg', smul_zero]
              rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h1ne, one_smul] at hmul
              rw [neg_mul, neg_smul]
              exact eq_neg_of_add_eq_zero_right hmul
            exact hc (-(g 1)⁻¹ * g 0) (by rw [Algebra.algebraMap_eq_smul_one, ← hceq])
          have hg0 : g 0 = 0 := by
            rw [hg1, zero_smul, add_zero] at hg'
            by_contra h0ne
            have : (1 : C) = 0 := by
              have := congrArg ((g 0)⁻¹ • ·) hg'
              simp [smul_smul, inv_mul_cancel₀ h0ne] at this
            exact one_ne_zero this
          intro i
          fin_cases i <;> [exact hg0; exact hg1]
        have htop : Submodule.span E (Set.range ![(1 : C), c]) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_eq_card hli, Fintype.card_fin, h2]
        intro y
        have hy : y ∈ Submodule.span E (Set.range ![(1 : C), c]) := by rw [htop]; trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hy
        rcases hy with ⟨g, hg⟩
        exact ⟨g 0, g 1, by simpa [Fin.sum_univ_two] using hg.symm⟩
      have hall_real : ∀ t : TensorProduct ℚ ℝ C, (ι t σ).im = 0 := by
        intro t
        refine TensorProduct.inductionOn t (fun r y => ?_) (fun t₁ t₂ h₁ h₂ => ?_)
        · rcases hspan y with ⟨a, b, rfl⟩
          have htmul : TensorProduct.tmul ℚ r (a • (1 : C) + b • c) =
              r • TensorProduct.tmul ℚ (1 : ℝ) (a • (1 : C) + b • c) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [htmul, map_smul, Pi.smul_apply, Complex.real_smul]
          have hsub : a • (1 : C) + b • c = algebraMap E C a + algebraMap E C b * c := by
            simp only [Algebra.smul_def, mul_one]
          have hfy : ι (TensorProduct.tmul ℚ (1 : ℝ) (a • (1 : C) + b • c)) σ =
              (σ a : ℂ) + (σ b : ℂ) * f c σ := by
            rw [hsub]
            change f (algebraMap E C a + algebraMap E C b * c) σ = _
            rw [map_add, map_mul, Pi.add_apply, Pi.mul_apply, hf_E, hf_E]
          rw [hfy]
          simp [hreal]
        · rw [map_add, Pi.add_apply, Complex.add_im, h₁, h₂, add_zero]
      obtain ⟨t, ht⟩ := hι_surj (Pi.single σ Complex.I)
      have := hall_real t
      rw [ht, Pi.single_eq_same, Complex.I_im] at this
      exact one_ne_zero this
    have hfield : IsField C := by
      refine ⟨⟨0, 1, zero_ne_one⟩, hcomm, fun {c} hc0 => ?_⟩
      by_cases hmem : ∃ x : E, algebraMap E C x = c
      · rcases hmem with ⟨x, rfl⟩
        have hx0 : x ≠ 0 := fun h0 => hc0 (by rw [h0, map_zero])
        exact ⟨algebraMap E C x⁻¹, by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]⟩
      · push Not at hmem
        have hli : LinearIndependent E (![(1 : C), c]) := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hg' : g 0 • (1 : C) + g 1 • c = 0 := by simpa [Fin.sum_univ_two] using hg
          have hg1 : g 1 = 0 := by
            by_contra h1ne
            have hceq : c = (-(g 1)⁻¹ * g 0) • (1 : C) := by
              have hmul : (g 1)⁻¹ • (g 0 • (1 : C) + g 1 • c) = 0 := by rw [hg', smul_zero]
              rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h1ne, one_smul] at hmul
              rw [neg_mul, neg_smul]
              exact eq_neg_of_add_eq_zero_right hmul
            exact hmem (-(g 1)⁻¹ * g 0) (by rw [Algebra.algebraMap_eq_smul_one, ← hceq])
          have hg0 : g 0 = 0 := by
            rw [hg1, zero_smul, add_zero] at hg'
            by_contra h0ne
            have := congrArg ((g 0)⁻¹ • ·) hg'
            simp [smul_smul, inv_mul_cancel₀ h0ne] at this
          intro i; fin_cases i <;> [exact hg0; exact hg1]
        have htop : Submodule.span E (Set.range ![(1 : C), c]) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_eq_card hli, Fintype.card_fin, h2]
        have hsq : c * c ∈ Submodule.span E (Set.range ![(1 : C), c]) := by rw [htop]; trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hsq
        rcases hsq with ⟨g, hg⟩
        have hquad : c * c = g 0 • (1 : C) + g 1 • c := by simpa [Fin.sum_univ_two] using hg.symm
        have hg0_ne : g 0 ≠ 0 := by
          intro hg0
          rw [hg0, zero_smul, zero_add] at hquad
          obtain ⟨σ₀⟩ := hne_emb
          have hfc : f c σ₀ * f c σ₀ = (σ₀ (g 1) : ℂ) * f c σ₀ := by
            have := congrFun (congrArg f hquad) σ₀
            rw [Algebra.smul_def] at this
            simpa [map_mul, hf_E] using this
          have hfac : f c σ₀ * (f c σ₀ - (σ₀ (g 1) : ℂ)) = 0 := by linear_combination hfc
          rcases mul_eq_zero.mp hfac with h0 | h1
          · exact hnot_real_of_not_mem c hmem σ₀ (by simp [h0])
          · have hval : f c σ₀ = (σ₀ (g 1) : ℂ) := sub_eq_zero.mp h1
            exact hnot_real_of_not_mem c hmem σ₀ (by simp [hval])
        refine ⟨(g 0)⁻¹ • (c - g 1 • (1 : C)), ?_⟩
        rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_one, hquad]
        have : g 0 • (1 : C) + g 1 • c - g 1 • c = g 0 • (1 : C) := by abel
        rw [this, smul_smul, inv_mul_cancel₀ hg0_ne, one_smul]
    have hempty : IsEmpty (C →+* ℝ) := by
      refine ⟨fun φ => ?_⟩
      let σ : E →+* ℝ := φ.comp (algebraMap E C)
      have hex : ∃ c : C, ∀ x : E, algebraMap E C x ≠ c := by
        by_contra hall
        push Not at hall
        have hsurj : Function.Surjective (Algebra.linearMap E C) := hall
        have hle : Module.finrank E C ≤ Module.finrank E E :=
          LinearMap.finrank_le_finrank_of_surjective hsurj
        rw [Module.finrank_self, h2] at hle
        omega
      rcases hex with ⟨c, hmem⟩
      have hli : LinearIndependent E (![(1 : C), c]) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hg' : g 0 • (1 : C) + g 1 • c = 0 := by simpa [Fin.sum_univ_two] using hg
        have hg1 : g 1 = 0 := by
          by_contra h1ne
          have hceq : c = (-(g 1)⁻¹ * g 0) • (1 : C) := by
            have hmul : (g 1)⁻¹ • (g 0 • (1 : C) + g 1 • c) = 0 := by rw [hg', smul_zero]
            rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h1ne, one_smul] at hmul
            rw [neg_mul, neg_smul]
            exact eq_neg_of_add_eq_zero_right hmul
          exact hmem (-(g 1)⁻¹ * g 0) (by rw [Algebra.algebraMap_eq_smul_one, ← hceq])
        have hg0 : g 0 = 0 := by
          rw [hg1, zero_smul, add_zero] at hg'
          by_contra h0ne
          have := congrArg ((g 0)⁻¹ • ·) hg'
          simp [smul_smul, inv_mul_cancel₀ h0ne] at this
        intro i; fin_cases i <;> [exact hg0; exact hg1]
      have htop : Submodule.span E (Set.range ![(1 : C), c]) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli, Fintype.card_fin, h2]
      have hsq : c * c ∈ Submodule.span E (Set.range ![(1 : C), c]) := by rw [htop]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hsq
      rcases hsq with ⟨g, hg⟩
      have hquad : c * c = algebraMap E C (g 0) + algebraMap E C (g 1) * c := by
        have h1 : c * c = g 0 • (1 : C) + g 1 • c := by simpa [Fin.sum_univ_two] using hg.symm
        simpa only [Algebra.smul_def, mul_one] using h1
      have hφ_quad : φ c * φ c = σ (g 0) + σ (g 1) * φ c := by
        simpa [σ, map_add, map_mul] using congrArg φ hquad
      have hf_quad : f c σ * f c σ = (σ (g 0) : ℂ) + (σ (g 1) : ℂ) * f c σ := by
        simpa [map_add, map_mul, hf_E] using congrFun (congrArg f hquad) σ
      have hdiff_sq : (2 * f c σ - (σ (g 1) : ℂ)) ^ 2 = ((2 * φ c - σ (g 1) : ℝ) : ℂ) ^ 2 := by
        have hr : (2 * φ c - σ (g 1)) ^ 2 = (σ (g 1)) ^ 2 + 4 * σ (g 0) := by
          linear_combination 4 * hφ_quad
        rw [← Complex.ofReal_pow, hr]
        push_cast
        linear_combination 4 * hf_quad
      have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq
      rcases hpm with hp | hm
      · push_cast at hp
        have hval : f c σ = ((φ c : ℝ) : ℂ) := by linear_combination hp / 2
        exact hnot_real_of_not_mem c hmem σ (by simp [hval])
      · push_cast at hm
        have hval : f c σ = ((σ (g 1) - φ c : ℝ) : ℂ) := by
          push_cast; linear_combination hm / 2
        exact hnot_real_of_not_mem c hmem σ (by simp [hval])
    exact ⟨h2, hfield, hfinQC, hempty⟩

/-- **Theorem 2.4 (Step 2)** (`thm:cm-cyclic-red`, Character-shift units killing Galois action on
the center `M`). -/
theorem cm_step2_character_shift_unit
    {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] [IsGalois M₀ M]
    (m : ℕ) (hm : 0 < m) (α : M ≃ₐ[M₀] M)
    (hα_order : orderOf α = m) (hfin : Module.finrank M₀ M = m)
    (ζ : ℂˣ) (hζ : ζ ^ m = 1) :
    ∃ z : (TensorProduct ℚ ℂ M)ˣ,
      Algebra.TensorProduct.map (AlgHom.id ℚ ℂ) (α.toAlgHom.restrictScalars ℚ) (z : TensorProduct ℚ ℂ M) =
        (ζ : ℂ) • (z : TensorProduct ℚ ℂ M) := by
  classical
  have _ := hfin
  let evalAll : M →ₐ[ℚ] ((M →+* ℂ) → ℂ) :=
    { toFun := fun x τ => τ x
      map_one' := by ext τ; simp
      map_mul' := fun x y => by ext τ; simp
      map_zero' := by ext τ; simp
      map_add' := fun x y => by ext τ; simp
      commutes' := fun q => by ext τ; simp }
  let Φ_hom : TensorProduct ℚ ℂ M →ₐ[ℂ] ((M →+* ℂ) → ℂ) :=
    Algebra.TensorProduct.lift
      (Algebra.ofId ℂ ((M →+* ℂ) → ℂ))
      evalAll
      (fun _ _ => Commute.all _ _)
  have hΦ_tmul : ∀ (c : ℂ) (x : M) (τ : M →+* ℂ),
      Φ_hom (TensorProduct.tmul ℚ c x) τ = c * τ x := by
    intro c x τ
    simp [Φ_hom, evalAll]
  -- Prove Φ_hom is bijective by Dedekind linear independence of embeddings M →ₐ[ℚ] ℂ
  have hΦ_bij : Function.Bijective Φ_hom := by
    let b := Module.finBasis ℚ M
    let d := Module.finrank ℚ M
    have hcard : Fintype.card (M →+* ℂ) = d := NumberField.Embeddings.card M ℂ
    let eEmb : (M →+* ℂ) ≃ Fin d := Fintype.equivFinOfCardEq hcard
    let A : Matrix (Fin d) (Fin d) ℂ := fun i j => (eEmb.symm i) (b j)
    -- Show Aᵀ.mulVec is injective by Dedekind's linear independence of algebra homs
    have hAt_inj : Function.Injective A.transpose.mulVec := by
      have hlin_vec : ∀ w : Fin d → ℂ, A.transpose.mulVec w = 0 → w = 0 := by
        intro w hw
        have hli := linearIndependent_algHom_toLinearMap ℚ M ℂ
        let g : (M →ₐ[ℚ] ℂ) → ℂ := fun φ => w (eEmb φ.toRingHom)
        have hg_sum : ∑ φ : M →ₐ[ℚ] ℂ, g φ • φ.toLinearMap = 0 := by
          apply b.ext
          intro j
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
          have hrow := congrFun hw j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hrow
          rw [← hrow]
          refine Fintype.sum_equiv ((RingHom.equivRatAlgHom M ℂ).symm.trans eEmb) _ _ (fun φ => ?_)
          have hsymm : eEmb.symm (eEmb φ.toRingHom) = φ.toRingHom := eEmb.symm_apply_apply _
          simp [g, A, mul_comm, RingHom.equivRatAlgHom]
        have hg0 : ∀ φ : M →ₐ[ℚ] ℂ, g φ = 0 :=
          (Fintype.linearIndependent_iff.mp hli) g hg_sum
        ext i
        have := hg0 (eEmb.symm i).toRatAlgHom
        simpa [g, eEmb.apply_symm_apply] using this
      intro w₁ w₂ h
      have hsub : A.transpose.mulVec (w₁ - w₂) = 0 := by
        rw [Matrix.mulVec_sub, h, sub_self]
      exact sub_eq_zero.mp (hlin_vec _ hsub)
    have hAt_unit : IsUnit A.transpose :=
      (Matrix.mulVec_injective_iff_isUnit (A := A.transpose)).mp hAt_inj
    have hdet_A : IsUnit A.det := by
      rw [← Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det A.transpose).mp hAt_unit
    have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet_A
    have hA_inj : Function.Injective A.mulVec :=
      (Matrix.mulVec_injective_iff_isUnit (A := A)).mpr hA_unit
    have hΦ_inj : Function.Injective Φ_hom := by
      have hker : ∀ t : TensorProduct ℚ ℂ M, Φ_hom t = 0 → t = 0 := by
        intro t ht
        let bc := b.baseChange ℂ
        have ht_eq : t = ∑ j : Fin d, (bc.repr t j) • bc j := (bc.sum_repr t).symm
        have hvec0 : A.mulVec (fun j => bc.repr t j) = 0 := by
          ext i
          have hi := congrFun ht (eEmb.symm i)
          rw [ht_eq, map_sum] at hi
          simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A]
          rw [← hi]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hbcj : bc j = TensorProduct.tmul ℚ (1 : ℂ) (b j) := by
            simp [bc, Module.Basis.baseChange_apply]
          rw [hbcj, hΦ_tmul, one_mul, mul_comm]
        have hrepr0 : (fun j => bc.repr t j) = 0 := hA_inj (by simpa using hvec0)
        rw [ht_eq]
        simp [congrFun hrepr0]
      intro t₁ t₂ h
      exact sub_eq_zero.mp (hker (t₁ - t₂) (by rw [map_sub, h, sub_self]))
    have hfin_tens : Module.finrank ℂ (TensorProduct ℚ ℂ M) = d := by
      rw [Module.finrank_eq_card_basis (b.baseChange ℂ), Fintype.card_fin]
    have hfin_cod : Module.finrank ℂ ((M →+* ℂ) → ℂ) = d := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Module.finrank_self, mul_one, hcard]
    exact ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin_tens.trans hfin_cod.symm)).mp hΦ_inj⟩
  let Φ : TensorProduct ℚ ℂ M ≃ₐ[ℂ] ((M →+* ℂ) → ℂ) := AlgEquiv.ofBijective Φ_hom hΦ_bij
  -- Step B: Action of α ⊗ id_ℂ under Φ is τ ↦ τ.comp α
  let Tmap := Algebra.TensorProduct.map (AlgHom.id ℚ ℂ) (α.toAlgHom.restrictScalars ℚ)
  have hΦ_T : ∀ (w : TensorProduct ℚ ℂ M) (τ : M →+* ℂ),
      Φ (Tmap w) τ = Φ w (τ.comp α.toRingHom) := by
    intro w
    refine TensorProduct.inductionOn w (fun c x τ => ?_) (fun w₁ w₂ h₁ h₂ τ => ?_)
    · change Φ_hom (TensorProduct.tmul ℚ c (α x)) τ = Φ_hom (TensorProduct.tmul ℚ c x) (τ.comp α.toRingHom)
      simp [hΦ_tmul]
    · simp only [map_add, Pi.add_apply, h₁, h₂]
  have hα_pow_m : α ^ m = 1 := hα_order ▸ pow_orderOf_eq_one α
  let R : (M →+* ℂ) → (M →+* ℂ) → Prop :=
    fun τ₁ τ₂ => ∃ k : ℕ, τ₂ = τ₁.comp ((α ^ k).toRingHom)
  have hR_equiv : Equivalence R := by
    refine ⟨fun τ => ⟨0, by ext x; simp⟩, fun {τ₁ τ₂} ⟨k, hk⟩ => ?_,
      fun {τ₁ τ₂ τ₃} ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ => ⟨k₁ + k₂, ?_⟩⟩
    · refine ⟨m - k % m, ?_⟩
      ext x
      have hmod : α ^ k = α ^ (k % m) := by
        conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hα_pow_m, one_pow, one_mul]
      have hkm : k % m + (m - k % m) = m := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt k hm))
      have hmul : α ^ (k + (m - k % m)) = 1 := by
        rw [pow_add, hmod, ← pow_add, hkm, hα_pow_m]
      have hstep : (α ^ k) ((α ^ (m - k % m)) x) = x := by
        change ((α ^ k) * (α ^ (m - k % m))) x = x
        rw [← pow_add, hmul]
        rfl
      rw [hk]
      change τ₁ x = τ₁ ((α ^ k) ((α ^ (m - k % m)) x))
      rw [hstep]
    · ext x
      rw [hk₂, hk₁]
      simp [pow_add]
  let S : Setoid (M →+* ℂ) := ⟨R, hR_equiv⟩
  let rep : (M →+* ℂ) → (M →+* ℂ) := fun τ => @Quotient.out _ S (@Quotient.mk _ S τ)
  have hrep_rel : ∀ τ : M →+* ℂ, R (rep τ) τ := fun τ =>
    Quotient.exact (@Quotient.out_eq _ S (@Quotient.mk _ S τ))
  have hrep_step : ∀ τ : M →+* ℂ, rep (τ.comp α.toRingHom) = rep τ := by
    intro τ
    dsimp only [rep]
    congr 1
    apply Quotient.sound
    exact hR_equiv.symm ⟨1, by ext x; simp⟩
  let idx : (M →+* ℂ) → ℕ := fun τ => (Classical.choose (hrep_rel τ)) % m
  have hidx_eq : ∀ τ : M →+* ℂ, τ = (rep τ).comp ((α ^ idx τ).toRingHom) := by
    intro τ
    let k := Classical.choose (hrep_rel τ)
    have h : τ = (rep τ).comp ((α ^ k).toRingHom) := Classical.choose_spec (hrep_rel τ)
    have hmod : α ^ k = α ^ idx τ := by
      change α ^ k = α ^ (k % m)
      conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hα_pow_m, one_pow, one_mul]
    rw [hmod] at h
    exact h
  have hidx_step : ∀ τ : M →+* ℂ, idx (τ.comp α.toRingHom) = (idx τ + 1) % m := by
    intro τ
    have h1 : τ.comp α.toRingHom = (rep τ).comp ((α ^ (idx τ + 1)).toRingHom) := by
      ext x
      conv_lhs => rw [hidx_eq τ]
      simp [pow_succ]
    have h2 : τ.comp α.toRingHom = (rep τ).comp ((α ^ idx (τ.comp α.toRingHom)).toRingHom) := by
      have h := hidx_eq (τ.comp α.toRingHom)
      rw [hrep_step τ] at h
      exact h
    have hpow_eq : α ^ idx (τ.comp α.toRingHom) = α ^ (idx τ + 1) := by
      ext x
      have hx := congrFun (congrArg DFunLike.coe (h2.symm.trans h1)) x
      exact (rep τ).injective hx
    have hpow_mod : α ^ ((idx τ + 1) % m) = α ^ (idx τ + 1) := by
      conv_rhs => rw [← Nat.div_add_mod (idx τ + 1) m, pow_add, pow_mul, hα_pow_m, one_pow, one_mul]
    have hsame : α ^ idx (τ.comp α.toRingHom) = α ^ ((idx τ + 1) % m) := hpow_eq.trans hpow_mod.symm
    have hlt1 : idx (τ.comp α.toRingHom) < m := Nat.mod_lt _ hm
    have hlt2 : (idx τ + 1) % m < m := Nat.mod_lt _ hm
    have hmodEq := (pow_eq_pow_iff_modEq (x := α)).mp hsame
    rw [hα_order] at hmodEq
    exact (Nat.mod_eq_of_lt hlt1).symm.trans (hmodEq.trans (Nat.mod_eq_of_lt hlt2))
  let v : ((M →+* ℂ) → ℂ)ˣ :=
    { val := fun τ => ((ζ ^ idx τ : ℂˣ) : ℂ)
      inv := fun τ => (((ζ⁻¹) ^ idx τ : ℂˣ) : ℂ)
      val_inv := by ext τ; simp
      inv_val := by ext τ; simp }
  let z : (TensorProduct ℚ ℂ M)ˣ := Units.map Φ.symm.toMonoidHom v
  refine ⟨z, ?_⟩
  apply Φ.injective
  ext τ
  rw [hΦ_T]
  have hΦz : ∀ σ : M →+* ℂ, Φ (z : TensorProduct ℚ ℂ M) σ = ((ζ ^ idx σ : ℂˣ) : ℂ) := by
    intro σ
    change Φ (Φ.symm (v : (M →+* ℂ) → ℂ)) σ = _
    rw [Φ.apply_symm_apply]
  rw [hΦz (τ.comp α.toRingHom), map_smul, Pi.smul_apply, smul_eq_mul, hΦz τ, hidx_step τ]
  have hζ_mod : ζ ^ ((idx τ + 1) % m) = ζ ^ (idx τ + 1) := by
    conv_rhs => rw [← Nat.div_add_mod (idx τ + 1) m, pow_add, pow_mul, hζ, one_pow, one_mul]
  rw [hζ_mod, pow_succ', Units.val_mul]


end BSDArtinCMRM.Proofs
