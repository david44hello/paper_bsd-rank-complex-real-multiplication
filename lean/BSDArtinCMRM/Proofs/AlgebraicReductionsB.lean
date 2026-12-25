-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.PaperInterfaces
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators

/-- For a totally real number field `E`, `Algebra.trace ℚ E (x * x) > 0` for every nonzero `x : E`. -/
private lemma trace_sq_pos_of_totallyReal
    {E : Type*} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    {x : E} (hx : x ≠ 0) :
    0 < Algebra.trace ℚ E (x * x) := by
  have hreal : (0 : ℝ) < ((Algebra.trace ℚ E (x * x) : ℚ) : ℝ) := by
    have htrC : ((Algebra.trace ℚ E (x * x) : ℚ) : ℂ) =
        ∑ φ : E →+* ℂ, φ (x * x) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings (K := ℚ) (E := ℂ) (x := x * x)]
      refine Fintype.sum_equiv (RingHom.equivRatAlgHom E ℂ).symm _ _ (fun φ => ?_)
      simp [RingHom.equivRatAlgHom]
    have hre : ((Algebra.trace ℚ E (x * x) : ℚ) : ℝ) =
        ∑ φ : E →+* ℂ, (φ (x * x)).re := by
      have := congrArg Complex.re htrC
      simpa using this
    rw [hre]
    have hterm_pos : ∀ φ : E →+* ℂ, 0 < (φ (x * x)).re := by
      intro φ
      have hrealφ := NumberField.IsTotallyReal.complexEmbedding_isReal φ
      let σ : E →+* ℝ := NumberField.ComplexEmbedding.IsReal.embedding hrealφ
      have hφx : φ x = (σ x : ℂ) :=
        (NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hrealφ x).symm
      rw [map_mul, hφx]
      have hσx : σ x ≠ 0 := map_ne_zero_iff σ σ.injective |>.mpr hx
      simpa [← Complex.ofReal_mul] using mul_self_pos.mpr hσx
    have hne : (Finset.univ : Finset (E →+* ℂ)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      have hcard : 0 < Fintype.card (E →+* ℂ) := by
        rw [NumberField.Embeddings.card E ℂ]
        exact Module.finrank_pos
      exact Fintype.card_pos_iff.mp hcard
    exact Finset.sum_pos (fun φ _ => hterm_pos φ) hne
  exact_mod_cast hreal

/-- **Theorem 2.4 (Step 3a)** (`thm:cm-cyclic-red`, Skolem–Noether for `M_n(M)`). -/
theorem cm_step3_skolem_noether_matrix
    {M : Type} [Field M] {n : ℕ} [NeZero n]
    (φ : Matrix (Fin n) (Fin n) M ≃ₐ[M] Matrix (Fin n) (Fin n) M) :
    ∃ T : (Matrix (Fin n) (Fin n) M)ˣ,
      ∀ X : Matrix (Fin n) (Fin n) M,
        φ X = (T : Matrix (Fin n) (Fin n) M) * X *
          ((T⁻¹ : (Matrix (Fin n) (Fin n) M)ˣ) : Matrix (Fin n) (Fin n) M) := by
  classical
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let E : Fin n → Fin n → Matrix (Fin n) (Fin n) M := fun a b => Matrix.single a b 1
  have hE_mul : ∀ a b c d : Fin n, E a b * E c d = if b = c then E a d else 0 := by
    intro a b c d
    ext r s
    simp only [E, Matrix.mul_apply, Matrix.single]
    by_cases hbc : b = c
    · subst hbc
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp only [Matrix.of_apply]; split_ifs <;> simp_all
      · intro k _ hk; simp only [Matrix.of_apply]; split_ifs <;> simp_all [Ne.symm hk]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · simp only [hbc, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k _
      simp only [Matrix.of_apply]
      split_ifs <;> simp_all
  have hE_mulVec : ∀ (a b : Fin n) (u : Fin n → M),
      (E a b).mulVec u = u b • Pi.single a (1 : M) := by
    intro a b u
    ext r
    simp only [E, Matrix.mulVec, dotProduct, Matrix.single, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single b]
    · by_cases hra : r = a
      · subst hra; simp
      · simp [hra, Ne.symm hra]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hP_ne : φ (E i₀ i₀) ≠ 0 := by
    intro h0
    have hE0 : E i₀ i₀ = 0 := φ.injective (by rw [h0, map_zero])
    have := congrFun (congrFun hE0 i₀) i₀
    simp [E] at this
  obtain ⟨v, hw_ne⟩ : ∃ v : Fin n → M, (φ (E i₀ i₀)).mulVec v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP_ne
    ext r s
    have := congrFun (hall (Pi.single s 1)) r
    simpa [Matrix.mulVec_single] using this
  let w : Fin n → M := (φ (E i₀ i₀)).mulVec v
  have hw_fixed : (φ (E i₀ i₀)).mulVec w = w := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ← map_mul, hE_mul]
    simp
  let Tmat : Matrix (Fin n) (Fin n) M := fun r j => (φ (E j i₀)).mulVec w r
  have hT_col : ∀ j : Fin n, Tmat.mulVec (Pi.single j 1) = (φ (E j i₀)).mulVec w := by
    intro j
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Tmat]
  have hintertwine : ∀ X : Matrix (Fin n) (Fin n) M, φ X * Tmat = Tmat * X := by
    have hunit : ∀ a b : Fin n, φ (E a b) * Tmat = Tmat * E a b := by
      intro a b
      apply Matrix.ext_of_mulVec_single
      intro k
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hT_col k, hE_mulVec,
        Matrix.mulVec_mulVec, ← map_mul, hE_mul]
      by_cases hbk : b = k
      · subst hbk
        simp [hT_col a]
      · simp [hbk]
    intro X
    have hX : X = ∑ a : Fin n, ∑ b : Fin n, X a b • E a b := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.single]
      rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
      · simp
      · intro k _ hk; simp [hk]
      · intro hs; exact absurd (Finset.mem_univ s) hs
      · intro k _ hk
        apply Finset.sum_eq_zero
        intro l _; simp [hk]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    conv_lhs => rw [hX]
    conv_rhs => rw [hX]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      hunit]
  have hT_inj : Function.Injective Tmat.mulVec := by
    have hker : ∀ u : Fin n → M, Tmat.mulVec u = 0 → u = 0 := by
      intro u hu
      ext k
      have h0 : (φ (E i₀ k)).mulVec (Tmat.mulVec u) = 0 := by rw [hu, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, hintertwine (E i₀ k), ← Matrix.mulVec_mulVec, hE_mulVec,
        Matrix.mulVec_smul, hT_col i₀, hw_fixed] at h0
      exact (smul_eq_zero.mp h0).resolve_right hw_ne
    intro u₁ u₂ h
    exact sub_eq_zero.mp (hker (u₁ - u₂) (by rw [Matrix.mulVec_sub, h, sub_self]))
  have hT_unit : IsUnit Tmat :=
    (Matrix.mulVec_injective_iff_isUnit (A := Tmat)).mp hT_inj
  rcases hT_unit with ⟨T, hT_eq⟩
  refine ⟨T, fun X => ?_⟩
  have h1 : φ X * (T : Matrix (Fin n) (Fin n) M) = (T : Matrix (Fin n) (Fin n) M) * X := by
    simpa [hT_eq] using hintertwine X
  calc φ X = φ X * ((T : Matrix (Fin n) (Fin n) M) *
          ((T⁻¹ : (Matrix (Fin n) (Fin n) M)ˣ) : Matrix (Fin n) (Fin n) M)) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = (φ X * (T : Matrix (Fin n) (Fin n) M)) *
          ((T⁻¹ : (Matrix (Fin n) (Fin n) M)ˣ) : Matrix (Fin n) (Fin n) M) := by
            rw [Matrix.mul_assoc]
    _ = (T : Matrix (Fin n) (Fin n) M) * X *
          ((T⁻¹ : (Matrix (Fin n) (Fin n) M)ˣ) : Matrix (Fin n) (Fin n) M) := by rw [h1]

/-- **Theorem 2.4 (Step 3b)** (`thm:cm-cyclic-red`, Double Centralizer deduction for division fixed
subalgebra). -/
theorem cm_step3_double_centralizer_division
    {M : Type} [Field M] {e₀ : ℕ} [NeZero e₀]
    (φ : Matrix (Fin e₀) (Fin e₀) M ≃ₐ[M] Matrix (Fin e₀) (Fin e₀) M)
    (hdiv : ∀ X : Matrix (Fin e₀) (Fin e₀) M, φ X = X → X ≠ 0 →
      ∃ Y : Matrix (Fin e₀) (Fin e₀) M, φ Y = Y ∧ X * Y = 1 ∧ Y * X = 1) :
    (∀ X Y : Matrix (Fin e₀) (Fin e₀) M, φ X = X → φ Y = Y → X * Y = Y * X) ∧
    (∃ T : (Matrix (Fin e₀) (Fin e₀) M)ˣ,
      (∀ X, φ X = (T : Matrix (Fin e₀) (Fin e₀) M) * X *
        ((T⁻¹ : (Matrix (Fin e₀) (Fin e₀) M)ˣ) : Matrix (Fin e₀) (Fin e₀) M)) ∧
      (∀ X, φ X = X ↔ X ∈ Algebra.adjoin M {(T : Matrix (Fin e₀) (Fin e₀) M)}) ∧
      Module.finrank M (Algebra.adjoin M {(T : Matrix (Fin e₀) (Fin e₀) M)}) = e₀) := by
  classical
  obtain ⟨T, hT⟩ := cm_step3_skolem_noether_matrix φ
  let Tmat : Matrix (Fin e₀) (Fin e₀) M := T
  have hfix_iff_comm : ∀ X : Matrix (Fin e₀) (Fin e₀) M, φ X = X ↔ Tmat * X = X * Tmat := by
    intro X
    constructor
    · intro h
      have h1 := congrArg (· * Tmat) (h.symm.trans (hT X))
      have hTT : ((T⁻¹ : (Matrix (Fin e₀) (Fin e₀) M)ˣ) : Matrix (Fin e₀) (Fin e₀) M) * Tmat = 1 := by
        simp [Tmat]
      simpa [Tmat, Matrix.mul_assoc, hTT] using h1.symm
    · intro h
      rw [hT X, h, Matrix.mul_assoc]
      simp [Tmat]
  let M' : Subalgebra M (Matrix (Fin e₀) (Fin e₀) M) := Algebra.adjoin M {Tmat}
  have hM'_comm : ∀ A B : M', A * B = B * A := by
    have hle : M' ≤ Subalgebra.centralizer M (M' : Set (Matrix (Fin e₀) (Fin e₀) M)) := by
      have hT_comm : ∀ X ∈ M', Tmat * X = X * Tmat := by
        intro X hX
        have hsub : M' ≤ Subalgebra.centralizer M {Tmat} :=
          Algebra.adjoin_le (fun x hx => by
            rw [Set.mem_singleton_iff.mp hx]
            intro y hy; rw [Set.mem_singleton_iff.mp hy])
        exact hsub hX Tmat (Set.mem_singleton Tmat)
      exact Algebra.adjoin_le (fun x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        intro y hy
        exact (hT_comm y hy).symm)
    intro A B
    ext1
    exact (hle A.2 B.1 B.2).symm
  have hM'_fix : ∀ X ∈ M', φ X = X := by
    intro X hX
    rw [hfix_iff_comm]
    have hsub : M' ≤ Subalgebra.centralizer M {Tmat} :=
      Algebra.adjoin_le (fun x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        intro y hy; rw [Set.mem_singleton_iff.mp hy])
    exact hsub hX Tmat (Set.mem_singleton Tmat)
  let : CommRing M' :=
    { (inferInstance : Ring M') with mul_comm := hM'_comm }
  have : FiniteDimensional M M' := inferInstance
  have : Nontrivial M' := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have := congrArg Subtype.val h01
    exact zero_ne_one this
  have hM'_inv : ∀ a : M', a ≠ 0 → ∃ b : M', a * b = 1 := by
    intro a ha
    have ha1 : a.1 ≠ 0 := fun h => ha (Subtype.ext h)
    obtain ⟨Y, _, _, hYA⟩ := hdiv a.1 (hM'_fix a.1 a.2) ha1
    let lm : M' →ₗ[M] M' := LinearMap.mulLeft M a
    have hlm_inj : Function.Injective lm := by
      intro x y hxy
      have hval : a.1 * x.1 = a.1 * y.1 := congrArg Subtype.val hxy
      have := congrArg (Y * ·) hval
      simp only [← Matrix.mul_assoc, hYA, Matrix.one_mul] at this
      exact Subtype.ext this
    have hlm_surj : Function.Surjective lm :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hlm_inj
    obtain ⟨b, hb⟩ := hlm_surj 1
    exact ⟨b, hb⟩
  let : Field M' :=
    { (inferInstance : CommRing M') with
      inv := fun a => if h : a = 0 then 0 else Classical.choose (hM'_inv a h)
      mul_inv_cancel := fun a ha => by
        simp only [ha, ↓reduceDIte]
        exact Classical.choose_spec (hM'_inv a ha)
      inv_zero := by simp
      nnqsmul := _
      qsmul := _ }
  let : Module M' (Fin e₀ → M) :=
    { smul := fun A v => A.1.mulVec v
      one_smul := fun v => by simp
      mul_smul := fun A B v => by
        change (A.1 * B.1).mulVec v = A.1.mulVec (B.1.mulVec v)
        rw [Matrix.mulVec_mulVec]
      smul_zero := fun A => Matrix.mulVec_zero A.1
      smul_add := fun A u v => Matrix.mulVec_add A.1 u v
      add_smul := fun A B v => Matrix.add_mulVec A.1 B.1 v
      zero_smul := fun v => Matrix.zero_mulVec v }
  have : IsScalarTower M M' (Fin e₀ → M) :=
    ⟨fun c A v => by
      change (c • A.1).mulVec v = c • (A.1.mulVec v)
      rw [Matrix.smul_mulVec]⟩
  have : FiniteDimensional M' (Fin e₀ → M) := FiniteDimensional.right M M' (Fin e₀ → M)
  have hrank_V : Module.finrank M' (Fin e₀ → M) = 1 := by
    have hpos : 0 < Module.finrank M' (Fin e₀ → M) := by
      have : Nontrivial (Fin e₀ → M) := by
        refine ⟨⟨0, Pi.single ⟨0, NeZero.pos e₀⟩ 1, fun h => ?_⟩⟩
        have := congrFun h ⟨0, NeZero.pos e₀⟩
        simp at this
      exact Module.finrank_pos
    by_contra hne1
    have hge2 : 2 ≤ Module.finrank M' (Fin e₀ → M) := by omega
    let bV := Module.finBasis M' (Fin e₀ → M)
    let i0 : Fin (Module.finrank M' (Fin e₀ → M)) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank M' (Fin e₀ → M)) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1]
    let proj : (Fin e₀ → M) →ₗ[M'] (Fin e₀ → M) :=
      bV.constr M' (fun i => if i = i0 then bV i0 else 0)
    let projM : (Fin e₀ → M) →ₗ[M] (Fin e₀ → M) := proj.restrictScalars M
    let P : Matrix (Fin e₀) (Fin e₀) M := LinearMap.toMatrix' projM
    have hP_mulVec : ∀ v, P.mulVec v = proj v := fun v => by
      simp [P, projM]
    have hP_fix : φ P = P := by
      rw [hfix_iff_comm]
      apply Matrix.ext_of_mulVec_single
      intro k
      have hcommT : ∀ v, (Tmat * P).mulVec v = (P * Tmat).mulVec v := fun v => by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_mulVec, hP_mulVec]
        let Tsub : M' := ⟨Tmat, Algebra.subset_adjoin (Set.mem_singleton Tmat)⟩
        change Tsub • proj v = proj (Tsub • v)
        rw [map_smul]
      exact hcommT (Pi.single k 1)
    have hP_ne0 : P ≠ 0 := by
      intro h0
      have := hP_mulVec (bV i0)
      rw [h0, Matrix.zero_mulVec] at this
      have hpi0 : proj (bV i0) = bV i0 := by simp [proj]
      rw [hpi0] at this
      exact bV.ne_zero i0 this.symm
    obtain ⟨Y, _, _, hYP⟩ := hdiv P hP_fix hP_ne0
    have hpi1 : proj (bV i1) = 0 := by simp [proj, hi01.symm]
    have h0 : P.mulVec (bV i1) = 0 := by rw [hP_mulVec, hpi1]
    have h1 : (Y * P).mulVec (bV i1) = bV i1 := by rw [hYP, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero] at h1
    exact bV.ne_zero i1 h1.symm
  have hfin_M' : Module.finrank M M' = e₀ := by
    have hmul := Module.finrank_mul_finrank M M' (Fin e₀ → M)
    rw [hrank_V, mul_one, Module.finrank_fin_fun] at hmul
    exact hmul
  have hfix_iff_mem : ∀ X : Matrix (Fin e₀) (Fin e₀) M, φ X = X ↔ X ∈ M' := by
    intro X
    refine ⟨fun hX => ?_, hM'_fix X⟩
    have hX_comm_T : Tmat * X = X * Tmat := (hfix_iff_comm X).mp hX
    have hX_comm_M' : ∀ A : M', A.1 * X = X * A.1 := by
      have hsub : M' ≤ Subalgebra.centralizer M {X} :=
        Algebra.adjoin_le (fun x hx => by
          rw [Set.mem_singleton_iff.mp hx]
          intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hX_comm_T.symm)
      intro A
      exact (hsub A.2 X (Set.mem_singleton X)).symm
    let bV := Module.finBasis M' (Fin e₀ → M)
    let i0 : Fin (Module.finrank M' (Fin e₀ → M)) := ⟨0, by omega⟩
    let v0 : Fin e₀ → M := bV i0
    let A : M' := bV.repr (X.mulVec v0) i0
    have hXv0 : X.mulVec v0 = A.1.mulVec v0 := by
      have hsum := (bV.sum_repr (X.mulVec v0)).symm
      have huniv : (Finset.univ : Finset (Fin (Module.finrank M' (Fin e₀ → M)))) = {i0} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by omega)
      rw [huniv, Finset.sum_singleton] at hsum
      exact hsum
    have hXeq : X = A.1 := by
      apply Matrix.ext_of_mulVec_single
      intro k
      have hvk : ∃ c : M', Pi.single k (1 : M) = c.1.mulVec v0 := by
        refine ⟨bV.repr (Pi.single k 1) i0, ?_⟩
        have hsum := (bV.sum_repr (Pi.single k (1 : M))).symm
        have huniv : (Finset.univ : Finset (Fin (Module.finrank M' (Fin e₀ → M)))) = {i0} := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by omega)
        rw [huniv, Finset.sum_singleton] at hsum
        exact hsum
      rcases hvk with ⟨c, hc⟩
      rw [hc, Matrix.mulVec_mulVec, ← hX_comm_M' c, ← Matrix.mulVec_mulVec, hXv0,
        Matrix.mulVec_mulVec, show c.1 * A.1 = A.1 * c.1 from congrArg Subtype.val (hM'_comm c A),
        ← Matrix.mulVec_mulVec]
    rw [hXeq]
    exact A.2
  refine ⟨fun X Y hX hY => ?_, T, hT, hfix_iff_mem, hfin_M'⟩
  exact congrArg Subtype.val (hM'_comm ⟨X, (hfix_iff_mem X).mp hX⟩ ⟨Y, (hfix_iff_mem Y).mp hY⟩)

/-- **Theorem 2.4 (Step 3c)** (`thm:cm-cyclic-red`, Rosati trace-form positivity forces complex
conjugation). -/
theorem cm_step3_rosati_positivity_cm
    {g : ℕ} (dag : (Fin g → ℂ) ≃ₐ[ℝ] (Fin g → ℂ))
    (hpos : HasPositiveTraceInvolution dag) :
    ∀ (x : Fin g → ℂ) (i : Fin g), dag x i = star (x i) := by
  let e : Fin g → (Fin g → ℂ) := fun i => Pi.single i 1
  -- Step 1: dag (e i) takes values in {0, 1}
  have hidem : ∀ i j : Fin g, dag (e i) j = 0 ∨ dag (e i) j = 1 := by
    intro i j
    have hsq : e i * e i = e i := by
      ext k
      by_cases hki : k = i <;> simp [e, hki]
    have hdsq : dag (e i) j * dag (e i) j = dag (e i) j := by
      simpa [map_mul] using congrFun (congrArg dag hsq) j
    have hfac : dag (e i) j * (dag (e i) j - 1) = 0 := by linear_combination hdsq
    rcases mul_eq_zero.mp hfac with h0 | h1
    · left; exact h0
    · right; exact sub_eq_zero.mp h1
  -- Step 2: By positivity on e i, dag (e i) i = 1
  have hdiag1 : ∀ i : Fin g, dag (e i) i = 1 := by
    intro i
    have hei_ne : e i ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [e] at this
    have hgt := hpos.2 (e i) hei_ne
    have hsum : ∑ k : Fin g, (e i k * dag (e i) k).re = (dag (e i) i).re := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro k _ hki; simp [e, hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hgt
    rcases hidem i i with h0 | h1
    · rw [h0, Complex.zero_re] at hgt; linarith
    · exact h1
  -- Step 3: Since ∑ i, dag (e i) = 1, dag (e i) = e i for every i
  have hdag_e : ∀ i : Fin g, dag (e i) = e i := by
    intro i
    have hsum1 : ∑ k : Fin g, dag (e k) = 1 := by
      have he1 : ∑ k : Fin g, e k = (1 : Fin g → ℂ) := by
        ext j
        simp only [Finset.sum_apply, Pi.one_apply]
        rw [Finset.sum_eq_single j]
        · simp [e]
        · intro k _ hkj; simp [e, hkj.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [← map_sum, he1, map_one]
    ext j
    by_cases hji : j = i
    · subst hji; simp [e, hdiag1]
    · simp only [e, Pi.single_eq_of_ne hji]
      have hre_sum : ∑ k : Fin g, (dag (e k) j).re = 1 := by
        have := congrArg Complex.re (congrFun hsum1 j)
        simpa using this
      have hnn : ∀ k : Fin g, 0 ≤ (dag (e k) j).re := fun k => by
        rcases hidem k j with h0 | h1
        · simp [h0]
        · simp [h1]
      have hle : (dag (e i) j).re + (dag (e j) j).re ≤ ∑ k : Fin g, (dag (e k) j).re := by
        have hpair : ({i, j} : Finset (Fin g)) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ => hnn k)
        rwa [Finset.sum_pair (Ne.symm hji)] at this
      rw [hre_sum, hdiag1 j, Complex.one_re] at hle
      rcases hidem i j with h0 | h1
      · exact h0
      · rw [h1, Complex.one_re] at hle; linarith
  -- Step 4: dag (Pi.single i I) = - Pi.single i I by positivity
  have hdag_I : ∀ i : Fin g, dag (Pi.single i Complex.I) = -(Pi.single i Complex.I) := by
    intro i
    let u : Fin g → ℂ := Pi.single i Complex.I
    have hu_sq : u * u = -(e i) := by
      ext k
      by_cases hki : k = i <;> simp [u, e, hki]
    have hdu_sq : dag u * dag u = -(e i) := by
      rw [← map_mul, hu_sq, map_neg, hdag_e i]
    have hdu_ne : ∀ k : Fin g, k ≠ i → dag u k = 0 := by
      intro k hki
      have hk := congrFun hdu_sq k
      simp only [Pi.mul_apply, Pi.neg_apply, e, Pi.single_eq_of_ne hki, neg_zero] at hk
      exact mul_self_eq_zero.mp hk
    have hdu_i : dag u i = Complex.I ∨ dag u i = -Complex.I := by
      have hi := congrFun hdu_sq i
      simp only [Pi.mul_apply, Pi.neg_apply, e, Pi.single_eq_same] at hi
      have hfac : (dag u i - Complex.I) * (dag u i + Complex.I) = 0 := by
        calc (dag u i - Complex.I) * (dag u i + Complex.I)
            = dag u i * dag u i - Complex.I * Complex.I := by ring
          _ = -1 - (-1) := by rw [hi, Complex.I_mul_I]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    have hdu_neg : dag u i = -Complex.I := by
      rcases hdu_i with hposI | hnegI
      · exfalso
        have hu_ne : u ≠ 0 := by
          intro h0
          have := congrFun h0 i
          simp [u] at this
        have hgt := hpos.2 u hu_ne
        have hsum : ∑ k : Fin g, (u k * dag u k).re = (Complex.I * dag u i).re := by
          rw [Finset.sum_eq_single i]
          · simp [u]
          · intro k _ hki; simp [u, hki]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsum, hposI, Complex.I_mul_I, Complex.neg_re, Complex.one_re] at hgt
        linarith
      · exact hnegI
    ext k
    by_cases hki : k = i
    · subst hki; simp [u, hdu_neg]
    · simp [u, hki, hdu_ne k hki]
  -- Step 5: Decompose any x : Fin g → ℂ over ℝ in basis {e k, Pi.single k I}
  intro x i
  have hx_decomp : x = ∑ k : Fin g,
      ((x k).re • e k + (x k).im • (Pi.single k Complex.I : Fin g → ℂ)) := by
    ext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    rw [Finset.sum_eq_single j]
    · simp [e, Complex.re_add_im]
    · intro k _ hkj; simp [e, hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  conv_lhs => rw [hx_decomp]
  rw [map_sum]
  simp only [Finset.sum_apply, map_add, map_smul, hdag_e, hdag_I, Pi.add_apply, Pi.smul_apply,
    Pi.neg_apply, Complex.real_smul]
  rw [Finset.sum_eq_single i]
  · simp [e, Complex.ext_iff]
  · intro k _ hki; simp [e, hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi


/-- **Remark 2.5(a) (Exact Trace-Gram Polarization)** (`rem:split-cm-cent`). -/
theorem rem_trace_gram_polarization
    {E V : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    {g : ℕ} (b : Module.Basis (Fin g) ℚ E)
    [AddCommGroup V] [Module ℚ V] [Module E V] [IsScalarTower ℚ E V]
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (hB_symm : ∀ u v, B u v = B v u)
    (hB_pos : ∀ v : V, v ≠ 0 → 0 < B v v) :
    (traceGramMatrix b).IsSymm ∧
    (∀ c : Fin g → ℚ, c ≠ 0 → 0 < ∑ i : Fin g, ∑ j : Fin g, c i * traceGramMatrix b i j * c j) ∧
    IsUnit (traceGramMatrix b).det ∧
    (∀ u v, traceGramPolarization b B u v = traceGramPolarization b B v u) ∧
    (∀ v : V, v ≠ 0 → 0 < traceGramPolarization b B v v) ∧
    (∀ (y : E) (u v : V),
      traceGramPolarization b B (y • u) v = traceGramPolarization b B u (y • v)) := by
  have hsymm : (traceGramMatrix b).IsSymm := by
    ext i j
    simp [traceGramMatrix, mul_comm]
  have hG_pos : ∀ c : Fin g → ℚ, c ≠ 0 →
      0 < ∑ i : Fin g, ∑ j : Fin g, c i * traceGramMatrix b i j * c j := by
    intro c hc
    let u : E := ∑ i : Fin g, c i • b i
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hc
      ext i
      exact Fintype.linearIndependent_iff.mp b.linearIndependent c hu0 i
    have hsum_eq : ∑ i : Fin g, ∑ j : Fin g, c i * traceGramMatrix b i j * c j =
        Algebra.trace ℚ E (u * u) := by
      dsimp only [u]
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, traceGramMatrix]
      ring
    rw [hsum_eq]
    exact trace_sq_pos_of_totallyReal hu_ne
  have hdet : IsUnit (traceGramMatrix b).det := by
    rw [isUnit_iff_ne_zero]
    have hmat : traceGramMatrix b = (Algebra.traceForm ℚ E).toMatrix b := by
      ext i j
      simp [traceGramMatrix, Algebra.traceForm_apply]
    rw [hmat]
    exact det_traceForm_ne_zero b
  -- Obtain a trace-orthogonal ℚ-basis e of E indexed by Fin g
  have htr_symm : LinearMap.IsSymm (Algebra.traceForm ℚ E) :=
    ⟨fun x y => by simp [Algebra.traceForm_apply, mul_comm]⟩
  obtain ⟨e₀, he₀_orth⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (B := Algebra.traceForm ℚ E) htr_symm
  have hfg : Module.finrank ℚ E = g := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let e : Module.Basis (Fin g) ℚ E := e₀.reindex (finCongr hfg)
  have he_orth : ∀ {i j : Fin g}, i ≠ j → Algebra.trace ℚ E (e i * e j) = 0 := by
    intro i j hij
    have hne : (finCongr hfg).symm i ≠ (finCongr hfg).symm j :=
      fun h => hij ((finCongr hfg).symm.injective h)
    simpa [e, Algebra.traceForm_apply] using he₀_orth hne
  let c : Fin g → ℚ := fun k => Algebra.trace ℚ E (e k * e k)
  have hc_pos : ∀ k, 0 < c k := fun k => trace_sq_pos_of_totallyReal (e.ne_zero k)
  have hc_ne : ∀ k, c k ≠ 0 := fun k => (hc_pos k).ne'
  -- Change-of-basis matrices P (b in terms of e) and Q (e in terms of b)
  let P : Matrix (Fin g) (Fin g) ℚ := fun k i => e.repr (b i) k
  let Q : Matrix (Fin g) (Fin g) ℚ := fun i k => b.repr (e k) i
  have hb_in_e : ∀ i, b i = ∑ k, P k i • e k := fun i => (e.sum_repr (b i)).symm
  have he_in_b : ∀ k, e k = ∑ i, Q i k • b i := fun k => (b.sum_repr (e k)).symm
  have hPQ : P * Q = 1 := by
    ext k l
    have h1 : e l = ∑ k', (P * Q) k' l • e k' := by
      calc e l = ∑ i, Q i l • b i := he_in_b l
        _ = ∑ i, Q i l • ∑ k', P k' i • e k' := by simp_rw [← hb_in_e]
        _ = ∑ i, ∑ k', (P k' i * Q i l) • e k' := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun k' _ => ?_
              rw [smul_smul, mul_comm]
        _ = ∑ k', ∑ i, (P k' i * Q i l) • e k' := Finset.sum_comm
        _ = ∑ k', (P * Q) k' l • e k' := by
              refine Finset.sum_congr rfl fun k' _ => ?_
              rw [← Finset.sum_smul]
              rfl
    have h2 : e l = ∑ k', ((1 : Matrix (Fin g) (Fin g) ℚ) k' l) • e k' := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro k' _ hkl; simp [hkl]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    have hdiff : ∑ k', ((P * Q) k' l - (1 : Matrix (Fin g) (Fin g) ℚ) k' l) • e k' = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← h1, ← h2, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp e.linearIndependent _ hdiff k)
  have hQP : Q * P = 1 := by
    ext i j
    have h1 : b j = ∑ i', (Q * P) i' j • b i' := by
      calc b j = ∑ k, P k j • e k := hb_in_e j
        _ = ∑ k, P k j • ∑ i', Q i' k • b i' := by simp_rw [← he_in_b]
        _ = ∑ k, ∑ i', (Q i' k * P k j) • b i' := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i' _ => ?_
              rw [smul_smul, mul_comm]
        _ = ∑ i', ∑ k, (Q i' k * P k j) • b i' := Finset.sum_comm
        _ = ∑ i', (Q * P) i' j • b i' := by
              refine Finset.sum_congr rfl fun i' _ => ?_
              rw [← Finset.sum_smul]
              rfl
    have h2 : b j = ∑ i', ((1 : Matrix (Fin g) (Fin g) ℚ) i' j) • b i' := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i' _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hdiff : ∑ i', ((Q * P) i' j - (1 : Matrix (Fin g) (Fin g) ℚ) i' j) • b i' = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← h1, ← h2, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ hdiff i)
  have hG_factor : traceGramMatrix b = P.transpose * Matrix.diagonal c * P := by
    ext i j
    calc traceGramMatrix b i j
        = Algebra.trace ℚ E ((∑ k, P k i • e k) * (∑ l, P l j • e l)) := by
            rw [← hb_in_e i, ← hb_in_e j]; rfl
      _ = ∑ k, ∑ l, P k i * P l j * Algebra.trace ℚ E (e k * e l) := by
            rw [Finset.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, map_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, map_smul,
              smul_eq_mul, smul_eq_mul]
            ring
      _ = ∑ k, P k i * c k * P k j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · ring
            · intro l _ hlk; rw [he_orth (Ne.symm hlk), mul_zero]
            · intro hk; exact absurd (Finset.mem_univ k) hk
      _ = (P.transpose * Matrix.diagonal c * P) i j := by
            rw [Matrix.mul_apply]
            simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  -- Deduce exact inverse formula (traceGramMatrix b)⁻¹ = Q * diagonal c⁻¹ * Qᵀ
  have hGinv_eq : (traceGramMatrix b)⁻¹ = Q * Matrix.diagonal (fun k => (c k)⁻¹) * Q.transpose := by
    have hleft : (Q * Matrix.diagonal (fun k => (c k)⁻¹) * Q.transpose) * traceGramMatrix b = 1 := by
      rw [hG_factor]
      have hQtPt : Q.transpose * P.transpose = 1 := by
        rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
      have hdiag : Matrix.diagonal (fun k => (c k)⁻¹) * Matrix.diagonal c = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext k l
        by_cases hkl : k = l
        · subst hkl; simp [Matrix.diagonal, inv_mul_cancel₀ (hc_ne k)]
        · simp [Matrix.diagonal, hkl]
      calc Q * Matrix.diagonal (fun k => (c k)⁻¹) * Q.transpose *
            (P.transpose * Matrix.diagonal c * P)
          = Q * Matrix.diagonal (fun k => (c k)⁻¹) * (Q.transpose * P.transpose) *
              Matrix.diagonal c * P := by simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal (fun k => (c k)⁻¹) * Matrix.diagonal c) * P := by
              rw [hQtPt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q * P := by rw [hdiag, Matrix.mul_one]
        _ = 1 := hQP
    calc (traceGramMatrix b)⁻¹
        = 1 * (traceGramMatrix b)⁻¹ := (Matrix.one_mul _).symm
      _ = ((Q * Matrix.diagonal (fun k => (c k)⁻¹) * Q.transpose) * traceGramMatrix b) *
            (traceGramMatrix b)⁻¹ := by rw [hleft]
      _ = Q * Matrix.diagonal (fun k => (c k)⁻¹) * Q.transpose *
            (traceGramMatrix b * (traceGramMatrix b)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun k => (c k)⁻¹) * Q.transpose := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  -- Hence traceGramPolarization b B u v = ∑ k, (c k)⁻¹ * B (e k • u) (e k • v)!
  have hB'_orth : ∀ u v : V,
      traceGramPolarization b B u v = ∑ k : Fin g, (c k)⁻¹ * B (e k • u) (e k • v) := by
    intro u v
    change ∑ i : Fin g, ∑ j : Fin g, (traceGramMatrix b)⁻¹ i j * B (b i • u) (b j • v) = _
    have hentry : ∀ i j : Fin g,
        (traceGramMatrix b)⁻¹ i j = ∑ k : Fin g, Q i k * (c k)⁻¹ * Q j k := by
      intro i j
      rw [hGinv_eq, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp_rw [hentry, Finset.sum_mul]
    calc ∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, Q i k * (c k)⁻¹ * Q j k * B (b i • u) (b j • v)
        = ∑ i : Fin g, ∑ k : Fin g, ∑ j : Fin g, Q i k * (c k)⁻¹ * Q j k * B (b i • u) (b j • v) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin g, ∑ i : Fin g, ∑ j : Fin g, Q i k * (c k)⁻¹ * Q j k * B (b i • u) (b j • v) :=
            Finset.sum_comm
      _ = ∑ k : Fin g, (c k)⁻¹ * B (e k • u) (e k • v) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [he_in_b k, Finset.sum_smul, Finset.sum_smul, map_sum B, LinearMap.sum_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsm1 : (Q i k • b i) • u = Q i k • (b i • u) := smul_assoc _ _ _
            have hsm2 : (Q j k • b j) • v = Q j k • (b j • v) := smul_assoc _ _ _
            rw [hsm1, hsm2, map_smul B (Q i k), LinearMap.smul_apply,
              map_smul (B (b i • u)) (Q j k), smul_eq_mul, smul_eq_mul]
            ring
  refine ⟨hsymm, hG_pos, hdet, ?_, ?_, ?_⟩
  · -- Symmetry of traceGramPolarization b B
    intro u v
    rw [hB'_orth, hB'_orth]
    exact Finset.sum_congr rfl fun k _ => by rw [hB_symm]
  · -- Strict positive definiteness of traceGramPolarization b B
    intro v hv
    rw [hB'_orth]
    have hg_pos : 0 < g := hfg ▸ Module.finrank_pos
    have hne : (Finset.univ : Finset (Fin g)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hg_pos⟩⟩
    refine Finset.sum_pos (fun k _ => ?_) hne
    exact mul_pos (inv_pos.mpr (hc_pos k)) (hB_pos _ (smul_ne_zero (e.ne_zero k) hv))
  · -- E-self-adjointness of traceGramPolarization b B
    intro y u v
    rw [hB'_orth, hB'_orth]
    let M : Fin g → Fin g → ℚ := fun j i => e.repr (y * e i) j
    have hy_expand : ∀ i, y * e i = ∑ j, M j i • e j := fun i => (e.sum_repr (y * e i)).symm
    have hM_sym : ∀ i j, c j * M j i = c i * M i j := by
      intro i j
      have h1 : Algebra.trace ℚ E (e j * (y * e i)) = c j * M j i := by
        rw [hy_expand i, Finset.mul_sum, map_sum, Finset.sum_eq_single j]
        · rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
        · intro k _ hkj
          rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, he_orth (Ne.symm hkj), mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have h2 : Algebra.trace ℚ E (e i * (y * e j)) = c i * M i j := by
        rw [hy_expand j, Finset.mul_sum, map_sum, Finset.sum_eq_single i]
        · rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
        · intro k _ hki
          rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, he_orth (Ne.symm hki), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [← h1, ← h2]
      congr 1
      ring
    have hM_ratio : ∀ i j, (c i)⁻¹ * M j i = (c j)⁻¹ * M i j := by
      intro i j
      have h := hM_sym i j
      have hci := hc_ne i
      have hcj := hc_ne j
      field_simp [hci, hcj]
      linarith
    have hlhs : ∑ i, (c i)⁻¹ * B (e i • (y • u)) (e i • v) =
        ∑ i, ∑ j, ((c i)⁻¹ * M j i) * B (e j • u) (e i • v) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_comm (e i) y, hy_expand i, Finset.sum_smul, map_sum, LinearMap.sum_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsm : (M j i • e j) • u = M j i • (e j • u) := smul_assoc (M j i) (e j) u
      rw [hsm, map_smul B (M j i), LinearMap.smul_apply, smul_eq_mul, mul_assoc]
    have hrhs : ∑ j, (c j)⁻¹ * B (e j • u) (e j • (y • v)) =
        ∑ j, ∑ i, ((c j)⁻¹ * M i j) * B (e j • u) (e i • v) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, mul_comm (e j) y, hy_expand j, Finset.sum_smul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsm : (M i j • e i) • v = M i j • (e i • v) := smul_assoc (M i j) (e i) v
      rw [hsm, map_smul (B (e j • u)) (M i j), smul_eq_mul, mul_assoc]
    rw [hlhs, hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hM_ratio i j]

/-- **Remark 2.5(b) (Exact Geometric Centralizer in `M_{e₀}(M)`)** (`rem:split-cm-cent`). -/
theorem rem_split_cm_centralizer
    {M : Type} [Field M] {e₀ : ℕ}
    (M' : Subalgebra M (Matrix (Fin e₀) (Fin e₀) M))
    (E' : Subring (Matrix (Fin e₀) (Fin e₀) M))
    (hEM' : ∀ y ∈ E', y ∈ M')
    (hself : ∀ x : Matrix (Fin e₀) (Fin e₀) M,
      (∀ y ∈ M', x * y = y * x) ↔ x ∈ M')
    (hgen : Algebra.adjoin M (E' : Set (Matrix (Fin e₀) (Fin e₀) M)) = M') :
    ∀ x : Matrix (Fin e₀) (Fin e₀) M,
      (∀ y ∈ E', x * y = y * x) ↔ x ∈ M' := by
  intro x
  constructor
  · intro hcomm
    rw [← hself x]
    have hle : M' ≤ Subalgebra.centralizer M {x} := by
      rw [← hgen]
      refine Algebra.adjoin_le fun y hy z hz => ?_
      rw [Set.mem_singleton_iff.mp hz]
      exact hcomm y hy
    intro y hy
    exact hle hy x (Set.mem_singleton x)
  · intro hx y hy
    exact (hself x).mpr hx y (hEM' y hy)

/-- **Proposition 3.1 (Galois Compositum Tower)** (`prop:rm-completion`, TeX L945–954). -/
theorem prop_rm_completion_galois_tower
    {F R H' P₀ L : Type} [Field F] [Field R] [Field H'] [Field P₀] [Field L]
    [Algebra F R] [Algebra R H'] [Algebra R P₀] [Algebra H' L] [Algebra P₀ L]
    [Algebra F H'] [Algebra F P₀] [Algebra F L] [Algebra R L]
    [IsScalarTower F R H'] [IsScalarTower F R P₀] [IsScalarTower R H' L]
    [IsScalarTower R P₀ L] [IsScalarTower F H' L] [IsScalarTower F P₀ L] [IsScalarTower F R L]
    [FiniteDimensional F L] [IsGalois F H'] [IsGalois F P₀] [IsGalois F L]
    (hcomp : Algebra.adjoin H' (Set.range (algebraMap P₀ L)) = ⊤)
    (habP0 : IsMulCommutative (P₀ ≃ₐ[R] P₀)) :
    let π : (L ≃ₐ[F] L) →* (H' ≃ₐ[F] H') := AlgEquiv.restrictNormalHom H'
    (π.ker).Normal ∧ IsMulCommutative π.ker ∧
      ∀ (Hα : Subgroup (H' ≃ₐ[F] H')) (y : L),
        y ∈ IntermediateField.fixedField (Hα.comap π) ↔
          ∃ x : H', x ∈ IntermediateField.fixedField Hα ∧ algebraMap H' L x = y := by
  intro π
  refine ⟨MonoidHom.normal_ker π, ?_, ?_⟩
  · -- Restrict π.ker = Gal(L/H') injectively into the abelian group Gal(P₀/R)
    let πP : (L ≃ₐ[F] L) →* (P₀ ≃ₐ[F] P₀) := AlgEquiv.restrictNormalHom P₀
    let emb : π.ker →* (P₀ ≃ₐ[R] P₀) :=
      { toFun := fun σ =>
          { toRingEquiv := (πP σ.1).toRingEquiv
            commutes' := fun r => by
              have hfixH : π σ.1 = 1 := σ.2
              have hcommH := AlgEquiv.restrictNormal_commutes σ.1 H' (algebraMap R H' r)
              have hcommP := AlgEquiv.restrictNormal_commutes σ.1 P₀ (algebraMap R P₀ r)
              have hfixR : σ.1 (algebraMap R L r) = algebraMap R L r := by
                rw [IsScalarTower.algebraMap_apply R H' L r, ← hcommH,
                  show (σ.1.restrictNormal H') (algebraMap R H' r) = (π σ.1) (algebraMap R H' r) from rfl,
                  hfixH, AlgEquiv.one_apply]
              have hP : algebraMap P₀ L ((πP σ.1) (algebraMap R P₀ r)) =
                  algebraMap P₀ L (algebraMap R P₀ r) := by
                calc algebraMap P₀ L ((πP σ.1) (algebraMap R P₀ r))
                    = σ.1 (algebraMap P₀ L (algebraMap R P₀ r)) := hcommP
                  _ = σ.1 (algebraMap R L r) := by rw [← IsScalarTower.algebraMap_apply R P₀ L r]
                  _ = algebraMap R L r := hfixR
                  _ = algebraMap P₀ L (algebraMap R P₀ r) :=
                        IsScalarTower.algebraMap_apply R P₀ L r
              exact (algebraMap P₀ L).injective hP }
        map_one' := by ext x; simp [πP]
        map_mul' := fun σ₁ σ₂ => by ext x; simp [πP] }
    have hemb_inj : Function.Injective emb := by
      intro σ₁ σ₂ h
      have hagreeP : ∀ p : P₀, σ₁.1 (algebraMap P₀ L p) = σ₂.1 (algebraMap P₀ L p) := by
        intro p
        have hp : (πP σ₁.1) p = (πP σ₂.1) p := congrFun (congrArg DFunLike.coe h) p
        rw [← AlgEquiv.restrictNormal_commutes σ₁.1 P₀ p,
            ← AlgEquiv.restrictNormal_commutes σ₂.1 P₀ p]
        exact congrArg (algebraMap P₀ L) hp
      have hfixH' : ∀ (σ : π.ker) (x : H'), σ.1 (algebraMap H' L x) = algebraMap H' L x := by
        intro σ x
        have hcommH := AlgEquiv.restrictNormal_commutes σ.1 H' x
        have hfixH : π σ.1 = 1 := σ.2
        rw [← hcommH,
          show (σ.1.restrictNormal H') x = (π σ.1) x from rfl, hfixH, AlgEquiv.one_apply]
      let f₁ : L →ₐ[H'] L :=
        { toRingHom := σ₁.1.toRingHom
          commutes' := fun x => hfixH' σ₁ x }
      let f₂ : L →ₐ[H'] L :=
        { toRingHom := σ₂.1.toRingHom
          commutes' := fun x => hfixH' σ₂ x }
      have heq_sub : Algebra.adjoin H' (Set.range (algebraMap P₀ L)) ≤ AlgHom.equalizer f₁ f₂ := by
        refine Algebra.adjoin_le fun z hz => ?_
        rcases hz with ⟨p, rfl⟩
        exact hagreeP p
      rw [hcomp] at heq_sub
      apply Subtype.ext
      ext y
      exact heq_sub (show y ∈ (⊤ : Subalgebra H' L) from trivial)
    refine ⟨⟨fun σ₁ σ₂ => hemb_inj ?_⟩⟩
    rw [map_mul, map_mul]
    exact habP0.1.comm _ _
  · -- Full fixed field equality for every y : L
    intro Hα y
    constructor
    · intro hy
      -- First show y lies in the image of H' inside L via the Fundamental Theorem of Galois Theory
      let KH' : IntermediateField F L := (IsScalarTower.toAlgHom F H' L).fieldRange
      have hfix_le : KH'.fixingSubgroup ≤ Hα.comap π := by
        intro σ hσ
        have hpi1 : π σ = 1 := by
          ext x
          have hxmem : algebraMap H' L x ∈ KH' := ⟨x, rfl⟩
          have hfix : σ (algebraMap H' L x) = algebraMap H' L x :=
            (IntermediateField.mem_fixingSubgroup_iff KH' σ).mp hσ (algebraMap H' L x) hxmem
          exact (algebraMap H' L).injective ((AlgEquiv.restrictNormal_commutes σ H' x).trans hfix)
        change π σ ∈ Hα
        rw [hpi1]
        exact Hα.one_mem
      have hy_KH' : y ∈ IntermediateField.fixedField KH'.fixingSubgroup := by
        rw [IntermediateField.mem_fixedField_iff] at hy ⊢
        intro σ hσ
        exact hy σ (hfix_le hσ)
      rw [IsGalois.fixedField_fixingSubgroup KH'] at hy_KH'
      rcases hy_KH' with ⟨x, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rw [IntermediateField.mem_fixedField_iff] at hy ⊢
      intro τ hτ
      obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := H') (E := L) τ
      have hmem : σ ∈ Hα.comap π := by simpa [π, hσ] using hτ
      have hfix := hy σ hmem
      have hcomm := AlgEquiv.restrictNormal_commutes σ H' x
      have hpi : σ.restrictNormal H' = τ := hσ
      rw [hpi] at hcomm
      exact (algebraMap H' L).injective (hcomm.trans hfix)
    · rintro ⟨x, hx, rfl⟩
      rw [IntermediateField.mem_fixedField_iff] at hx ⊢
      intro σ hσ
      have hcomm := AlgEquiv.restrictNormal_commutes σ H' x
      have htau : (π σ) x = x := hx (π σ) hσ
      exact hcomm.symm.trans (congrArg (algebraMap H' L) htau)

end BSDArtinCMRM.Proofs
