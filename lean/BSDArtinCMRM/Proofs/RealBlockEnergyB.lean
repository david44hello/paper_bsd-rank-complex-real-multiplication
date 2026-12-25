-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.BlockEnergyDefs
public import BSDArtinCMRM.Proofs.AnalyticCore

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Matrix ComplexConjugate

/-! ### Section 4.3 Tracial Energy Form `Eq. (4.2)` and Quaternion `⋆`-Inclusion (`RealBlockEnergyB.lean`)

Proves:
- `Eq. (4.2)` (`sc:tracial`, `TeX 2060–2075`) across arbitrary finite products of real, complex,
  and quaternionic matrix blocks `M_q(ℝ)`, `M_q(ℂ)`, `M_q(ℍ)`, directly from both regular actions
  or from a spanning unitary group (`sec4_tracial_form_matrix_block`,
  `sec4_tracial_form_block_product`, `sec4_tracial_form_of_group_invariance`).
- Section 4.3 quaternion anticommuting units `⋆`-inclusion and normalized real trace
  (`TeX 2076–2088`, `sec4_block_quaternion_star_inclusion`,
  `sec4_quaternion_star_inclusion_normRealTrace`), given the supplied `T`-weight formula,
  group conjugation `c t c⁻¹ = t⁻¹`, and `c²` square data.
-/

lemma matNormRealTrace_add {q : ℕ} {D : Type*}
    [Ring D] [StarRing D] [Algebra ℝ D] [HasRealPartStar D]
    (X Y : Matrix (Fin q) (Fin q) D) :
    matNormRealTrace (X + Y) = matNormRealTrace X + matNormRealTrace Y := by
  simp only [matNormRealTrace, Matrix.add_apply, map_add, Finset.sum_add_distrib, mul_add]

lemma matNormRealTrace_smul {q : ℕ} {D : Type*}
    [Ring D] [StarRing D] [Algebra ℝ D] [HasRealPartStar D]
    (r : ℝ) (X : Matrix (Fin q) (Fin q) D) :
    matNormRealTrace (r • X) = r * matNormRealTrace X := by
  simp only [matNormRealTrace, Matrix.smul_apply, map_smul, smul_eq_mul, ← Finset.mul_sum]
  ring

lemma matNormRealTrace_neg {q : ℕ} {D : Type*}
    [Ring D] [StarRing D] [Algebra ℝ D] [HasRealPartStar D]
    (X : Matrix (Fin q) (Fin q) D) :
    matNormRealTrace (-X) = -matNormRealTrace X := by
  simpa using matNormRealTrace_smul (-1 : ℝ) X

lemma matNormRealTrace_one {q : ℕ} (hq : 0 < q) {D : Type*}
    [Ring D] [StarRing D] [Algebra ℝ D] [HasRealPartStar D] :
    matNormRealTrace (1 : Matrix (Fin q) (Fin q) D) = 1 := by
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [matNormRealTrace, HasRealPartStar.reD_one, hq_ne]

lemma matNormRealTrace_conjTranspose {q : ℕ} {D : Type*}
    [Ring D] [StarRing D] [Algebra ℝ D] [HasRealPartStar D]
    (X : Matrix (Fin q) (Fin q) D) :
    matNormRealTrace Xᴴ = matNormRealTrace X := by
  simp only [matNormRealTrace, Matrix.conjTranspose_apply, HasRealPartStar.reD_star]

lemma matNormRealTrace_eq_zero_of_skew {q : ℕ} {D : Type*}
    [Ring D] [StarRing D] [Algebra ℝ D] [HasRealPartStar D]
    {X : Matrix (Fin q) (Fin q) D} (hskew : Xᴴ = -X) :
    matNormRealTrace X = 0 := by
  have h1 : matNormRealTrace X = -matNormRealTrace X := by
    calc
      matNormRealTrace X = matNormRealTrace Xᴴ := (matNormRealTrace_conjTranspose X).symm
      _ = matNormRealTrace (-X) := by rw [hskew]
      _ = -matNormRealTrace X := matNormRealTrace_neg X
  linarith

private lemma matrix_eq_sum_single {q : ℕ} {D : Type*} [Ring D]
    (X : Matrix (Fin q) (Fin q) D) :
    X = ∑ i : Fin q, ∑ j : Fin q, Matrix.single i j (X i j) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb
      simp [hjb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hia]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private lemma matrix_single_mul_single {q : ℕ} {D : Type*} [Ring D]
    (i j k l : Fin q) (a b : D) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  ext r s
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hr : i = r <;> by_cases hs : l = s <;> simp [hr, hs]
    · intro t _ htj
      simp [htj.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · simp only [hjk, ↓reduceIte, Matrix.mul_apply, Matrix.zero_apply, Matrix.single_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hjt : j = t
    · subst hjt
      simp [Ne.symm hjk]
    · simp [hjt]

private lemma matrix_single_conjTranspose {q : ℕ} {D : Type*} [Ring D] [StarRing D]
    (i j : Fin q) (a : D) :
    (Matrix.single i j a)ᴴ = Matrix.single j i (star a) := by
  ext r s
  simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases h1 : i = s <;> by_cases h2 : j = r <;> simp [h1, h2]

/-- **Section 4.3 Single-Block Tracial Energy Form (`Eq. (4.2)` / `sc:tracial`, `TeX 2065–2075`):**
On any real matrix block `M_q(D)` (`q > 0`, `D = ℝ`, `ℂ`, or `Quaternion ℝ`), any symmetric
positive-semidefinite real bilinear form `B` satisfying left- and right-regular adjoint invariance
`B (Z * X) Y = B X (Zᴴ * Y)` and `B (X * Z) Y = B X (Y * Zᴴ)` is a nonnegative scalar multiple of
the normalized real trace inner product: `B X Y = B 1 1 * τ(Xᴴ * Y)` with `0 ≤ B 1 1`. -/
theorem sec4_tracial_form_matrix_block {q : ℕ} (hq : 0 < q) {D : Type*}
    [Ring D] [StarRing D] [Algebra ℝ D] [HasRealPartStar D]
    (B : Matrix (Fin q) (Fin q) D →ₗ[ℝ] Matrix (Fin q) (Fin q) D →ₗ[ℝ] ℝ)
    (hB_symm : ∀ X Y, B X Y = B Y X)
    (hB_psd : ∀ X, 0 ≤ B X X)
    (hB_left : ∀ Z X Y, B (Z * X) Y = B X (Zᴴ * Y))
    (hB_right : ∀ Z X Y, B (X * Z) Y = B X (Y * Zᴴ)) :
    0 ≤ B 1 1 ∧
    ∀ X Y, B X Y = B 1 1 * matNormRealTrace (Xᴴ * Y) := by
  let φ : Matrix (Fin q) (Fin q) D →ₗ[ℝ] ℝ := B 1
  have hB_eq : ∀ X Y, B X Y = φ (Xᴴ * Y) := by
    intro X Y
    calc
      B X Y = B (X * 1) Y := by rw [mul_one]
      _ = B 1 (Xᴴ * Y) := hB_left X 1 Y
  have hφ_comm : ∀ Z Y, φ (Z * Y) = φ (Y * Z) := by
    intro Z Y
    calc
      φ (Z * Y) = B 1 ((Zᴴ)ᴴ * Y) := by rw [Matrix.conjTranspose_conjTranspose]
      _ = B (Zᴴ * 1) Y := (hB_left Zᴴ 1 Y).symm
      _ = B (1 * Zᴴ) Y := by rw [mul_one, one_mul]
      _ = B 1 (Y * (Zᴴ)ᴴ) := hB_right Zᴴ 1 Y
      _ = φ (Y * Z) := by rw [Matrix.conjTranspose_conjTranspose]
  have hφ_star : ∀ X, φ Xᴴ = φ X := by
    intro X
    calc
      φ Xᴴ = B 1 (Xᴴ * 1) := by rw [mul_one]
      _ = B (X * 1) 1 := (hB_left X 1 1).symm
      _ = B 1 X := by rw [mul_one, hB_symm]
  have hφ_offdiag : ∀ (i j : Fin q) (d : D), i ≠ j → φ (Matrix.single i j d) = 0 := by
    intro i j d hij
    have h1 : Matrix.single i j d = Matrix.single i i (1 : D) * Matrix.single i j d := by
      rw [matrix_single_mul_single]; simp
    have h2 : Matrix.single i j d * Matrix.single i i (1 : D) = 0 := by
      rw [matrix_single_mul_single]; simp [hij.symm]
    rw [h1, hφ_comm, h2, map_zero]
  let i₀ : Fin q := ⟨0, hq⟩
  have hφ_diag_eq : ∀ (i : Fin q) (d : D), φ (Matrix.single i i d) = φ (Matrix.single i₀ i₀ d) := by
    intro i d
    have h1 : Matrix.single i i d = Matrix.single i i₀ d * Matrix.single i₀ i (1 : D) := by
      rw [matrix_single_mul_single]; simp
    have h2 : Matrix.single i₀ i (1 : D) * Matrix.single i i₀ d = Matrix.single i₀ i₀ d := by
      rw [matrix_single_mul_single]; simp
    rw [h1, hφ_comm, h2]
  have hφ_diag_re : ∀ (i : Fin q) (d : D),
      φ (Matrix.single i i d) = HasRealPartStar.reD d * φ (Matrix.single i₀ i₀ (1 : D)) := by
    intro i d
    rw [hφ_diag_eq i d]
    have hadd : Matrix.single i₀ i₀ d + (Matrix.single i₀ i₀ d)ᴴ =
        (2 * HasRealPartStar.reD d) • Matrix.single i₀ i₀ (1 : D) := by
      rw [matrix_single_conjTranspose]
      ext r s
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]
      by_cases h : i₀ = r ∧ i₀ = s
      · rcases h with ⟨rfl, rfl⟩
        simp [HasRealPartStar.add_star_eq, Algebra.algebraMap_eq_smul_one]
      · simp [h]
    have h2 : 2 * φ (Matrix.single i₀ i₀ d) =
        2 * HasRealPartStar.reD d * φ (Matrix.single i₀ i₀ (1 : D)) := by
      calc
        2 * φ (Matrix.single i₀ i₀ d)
            = φ (Matrix.single i₀ i₀ d) + φ (Matrix.single i₀ i₀ d) := by ring
        _ = φ (Matrix.single i₀ i₀ d) + φ (Matrix.single i₀ i₀ d)ᴴ := by rw [hφ_star]
        _ = φ (Matrix.single i₀ i₀ d + (Matrix.single i₀ i₀ d)ᴴ) := (map_add φ _ _).symm
        _ = φ ((2 * HasRealPartStar.reD d) • Matrix.single i₀ i₀ (1 : D)) := by rw [hadd]
        _ = (2 * HasRealPartStar.reD d) * φ (Matrix.single i₀ i₀ (1 : D)) := by
              rw [map_smul, smul_eq_mul]
    linarith
  have hφ_eval : ∀ X : Matrix (Fin q) (Fin q) D,
      φ X = (∑ i : Fin q, HasRealPartStar.reD (X i i)) * φ (Matrix.single i₀ i₀ (1 : D)) := by
    intro X
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · exact hφ_diag_re i (X i i)
    · intro j _ hji
      exact hφ_offdiag i j (X i j) hji.symm
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hφ_one : φ 1 = (q : ℝ) * φ (Matrix.single i₀ i₀ (1 : D)) := by
    have h := hφ_eval 1
    simpa [HasRealPartStar.reD_one] using h
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hφ_trace : ∀ X, φ X = B 1 1 * matNormRealTrace X := by
    intro X
    rw [hφ_eval X, matNormRealTrace]
    have hc : φ (Matrix.single i₀ i₀ (1 : D)) = ((q : ℝ)⁻¹) * B 1 1 := by
      have h1 : B 1 1 = (q : ℝ) * φ (Matrix.single i₀ i₀ (1 : D)) := hφ_one
      rw [h1]
      field_simp [hq_ne]
    rw [hc]
    ring
  refine ⟨hB_psd 1, fun X Y => ?_⟩
  rw [hB_eq X Y, hφ_trace]

/-- **Section 4.3 Block-Product Tracial Energy Form (`Eq. (4.2)` / `sc:tracial`, `TeX 2060–2075`):**
On any finite product `A = Π s : ι, Matrix (Fin (q s)) (Fin (q s)) (D s)` of real, complex, and/or
quaternionic matrix blocks (`q s > 0`), any symmetric PSD bilinear form `B` satisfying left- and
right-regular adjoint invariance decomposes as `B X Y = ∑_s b_s τ_s((X s)ᴴ * Y s)` with
`b_s = B (1_s) (1_s) ≥ 0`. -/
theorem sec4_tracial_form_block_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) (hq : ∀ s, 0 < q s)
    (D : ι → Type*) [∀ s, Ring (D s)] [∀ s, StarRing (D s)] [∀ s, Algebra ℝ (D s)]
    [∀ s, HasRealPartStar (D s)]
    (B : (∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)) →ₗ[ℝ]
         (∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)) →ₗ[ℝ] ℝ)
    (hB_symm : ∀ X Y, B X Y = B Y X)
    (hB_psd : ∀ X, 0 ≤ B X X)
    (hB_left : ∀ Z X Y, B (Z * X) Y = B X (star Z * Y))
    (hB_right : ∀ Z X Y, B (X * Z) Y = B X (Y * star Z)) :
    (∀ s : ι, 0 ≤ B (Pi.single s 1) (Pi.single s 1)) ∧
    ∀ X Y, B X Y = ∑ s : ι, B (Pi.single s 1) (Pi.single s 1) * matNormRealTrace ((X s)ᴴ * Y s) := by
  let A := ∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)
  have hsingle_star : ∀ (s : ι) (M : Matrix (Fin (q s)) (Fin (q s)) (D s)),
      star (Pi.single s M : A) = Pi.single s Mᴴ := by
    intro s M
    ext t i j
    by_cases hts : t = s
    · subst hts; simp
    · simp [Pi.single_eq_of_ne hts]
  have hsingle_mul : ∀ (s : ι) (M N : Matrix (Fin (q s)) (Fin (q s)) (D s)),
      (Pi.single s M : A) * (Pi.single s N : A) = Pi.single s (M * N) := by
    intro s M N
    ext t i j
    by_cases hts : t = s
    · subst hts; simp
    · simp [Pi.single_eq_of_ne hts]
  have hsingle_orth : ∀ {s t : ι}, s ≠ t →
      (Pi.single s (1 : Matrix (Fin (q s)) (Fin (q s)) (D s)) : A) *
      (Pi.single t (1 : Matrix (Fin (q t)) (Fin (q t)) (D t)) : A) = 0 := by
    intro s t hst
    ext r i j
    by_cases hrs : r = s
    · subst hrs; simp [Pi.single_eq_of_ne hst]
    · simp [Pi.single_eq_of_ne hrs]
  have hdecomp : ∀ X : A, X = ∑ s : ι, (Pi.single s (X s) : A) := by
    intro X
    ext s i j
    simp [Finset.sum_apply]
  have hB_orth : ∀ {s t : ι}, s ≠ t →
      ∀ (M : Matrix (Fin (q s)) (Fin (q s)) (D s)) (N : Matrix (Fin (q t)) (Fin (q t)) (D t)),
        B (Pi.single s M) (Pi.single t N) = 0 := by
    intro s t hst M N
    have hM : (Pi.single s M : A) = (Pi.single s 1 : A) * (Pi.single s M : A) := by
      rw [hsingle_mul, one_mul]
    have hN : (Pi.single t N : A) = (Pi.single t 1 : A) * (Pi.single t N : A) := by
      rw [hsingle_mul, one_mul]
    calc
      B (Pi.single s M) (Pi.single t N)
          = B ((Pi.single s 1 : A) * (Pi.single s M : A)) ((Pi.single t 1 : A) * (Pi.single t N : A)) := by
            rw [← hM, ← hN]
      _ = B (Pi.single s M) (star (Pi.single s 1 : A) * ((Pi.single t 1 : A) * (Pi.single t N : A))) :=
            hB_left _ _ _
      _ = B (Pi.single s M) (((Pi.single s 1 : A) * (Pi.single t 1 : A)) * (Pi.single t N : A)) := by
            rw [hsingle_star, Matrix.conjTranspose_one, mul_assoc]
      _ = 0 := by rw [hsingle_orth hst, zero_mul, map_zero]
  have hblock : ∀ s : ι,
      0 ≤ B (Pi.single s 1) (Pi.single s 1) ∧
      ∀ M N : Matrix (Fin (q s)) (Fin (q s)) (D s),
        B (Pi.single s M) (Pi.single s N) =
          B (Pi.single s 1) (Pi.single s 1) * matNormRealTrace (Mᴴ * N) := by
    intro s
    let ιs : Matrix (Fin (q s)) (Fin (q s)) (D s) →ₗ[ℝ] A :=
      LinearMap.single ℝ (fun t => Matrix (Fin (q t)) (Fin (q t)) (D t)) s
    let Bs : Matrix (Fin (q s)) (Fin (q s)) (D s) →ₗ[ℝ]
             Matrix (Fin (q s)) (Fin (q s)) (D s) →ₗ[ℝ] ℝ :=
      { toFun := fun M => (B (ιs M)).comp ιs
        map_add' := fun M₁ M₂ => by ext N; simp
        map_smul' := fun r M => by ext N; simp }
    have hBs_apply : ∀ M N, Bs M N = B (Pi.single s M) (Pi.single s N) := fun M N => rfl
    have hres := sec4_tracial_form_matrix_block (hq s) Bs
      (fun M N => by simpa [hBs_apply] using hB_symm (Pi.single s M) (Pi.single s N))
      (fun M => by simpa [hBs_apply] using hB_psd (Pi.single s M))
      (fun Z M N => by
        simp only [hBs_apply]
        rw [← hsingle_mul, hB_left, hsingle_star, hsingle_mul])
      (fun Z M N => by
        simp only [hBs_apply]
        rw [← hsingle_mul, hB_right, hsingle_star, hsingle_mul])
    simpa [hBs_apply] using hres
  refine ⟨fun s => (hblock s).1, fun X Y => ?_⟩
  conv_lhs => rw [hdecomp X, hdecomp Y]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · exact (hblock s).2 (X s) (Y s)
  · intro t _ hts
    exact hB_orth hts (X t) (Y s)
  · intro hs; exact (hs (Finset.mem_univ s)).elim

/-- **Section 4.3 Spanning Unitary Group Bridge (`Eq. (4.2)` / `TeX 2070–2075`):**
If a unitary group homomorphism `T : G →* Aˣ` (`star (T g : A) = (T g⁻¹ : A)`) spans the block
product algebra `A` over `ℝ`, then left- and right-`G`-invariance of a symmetric PSD bilinear form
`B` implies left- and right-regular adjoint invariance for ALL `Z ∈ A`, hence `Eq. (4.2)`. -/
theorem sec4_tracial_form_of_group_invariance {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G]
    (q : ι → ℕ) (hq : ∀ s, 0 < q s)
    (D : ι → Type*) [∀ s, Ring (D s)] [∀ s, StarRing (D s)] [∀ s, Algebra ℝ (D s)]
    [∀ s, HasRealPartStar (D s)]
    (T : G →* (∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s))ˣ)
    (hT_unitary : ∀ g : G, star ((T g : _) : ∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)) =
      ((T g⁻¹ : _) : ∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)))
    (hT_span : Submodule.span ℝ (Set.range (fun g : G =>
      ((T g : _) : ∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)))) = ⊤)
    (B : (∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)) →ₗ[ℝ]
         (∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)) →ₗ[ℝ] ℝ)
    (hB_symm : ∀ X Y, B X Y = B Y X)
    (hB_psd : ∀ X, 0 ≤ B X X)
    (hB_leftG : ∀ (g : G) X Y, B ((T g : _) * X) ((T g : _) * Y) = B X Y)
    (hB_rightG : ∀ (g : G) X Y, B (X * (T g : _)) (Y * (T g : _)) = B X Y) :
    (∀ s : ι, 0 ≤ B (Pi.single s 1) (Pi.single s 1)) ∧
    ∀ X Y, B X Y = ∑ s : ι, B (Pi.single s 1) (Pi.single s 1) * matNormRealTrace ((X s)ᴴ * Y s) := by
  let A := ∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)
  have hstar_smul : ∀ (r : ℝ) (W : A), star (r • W) = r • star W := by
    intro r W
    ext s i j
    exact HasRealPartStar.star_smul_real r (W s j i)
  have hB_left : ∀ Z X Y : A, B (Z * X) Y = B X (star Z * Y) := by
    intro Z X Y
    have hZ : Z ∈ Submodule.span ℝ (Set.range (fun g : G => ((T g : Aˣ) : A))) := by
      rw [hT_span]; trivial
    refine Submodule.span_induction (p := fun W _ => B (W * X) Y = B X (star W * Y))
      (fun W hW => ?_) (by simp)
      (fun W₁ W₂ _ _ h₁ h₂ => by simp [add_mul, star_add, h₁, h₂])
      (fun r W _ hW => by simp [hstar_smul, hW]) hZ
    obtain ⟨g, rfl⟩ := hW
    calc
      B ((T g : Aˣ) * X) Y
          = B ((T g : Aˣ) * X) ((T g : Aˣ) * ((T g⁻¹ : Aˣ) * Y)) := by
            rw [← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
              one_mul]
      _ = B X ((T g⁻¹ : Aˣ) * Y) := hB_leftG g X _
      _ = B X (star ((T g : Aˣ) : A) * Y) := by rw [hT_unitary g]
  have hB_right : ∀ Z X Y : A, B (X * Z) Y = B X (Y * star Z) := by
    intro Z X Y
    have hZ : Z ∈ Submodule.span ℝ (Set.range (fun g : G => ((T g : Aˣ) : A))) := by
      rw [hT_span]; trivial
    refine Submodule.span_induction (p := fun W _ => B (X * W) Y = B X (Y * star W))
      (fun W hW => ?_) (by simp)
      (fun W₁ W₂ _ _ h₁ h₂ => by simp [mul_add, star_add, h₁, h₂])
      (fun r W _ hW => by simp [hstar_smul, hW]) hZ
    obtain ⟨g, rfl⟩ := hW
    calc
      B (X * (T g : Aˣ)) Y
          = B (X * (T g : Aˣ)) ((Y * (T g⁻¹ : Aˣ)) * (T g : Aˣ)) := by
            rw [mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
              mul_one]
      _ = B X (Y * (T g⁻¹ : Aˣ)) := hB_rightG g X _
      _ = B X (Y * star ((T g : Aˣ) : A)) := by rw [hT_unitary g]
  exact sec4_tracial_form_block_product q hq D B hB_symm hB_psd hB_left hB_right

/-- **Section 4.3 Quaternion Anticommuting Units & Unital `⋆`-Inclusion (`TeX 2076–2088`):**
Given a unitary block representation `T_S : U →* Sˣ` whose restriction to `T ≤ U` acts via the
weights `λ, λ⁻¹` (`T_S(t') = (Re λ(t')) · 1 + (Im λ(t')) · T_S(t)` where `λ(t) = i`), together with
`c ∈ U` conjugating `t` to `t⁻¹` and satisfying `c² ∈ T` with `λ(c²) = -1`, `T_S(t)` and `T_S(c)`
are anticommuting skew-adjoint units of square `-1`. Invoking `sec4_quaternion_star_inclusion`
produces a unital `ℝ`-algebra `⋆`-homomorphism `ι : Quaternion ℝ →ₐ[ℝ] S` (injective whenever
`Nontrivial S`) extending `T_S|_T` via `T_S(t') = ι(λ(t'))`. -/
theorem sec4_block_quaternion_star_inclusion
    {U S : Type*} [Group U] [Ring S] [StarRing S] [Algebra ℝ S] [StarModule ℝ S]
    (T : Subgroup U) (T_S : U →* Sˣ)
    (hT_unitary : ∀ u : U, star ((T_S u : Sˣ) : S) = ((T_S u⁻¹ : Sˣ) : S))
    (lam : T →* ℂˣ) (t : T) (hlam_t : (lam t : ℂ) = Complex.I)
    (hT_weight : ∀ t' : T,
      ((T_S (t' : U) : Sˣ) : S) =
        (lam t' : ℂ).re • (1 : S) + (lam t' : ℂ).im • ((T_S (t : U) : Sˣ) : S))
    (c : U) (hconj : c * (t : U) * c⁻¹ = ((t⁻¹ : T) : U))
    (hc2_mem : c * c ∈ T) (hlam_c2 : (lam ⟨c * c, hc2_mem⟩ : ℂ) = -1) :
    ∃ ι : Quaternion ℝ →ₐ[ℝ] S,
      ι ⟨0, 1, 0, 0⟩ = ((T_S (t : U) : Sˣ) : S) ∧
      ι ⟨0, 0, 1, 0⟩ = ((T_S c : Sˣ) : S) ∧
      (∀ q : Quaternion ℝ, ι (star q) = star (ι q)) ∧
      (∀ t' : T, ((T_S (t' : U) : Sˣ) : S) = ι ⟨(lam t' : ℂ).re, (lam t' : ℂ).im, 0, 0⟩) ∧
      (Nontrivial S → Function.Injective ι) := by
  set I : S := ((T_S (t : U) : Sˣ) : S)
  set J : S := ((T_S c : Sˣ) : S)
  have hlam_t2 : (lam (t * t) : ℂ) = -1 := by
    rw [map_mul, Units.val_mul, hlam_t, Complex.I_mul_I]
  have hI : I * I = -1 := by
    have hmul : I * I = ((T_S ((t * t : T) : U) : Sˣ) : S) := by
      simp [I, Subgroup.coe_mul, map_mul]
    rw [hmul, hT_weight (t * t), hlam_t2]
    simp
  have hlam_tinv : (lam t⁻¹ : ℂ) = -Complex.I := by
    rw [map_inv, Units.val_inv_eq_inv_val, hlam_t, Complex.inv_I]
  have hI_star : star I = -I := by
    have hst : star I = ((T_S ((t⁻¹ : T) : U) : Sˣ) : S) := by
      simpa [I] using hT_unitary (t : U)
    rw [hst, hT_weight t⁻¹, hlam_tinv]
    simp [I]
  have hJ : J * J = -1 := by
    have hmul : J * J = ((T_S (⟨c * c, hc2_mem⟩ : T) : Sˣ) : S) := by
      simp [J, map_mul]
    rw [hmul, hT_weight ⟨c * c, hc2_mem⟩, hlam_c2]
    simp
  have hJ_star : star J = -J := by
    have hinv : ((T_S c⁻¹ : Sˣ) : S) = -J := by
      have h1 : ((T_S c⁻¹ : Sˣ) : S) * J = 1 := by
        rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      calc
        ((T_S c⁻¹ : Sˣ) : S) = ((T_S c⁻¹ : Sˣ) : S) * 1 := (mul_one _).symm
        _ = ((T_S c⁻¹ : Sˣ) : S) * (-(J * J)) := by rw [hJ, neg_neg]
        _ = -(((T_S c⁻¹ : Sˣ) : S) * J * J) := by simp [mul_assoc]
        _ = -J := by rw [h1, one_mul]
    rw [hT_unitary c, hinv]
  have hIJ : I * J = -(J * I) := by
    have h1 : J * I * ((T_S c⁻¹ : Sˣ) : S) = -I := by
      have hmap := congrArg (fun u : U => ((T_S u : Sˣ) : S)) hconj
      simp only [map_mul, Units.val_mul] at hmap
      have hti : ((T_S ((t⁻¹ : T) : U) : Sˣ) : S) = -I := by
        rw [← hI_star]
        simpa [I] using (hT_unitary (t : U)).symm
      rw [hmap, hti]
    have hcinv : ((T_S c⁻¹ : Sˣ) : S) * J = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    have h2 : J * I = -(I * J) := by
      calc
        J * I = (J * I) * 1 := (mul_one _).symm
        _ = (J * I) * (((T_S c⁻¹ : Sˣ) : S) * J) := by rw [hcinv]
        _ = (J * I * ((T_S c⁻¹ : Sˣ) : S)) * J := by simp [mul_assoc]
        _ = (-I) * J := by rw [h1]
        _ = -(I * J) := neg_mul I J
    rw [h2, neg_neg]
  obtain ⟨ι, hιI, hιJ, _, hιstar⟩ :=
    sec4_quaternion_star_inclusion I J hI hJ hIJ hI_star hJ_star
  refine ⟨ι, hιI, hιJ, hιstar, fun t' => ?_, fun hnt => ?_⟩
  · have hq : (⟨(lam t' : ℂ).re, (lam t' : ℂ).im, 0, 0⟩ : Quaternion ℝ) =
        algebraMap ℝ (Quaternion ℝ) (lam t' : ℂ).re +
        (lam t' : ℂ).im • (⟨0, 1, 0, 0⟩ : Quaternion ℝ) := by
      ext <;> simp
    rw [hq, map_add, AlgHom.commutes, map_smul, hιI, Algebra.algebraMap_eq_smul_one, hT_weight t']
  · have : Nontrivial S := hnt
    exact ι.toRingHom.injective

/-- On any matrix block `S = Matrix (Fin q) (Fin q) D` (`q > 0`, `D = ℝ`, `ℂ`, or `Quaternion ℝ`),
the normalized real trace of ANY unital `ℝ`-algebra `⋆`-homomorphism `ι : Quaternion ℝ →ₐ[ℝ] S`
equals the quaternion real part (`TeX 2084–2085`). -/
theorem sec4_quaternion_star_inclusion_normRealTrace {q : ℕ} (hq : 0 < q) {D : Type*}
    [Ring D] [StarRing D] [Algebra ℝ D] [HasRealPartStar D]
    (ι : Quaternion ℝ →ₐ[ℝ] Matrix (Fin q) (Fin q) D)
    (hι_star : ∀ x : Quaternion ℝ, ι (star x) = (ι x)ᴴ)
    (x : Quaternion ℝ) :
    matNormRealTrace (ι x) = x.re := by
  have hskew : ∀ u : Quaternion ℝ, star u = -u → matNormRealTrace (ι u) = 0 := by
    intro u hu
    apply matNormRealTrace_eq_zero_of_skew
    rw [← hι_star u, hu, map_neg]
  have hdecomp : x = algebraMap ℝ (Quaternion ℝ) x.re +
      x.imI • (⟨0, 1, 0, 0⟩ : Quaternion ℝ) +
      x.imJ • (⟨0, 0, 1, 0⟩ : Quaternion ℝ) +
      x.imK • (⟨0, 0, 0, 1⟩ : Quaternion ℝ) := by
    rcases x with ⟨a, b, c, d⟩
    ext <;> simp
  have hi_skew : star (⟨0, 1, 0, 0⟩ : Quaternion ℝ) = -⟨0, 1, 0, 0⟩ := by ext <;> simp
  have hj_skew : star (⟨0, 0, 1, 0⟩ : Quaternion ℝ) = -⟨0, 0, 1, 0⟩ := by ext <;> simp
  have hk_skew : star (⟨0, 0, 0, 1⟩ : Quaternion ℝ) = -⟨0, 0, 0, 1⟩ := by ext <;> simp
  conv_lhs => rw [hdecomp]
  rw [map_add, map_add, map_add, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    map_smul, map_smul, map_smul, matNormRealTrace_add, matNormRealTrace_add,
    matNormRealTrace_add, matNormRealTrace_smul, matNormRealTrace_smul,
    matNormRealTrace_smul, matNormRealTrace_smul, matNormRealTrace_one hq,
    hskew _ hi_skew, hskew _ hj_skew, hskew _ hk_skew]
  ring


end BSDArtinCMRM.Proofs
