-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Proofs.AnalyticBridgeExtra
public import BSDArtinCMRM.Proofs.BaseChangeInvariants
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.RingTheory.Flat.Equalizer

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators TensorProduct

/-! ### Proposition 6.4 Full Order-to-Hom Descent (`𝒪 → E → ℝ → ℂ → Hom_H(χ, V_{P,ν})`)

Proves the complete passage in frozen `manuscript.tex` L3889–3900 from the `𝒪`-linear relation
bound Eq. (6.6) and the Gram law Eq. (4.6) on an `H`-equivariant `E`-linear map
`L_E : (Fin r × H → E) →ₗ[E] W` to the `Hom_H(χ, V_{P,ν})` multiplicity lower bound directly in
pinned Mathlib `56a00585`:
1. Common nonzero rational-integer denominator clearing (`d ∈ ℤ \ {0}`) from any full-rank order
   `𝒪 ≤ E` (proved for the maximal order `𝒪_E`, any finite-index suborder `N · 𝒪_E ⊆ 𝒪`, and any
   subring containing a `ℚ`-basis of `E`) to `E`, cancelling `|τ(d)|² = d²` uniformly across all
   real embeddings `τ : E →+* ℝ`.
2. Exact real Gram law evaluation (`\eqref{sc:gram}`):
   `‖∑ i, ∑ a, (c i * x (i, a)) • ζ (i, a)‖² = ∑ i, c_i² ‖∑ a, χ(a) x (i, a)‖²`.
3. Flat base change (`Module.Flat.ker_lTensor_eq`) + real-embedding weak approximation
   (`NumberField.InfiniteAdeleRing.denseRange_algebraMap`) eliminating all non-visible real
   embeddings `τ ≠ ν` on the scalar-extended kernel.
4. Complexification (`h = 1` and real-character `χ` exact Pythagorean equality; `h ≥ 2`
   `2/h ≤ 1` absorption) and `V^χ ≃ₗ[ℂ] Hom_H(χ, V)` delivering
   `r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE)`.
5. Explicit real-character quadratic twist descent (`χ² = 1`) identifying
   `dim_E (W^χ)^H = homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (ofRealHom.comp ν) ρE)`. -/

/-- Every character `χ : H →* ℂˣ` of a finite group `H` is unitary (`‖χ a‖ = 1`). -/
lemma norm_char_eq_one {H : Type} [Group H] [Fintype H] (χ : H →* ℂˣ) (a : H) :
    ‖(χ a : ℂ)‖ = 1 := by
  have hpow : (χ a : ℂ) ^ Fintype.card H = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  have hnorm_pow : ‖(χ a : ℂ)‖ ^ Fintype.card H = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
  exact (pow_left_inj₀ (norm_nonneg (χ a : ℂ)) zero_le_one hpos.ne').mp (by simpa using hnorm_pow)

/-! `HasIntDenominators` is defined in `BSDArtinCMRM.Defs.CoreMath` so `PaperInterfaces.lean`
references it directly without any proof-module import cycle. -/

/-- Any subring `𝒪 ≤ E` containing a `ℚ`-basis of `E` satisfies `HasIntDenominators`. -/
theorem hasIntDenominators_of_rat_basis {E : Type} [Field E] [NumberField E]
    (𝒪 : Subring E) {ι : Type} [Fintype ι] (b : Module.Basis ι ℚ E)
    (hb : ∀ i : ι, b i ∈ 𝒪) :
    HasIntDenominators 𝒪 := by
  intro x
  let D : ℕ := ∏ i : ι, (b.repr x i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (b.repr x i).den_pos
  refine ⟨D, hDpos, ?_⟩
  have hx : x = ∑ i : ι, (b.repr x i) • b i := (b.sum_repr x).symm
  have hmul : (D : E) * x =
      ∑ i : ι, ((((D : ℚ) * (b.repr x i)).num : ℤ) : E) * b i := by
    conv_lhs => rw [hx]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdvd : (b.repr x i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨q, hq⟩ := hdvd
    have hden0 : ((b.repr x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (b.repr x i).den_nz
    have hmul_den : ((b.repr x i).den : ℚ) * (b.repr x i) = ((b.repr x i).num : ℚ) := by
      calc ((b.repr x i).den : ℚ) * (b.repr x i)
          = ((b.repr x i).den : ℚ) * (((b.repr x i).num : ℚ) / ((b.repr x i).den : ℚ)) := by
              congr 1; exact (Rat.num_div_den (b.repr x i)).symm
        _ = ((b.repr x i).num : ℚ) := mul_div_cancel₀ _ hden0
    have hq_rat : (D : ℚ) * (b.repr x i) = (((q : ℤ) * (b.repr x i).num : ℤ) : ℚ) := by
      rw [hq, Nat.cast_mul, mul_comm ((b.repr x i).den : ℚ) (q : ℚ), mul_assoc, hmul_den]
      push_cast; ring
    have hnum : ((D : ℚ) * (b.repr x i)).num = (q : ℤ) * (b.repr x i).num := by
      rw [hq_rat, Rat.num_intCast]
    rw [hnum, Algebra.smul_def, ← mul_assoc]
    congr 1
    have hcast : (D : E) * algebraMap ℚ E (b.repr x i) =
        algebraMap ℚ E ((D : ℚ) * (b.repr x i)) := by simp [map_mul]
    rw [hcast, hq_rat]; simp
  rw [hmul]
  exact Subring.sum_mem 𝒪 fun i _ => Subring.mul_mem 𝒪 (intCast_mem 𝒪 _) (hb i)

/-- The maximal order `𝒪_E = (integralClosure ℤ E).toSubring` satisfies `HasIntDenominators`. -/
theorem hasIntDenominators_ringOfIntegers (E : Type) [Field E] [NumberField E] :
    HasIntDenominators (integralClosure ℤ E).toSubring := by
  refine hasIntDenominators_of_rat_basis (integralClosure ℤ E).toSubring
    (NumberField.integralBasis E) fun i => ?_
  rw [NumberField.integralBasis_apply]
  exact (NumberField.RingOfIntegers.basis E i).2

/-- Any suborder `𝒪 ≤ E` containing `N · 𝒪_E` for some positive `N : ℕ` (in particular, any
finite-index suborder of `𝒪_E`) satisfies `HasIntDenominators`. -/
theorem hasIntDenominators_of_mul_ringOfIntegers {E : Type} [Field E] [NumberField E]
    (𝒪 : Subring E) (N : ℕ) (hN : 0 < N)
    (hsub : ∀ x : NumberField.RingOfIntegers E, (N : E) * (x : E) ∈ 𝒪) :
    HasIntDenominators 𝒪 := by
  intro x
  obtain ⟨d, hdpos, hdx⟩ := hasIntDenominators_ringOfIntegers E x
  refine ⟨N * d, Nat.mul_pos hN hdpos, ?_⟩
  have hmem : (N : E) * ((d : E) * x) ∈ 𝒪 := hsub ⟨(d : E) * x, hdx⟩
  simpa [Nat.cast_mul, mul_assoc] using hmem

/-- Common positive rational-integer denominator `d : ℕ` (`0 < d`) for a finite family in `E`. -/
lemma exists_common_int_denom {E : Type} [Field E] {𝒪 : Subring E}
    (h𝒪 : HasIntDenominators 𝒪) {ι : Type} [Fintype ι] (v : ι → E) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ι, (d : E) * v p ∈ 𝒪 := by
  classical
  choose f hfpos hfmem using fun p => h𝒪 (v p)
  refine ⟨∏ p : ι, f p, Finset.prod_pos fun p _ => hfpos p, fun p => ?_⟩
  rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ p), Nat.cast_mul, mul_assoc]
  exact Subring.mul_mem 𝒪 (natCast_mem 𝒪 _) (hfmem p)

/-- **Real-embedding weak approximation** for any number field `E`: the diagonal map
`e ↦ (τ ↦ τ e)` has dense range in `(E →+* ℝ) → ℝ`. -/
theorem denseRange_realEmbeddings (E : Type) [Field E] [NumberField E] :
    DenseRange (fun (e : E) (τ : E →+* ℝ) => τ e) := by
  classical
  let mkPl : (E →+* ℝ) → NumberField.InfinitePlace E :=
    fun τ => NumberField.InfinitePlace.mk (Complex.ofRealHom.comp τ)
  have hmk_emb : ∀ τ : E →+* ℝ,
      (mkPl τ).embedding = Complex.ofRealHom.comp τ ∨
      NumberField.ComplexEmbedding.conjugate (mkPl τ).embedding = Complex.ofRealHom.comp τ := by
    intro τ
    exact NumberField.InfinitePlace.mk_eq_iff.mp (NumberField.InfinitePlace.mk_embedding (mkPl τ))
  have hmk_val : ∀ (τ : E →+* ℝ) (x : E), (mkPl τ).embedding x = (τ x : ℂ) := by
    intro τ x
    rcases hmk_emb τ with h | h
    · exact RingHom.congr_fun h x
    · have hc : starRingEnd ℂ ((mkPl τ).embedding x) = (τ x : ℂ) := RingHom.congr_fun h x
      have hc2 := congrArg (starRingEnd ℂ) hc
      simpa using hc2
  have hreal : ∀ τ : E →+* ℝ, (mkPl τ).IsReal := by
    intro τ
    rw [NumberField.InfinitePlace.isReal_iff]
    refine NumberField.ComplexEmbedding.isReal_iff.mpr ?_
    ext x
    change starRingEnd ℂ ((mkPl τ).embedding x) = (mkPl τ).embedding x
    rw [hmk_val τ x]
    simp
  have hinj : Function.Injective mkPl := by
    intro τ₁ τ₂ heq
    rcases (NumberField.InfinitePlace.mk_eq_iff).mp heq with h | h
    · ext x
      exact Complex.ofReal_injective (RingHom.congr_fun h x)
    · ext x
      have hx : (τ₁ x : ℂ) = (τ₂ x : ℂ) := by simpa using RingHom.congr_fun h x
      exact Complex.ofReal_injective hx
  let Φ : NumberField.InfiniteAdeleRing E → ((E →+* ℝ) → ℝ) :=
    fun a τ => NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal (hreal τ) (a (mkPl τ))
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun τ => ?_
    have hiso := NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal (hreal τ)
    exact hiso.continuous.comp (continuous_apply (mkPl τ))
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    refine ⟨fun v => if h : ∃ τ : E →+* ℝ, mkPl τ = v then
        h.choose_spec ▸
          (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal (hreal h.choose)).symm
            (y h.choose)
      else 0, ?_⟩
    ext τ
    dsimp only [Φ]
    split_ifs with h
    · have hch : h.choose = τ := hinj h.choose_spec
      have hval :
          (h.choose_spec ▸
            (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal (hreal h.choose)).symm
              (y h.choose) : (mkPl τ).Completion) =
          (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal (hreal τ)).symm (y τ) := by
        generalize h.choose_spec = hs
        generalize h.choose = τ' at hs hch ⊢
        subst hch
        rfl
      rw [hval]
      exact (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal (hreal τ)).apply_symm_apply
        (y τ)
    · exact (h ⟨τ, rfl⟩).elim
  have hΦ_comp : ∀ (e : E) (τ : E →+* ℝ),
      Φ (algebraMap E (NumberField.InfiniteAdeleRing E) e) τ = τ e := by
    intro e τ
    dsimp only [Φ]
    have hval :
        NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal (hreal τ)
          (algebraMap E (NumberField.InfiniteAdeleRing E) e (mkPl τ)) =
        (mkPl τ).embedding_of_isReal (hreal τ) e := by
      simp
    have hreal_emb : (mkPl τ).embedding_of_isReal (hreal τ) e = τ e := by
      apply Complex.ofReal_injective
      have h1 := NumberField.InfinitePlace.embedding_of_isReal_apply (hreal τ) e
      rw [h1, hmk_val τ e]
    exact hval.trans hreal_emb
  have hcomp_eq : (fun (e : E) (τ : E →+* ℝ) => τ e) =
      Φ ∘ (algebraMap E (NumberField.InfiniteAdeleRing E)) := by
    ext e τ
    exact (hΦ_comp e τ).symm
  rw [hcomp_eq]
  exact hΦ_surj.denseRange.comp (NumberField.InfiniteAdeleRing.denseRange_algebraMap E) hΦ_cont

/-- Real-embedding weak approximation in `ε`-`δ` form: for any target `r : ℝ`, distinguished
`ν : E →+* ℝ`, and `ε > 0`, there exists `e : E` within `ε` of `r` at `ν` and within `ε` of `0`
at every other real embedding `τ ≠ ν`. -/
lemma exists_weak_approx_real {E : Type} [Field E] [NumberField E]
    (ν : E →+* ℝ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : E, |ν e - r| < ε ∧ ∀ τ : E →+* ℝ, τ ≠ ν → |τ e| < ε := by
  classical
  let target : (E →+* ℝ) → ℝ := fun τ => if τ = ν then r else 0
  have hopen : IsOpen { f : (E →+* ℝ) → ℝ | ∀ τ, |f τ - target τ| < ε } := by
    have heq : { f : (E →+* ℝ) → ℝ | ∀ τ, |f τ - target τ| < ε } =
        Set.pi Set.univ (fun τ => Metric.ball (target τ) ε) := by
      ext f
      simp [Metric.mem_ball, Real.dist_eq]
    rw [heq]
    exact isOpen_set_pi Set.finite_univ fun τ _ => Metric.isOpen_ball
  have hmem : target ∈ { f : (E →+* ℝ) → ℝ | ∀ τ, |f τ - target τ| < ε } := by
    intro τ
    simpa using hε
  obtain ⟨e, he⟩ := (denseRange_realEmbeddings E).exists_mem_open hopen ⟨target, hmem⟩
  refine ⟨e, ?_, fun τ hτ => ?_⟩
  · simpa [target] using he ν
  · simpa [target, hτ] using he τ

/-- **Gram law Eq. (4.6) exact norm evaluation** (`sc:gram`): in any real inner product space `𝒰`,
if `inner ℝ (ζ (i, a)) (ζ (j, b)) = δ_{ij} Re(χ (a⁻¹ * b))` for a character `χ : H →* ℂˣ` of a
finite group `H`, then for every real array `x : Fin r × H → ℝ` and weights `c : Fin r → ℝ`:
`‖∑ i, ∑ a, (c i * x (i, a)) • ζ (i, a)‖² = ∑ i, c_i² * ‖∑ a, χ(a) * x (i, a)‖²`. -/
theorem gram_law_norm_sq_eq {H 𝒰 : Type} [Group H] [Fintype H]
    [NormedAddCommGroup 𝒰] [InnerProductSpace ℝ 𝒰]
    (χ : H →* ℂˣ) {r : ℕ} (ζ : Fin r × H → 𝒰)
    (hgram : ∀ (i j : Fin r) (a b : H),
      inner ℝ (ζ (i, a)) (ζ (j, b)) = if i = j then ((χ (a⁻¹ * b) : ℂ)).re else 0)
    (c : Fin r → ℝ) (x : Fin r × H → ℝ) :
    ‖∑ i : Fin r, ∑ a : H, (c i * x (i, a)) • ζ (i, a)‖ ^ 2 =
      ∑ i : Fin r, (c i) ^ 2 * ‖∑ a : H, (χ a : ℂ) * (x (i, a) : ℂ)‖ ^ 2 := by
  classical
  have hunit : ∀ a : H, ‖(χ a : ℂ)‖ = 1 := norm_char_eq_one χ
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inner]
  have hrow : ∀ a : H,
      inner ℝ ((c i * x (i, a)) • ζ (i, a))
        (∑ j : Fin r, ∑ b : H, (c j * x (j, b)) • ζ (j, b)) =
      (c i) ^ 2 * ∑ b : H, x (i, a) * x (i, b) * ((χ (a⁻¹ * b) : ℂ)).re := by
    intro a
    rw [inner_sum]
    have hj : ∀ j : Fin r,
        inner ℝ ((c i * x (i, a)) • ζ (i, a)) (∑ b : H, (c j * x (j, b)) • ζ (j, b)) =
        if j = i then (c i) ^ 2 * ∑ b : H, x (i, a) * x (i, b) * ((χ (a⁻¹ * b) : ℂ)).re else 0 := by
      intro j
      rw [inner_sum]
      split_ifs with hji
      · subst j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [inner_smul_left, inner_smul_right, hgram i i a b]
        simp only [RCLike.conj_to_real, ite_true]
        ring
      · refine Finset.sum_eq_zero fun b _ => ?_
        rw [inner_smul_left, inner_smul_right, hgram i j a b]
        have hij : i ≠ j := Ne.symm hji
        simp [hij]
    simp_rw [hj]
    simp
  simp_rw [hrow, ← Finset.mul_sum]
  congr 1
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := by
    intro z
    rw [← Complex.normSq_eq_norm_sq]
    have hmul : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [hmul, Complex.ofReal_re]
  rw [hnorm_sq, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hconj_chi : starRingEnd ℂ (χ a : ℂ) = (χ a⁻¹ : ℂ) := by
    have hmul : (χ a : ℂ) * starRingEnd ℂ (χ a : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit a]
      simp
    have hinv : (χ a : ℂ) * (χ a⁻¹ : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    exact mul_left_cancel₀ (Units.ne_zero _) (hmul.trans hinv.symm)
  have hterm :
      starRingEnd ℂ ((χ a : ℂ) * (x (i, a) : ℂ)) * ((χ b : ℂ) * (x (i, b) : ℂ)) =
        ((x (i, a) * x (i, b) : ℝ) : ℂ) * (χ (a⁻¹ * b) : ℂ) := by
    rw [map_mul, hconj_chi, Complex.conj_ofReal, map_mul, Units.val_mul]
    push_cast
    ring
  rw [hterm, Complex.re_ofReal_mul]

/-- Exact Pythagorean identity for any real-valued character (`∀ a, (χ a : ℂ).im = 0`):
no factor-of-2 loss occurs on complexification `w = x + i y` for any group order `|H|`. -/
lemma real_char_pythagorean_block {H : Type} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (hreal : ∀ a : H, ((χ a : ℂ)).im = 0)
    (x y : H → ℝ) :
    ‖∑ a : H, (χ a : ℂ) * ((x a : ℂ) + (y a : ℂ) * Complex.I)‖ ^ 2 =
      ‖∑ a : H, (χ a : ℂ) * (x a : ℂ)‖ ^ 2 + ‖∑ a : H, (χ a : ℂ) * (y a : ℂ)‖ ^ 2 := by
  have hx_real : ∑ a : H, (χ a : ℂ) * (x a : ℂ) =
      ((∑ a : H, ((χ a : ℂ)).re * x a : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hχ : (χ a : ℂ) = (((χ a : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hreal a])
    calc (χ a : ℂ) * (x a : ℂ) = (((χ a : ℂ)).re : ℂ) * (x a : ℂ) := by rw [← hχ]
      _ = ((((χ a : ℂ)).re * x a : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
  have hy_real : ∑ a : H, (χ a : ℂ) * (y a : ℂ) =
      ((∑ a : H, ((χ a : ℂ)).re * y a : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hχ : (χ a : ℂ) = (((χ a : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hreal a])
    calc (χ a : ℂ) * (y a : ℂ) = (((χ a : ℂ)).re : ℂ) * (y a : ℂ) := by rw [← hχ]
      _ = ((((χ a : ℂ)).re * y a : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
  have hsum :
      ∑ a : H, (χ a : ℂ) * ((x a : ℂ) + (y a : ℂ) * Complex.I) =
      ((∑ a : H, ((χ a : ℂ)).re * x a : ℝ) : ℂ) +
      ((∑ a : H, ((χ a : ℂ)).re * y a : ℝ) : ℂ) * Complex.I := by
    rw [← hx_real, ← hy_real, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsum, hx_real, hy_real, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp [sq]

/-- Canonical `ℂ`-linear isomorphism `(oneDimFDRep χ ⟶ V) ≃ₗ[ℂ] V^χ`, giving
`homMultiplicity (oneDimFDRep χ) V = Module.finrank ℂ V^χ`. -/
theorem homMultiplicity_oneDimFDRep_eq_finrank_eigenspace {H : Type} [Group H]
    (χ : H →* ℂˣ) (V : FDRep ℂ H) :
    let Vχ : Submodule ℂ V :=
      { carrier := { x : V | ∀ g : H, V.ρ g x = (χ g : ℂ) • x }
        add_mem' := fun hx hy g => by rw [map_add, hx g, hy g, smul_add]
        zero_mem' := fun g => by rw [map_zero, smul_zero]
        smul_mem' := fun c x hx g => by rw [map_smul, hx g, smul_comm] }
    homMultiplicity (oneDimFDRep χ) V = Module.finrank ℂ Vχ := by
  intro Vχ
  let e : (oneDimFDRep χ ⟶ V) ≃ₗ[ℂ] Vχ :=
    { toFun := fun f =>
        ⟨fdrepHomLinear f (1 : ℂ), fun g => by
          have hc := fdrep_hom_comm f g (1 : ℂ)
          have hone : ((oneDimFDRep χ).ρ g) (1 : ℂ) = (χ g : ℂ) • (1 : ℂ) := by
            change ((χ g : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) 1 = (χ g : ℂ) • (1 : ℂ)
            simp
          have hlin : fdrepHomLinear f (((oneDimFDRep χ).ρ g) (1 : ℂ)) =
              (χ g : ℂ) • fdrepHomLinear f (1 : ℂ) := by
            rw [hone]
            exact (fdrepHomLinear f).map_smul (χ g : ℂ) (1 : ℂ)
          exact hc.symm.trans hlin⟩
      invFun := fun x =>
        mkFDRepHom (LinearMap.toSpanSingleton ℂ V x.1) fun g (c : ℂ) => by
          have hx := x.2 g
          change LinearMap.toSpanSingleton ℂ V x.1 ((χ g : ℂ) • c) =
            V.ρ g (LinearMap.toSpanSingleton ℂ V x.1 c)
          simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul, map_smul, hx, smul_smul,
            mul_comm]
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      left_inv := fun f => fdrepHom_ext fun (c : ℂ) => by
        change c • fdrepHomLinear f (1 : ℂ) = fdrepHomLinear f c
        rw [← (fdrepHomLinear f).map_smul c (1 : ℂ)]
        congr 1
        exact mul_one c
      right_inv := fun x => Subtype.ext (by
        change (1 : ℂ) • x.1 = x.1
        exact one_smul ℂ x.1) }
  exact e.finrank_eq

/-- Standard `H`-equivariant `E`-linear point map `L_E v = ∑ i, ∑ a, v (i, a) • ρE a (Q i)`
attached to `r` point generators `Q : Fin r → W` (`Q_{i,a} = a Q_{i,1}`). -/
def equivariantPointMap {E H W : Type} [Field E] [Group H] [Fintype H]
    [AddCommGroup W] [Module E W] (ρE : Representation E H W) {r : ℕ} (Q : Fin r → W) :
    (Fin r × H → E) →ₗ[E] W where
  toFun v := ∑ i : Fin r, ∑ a : H, v (i, a) • ρE a (Q i)
  map_add' u v := by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' s v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- `equivariantPointMap ρE Q` is `H`-equivariant:
`ρE g (L_E v) = L_E (fun p => v (p.1, g⁻¹ * p.2))`. -/
lemma equivariantPointMap_equiv {E H W : Type} [Field E] [Group H] [Fintype H]
    [AddCommGroup W] [Module E W] (ρE : Representation E H W) {r : ℕ} (Q : Fin r → W)
    (g : H) (v : Fin r × H → E) :
    ρE g (equivariantPointMap ρE Q v) =
      equivariantPointMap ρE Q (fun p => v (p.1, g⁻¹ * p.2)) := by
  dsimp only [equivariantPointMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => ?_
  simp [map_mul, Module.End.mul_apply]

/-- **Proposition 6.4 (Complete `E`-Kernel to `homMultiplicity` Deduction)** (`prop:rm-lower-bound`,
frozen `manuscript.tex` L3889–3899):
Let `E` be a number field, `ν : E →+* ℝ` a real embedding, `𝒪 ≤ E` a subring with rational-integer
denominators (`HasIntDenominators 𝒪`), `H` a finite group, `χ : H →* ℂˣ` a character, and
`ρE : Representation E H W` a finite-dimensional `E`-representation.
Given an `H`-equivariant `E`-linear map `L_E : (Fin r × H → E) →ₗ[E] W`, vectors
`ζ : Fin r × H → 𝒰` in a real inner product space `𝒰` satisfying the Gram law Eq. (4.6), and the
`𝒪`-linear relation bound Eq. (6.6) on `ker L_E ∩ 𝒪^{Fin r × H}` with `∀ i, M < (c i)²`, the
complexified representation `V_{P,ν} = W ⊗_{E,ν} ℂ` satisfies
`r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE)`. -/
theorem prop_lower_bound_ekernel_to_homMultiplicity
    {E H W 𝒰 : Type} [Field E] [NumberField E]
    [Group H] [Fintype H]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    [NormedAddCommGroup 𝒰] [InnerProductSpace ℝ 𝒰]
    (ρE : Representation E H W) (ν : E →+* ℝ) (χ : H →* ℂˣ)
    {r : ℕ} (L_E : (Fin r × H → E) →ₗ[E] W)
    (hequiv : ∀ (g : H) (v : Fin r × H → E),
      ρE g (L_E v) = L_E (fun p => v (p.1, g⁻¹ * p.2)))
    (𝒪 : Subring E) (h𝒪_clear : HasIntDenominators 𝒪)
    (ζ : Fin r × H → 𝒰)
    (hgram : ∀ (i j : Fin r) (a b : H),
      inner ℝ (ζ (i, a)) (ζ (j, b)) = if i = j then ((χ (a⁻¹ * b) : ℂ)).re else 0)
    (c : Fin r → ℝ) (M : ℝ) (hc : ∀ i, M < (c i) ^ 2)
    (hrel : ∀ v : Fin r × H → 𝒪, L_E (fun p => (v p : E)) = 0 →
      ‖∑ i : Fin r, ∑ a : H, (c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2 ≤
        M * ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2) :
    r ≤ homMultiplicity (oneDimFDRep χ)
      (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  classical
  have hunit : ∀ a : H, ‖(χ a : ℂ)‖ = 1 := norm_char_eq_one χ
  -- Step 1: Clear rational-integer denominators from 𝒪 to E and evaluate Gram law (4.6).
  have hrel_E : ∀ v : Fin r × H → E, L_E v = 0 →
      ∑ i : Fin r, (c i) ^ 2 * ‖∑ a : H, (χ a : ℂ) * (ν (v (i, a)) : ℂ)‖ ^ 2 ≤
        M * ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a))| ^ 2 := by
    intro v hv
    obtain ⟨d, hdpos, hdmem⟩ := exists_common_int_denom h𝒪_clear v
    let v𝒪 : Fin r × H → 𝒪 := fun p => ⟨(d : E) * v p, hdmem p⟩
    have hv𝒪 : L_E (fun p => (v𝒪 p : E)) = 0 := by
      have hdv : (fun p : Fin r × H => (v𝒪 p : E)) = (d : E) • v := by ext p; rfl
      rw [hdv, map_smul, hv, smul_zero]
    have hbound := hrel v𝒪 hv𝒪
    rw [gram_law_norm_sq_eq χ ζ hgram c (fun p => ν (v𝒪 p : E))] at hbound
    have hdsq_pos : 0 < (d : ℝ) ^ 2 := sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hdpos.ne')
    have hlhs :
        ∑ i : Fin r, (c i) ^ 2 * ‖∑ a : H, (χ a : ℂ) * (ν (v𝒪 (i, a) : E) : ℂ)‖ ^ 2 =
        (d : ℝ) ^ 2 * ∑ i : Fin r, (c i) ^ 2 * ‖∑ a : H, (χ a : ℂ) * (ν (v (i, a)) : ℂ)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsum :
          ∑ a : H, (χ a : ℂ) * (ν (v𝒪 (i, a) : E) : ℂ) =
          ((d : ℝ) : ℂ) * ∑ a : H, (χ a : ℂ) * (ν (v (i, a)) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [v𝒪, map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
      rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hrhs :
        ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v𝒪 (i, a) : E)| ^ 2 =
        (d : ℝ) ^ 2 * ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a))| ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [v𝒪, map_mul, map_natCast, abs_mul, mul_pow, sq_abs]
    rw [hlhs, hrhs] at hbound
    exact le_of_mul_le_mul_left (by linarith : (d : ℝ) ^ 2 * _ ≤ (d : ℝ) ^ 2 * _) hdsq_pos
  -- Step 2: Weak approximation on ℝ-linear combinations of ν(ker L_E), dropping τ ≠ ν terms.
  have hrel_R : ∀ (m : ℕ) (a : Fin m → ℝ) (v : Fin m → Fin r × H → E),
      (∀ k, L_E (v k) = 0) →
      let x : Fin r × H → ℝ := fun p => ∑ k : Fin m, a k * ν (v k p)
      ∑ i : Fin r, (c i) ^ 2 * ‖∑ h : H, (χ h : ℂ) * (x (i, h) : ℂ)‖ ^ 2 ≤
        M * ∑ i : Fin r, ∑ h : H, (x (i, h)) ^ 2 := by
    intro m a v hv
    dsimp only
    have hex : ∀ n : ℕ, ∃ e : Fin m → E,
        ∀ k : Fin m, |ν (e k) - a k| < 1 / ((n : ℝ) + 1) ∧
          ∀ τ : E →+* ℝ, τ ≠ ν → |τ (e k)| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      choose e he1 he2 using fun k => exists_weak_approx_real ν (a k) hpos
      exact ⟨e, fun k => ⟨he1 k, he2 k⟩⟩
    choose e he using hex
    let u : ℕ → Fin r × H → E := fun n p => ∑ k : Fin m, e n k * v k p
    have hu_ker : ∀ n : ℕ, L_E (u n) = 0 := by
      intro n
      have hu_eq : u n = ∑ k : Fin m, e n k • v k := by
        ext p; simp [u]
      rw [hu_eq, map_sum]
      exact Finset.sum_eq_zero fun k _ => by rw [map_smul, hv k, smul_zero]
    have hinv_tendsto :
        Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have he_nu : ∀ k : Fin m, Filter.Tendsto (fun n : ℕ => ν (e n k)) Filter.atTop (nhds (a k)) := by
      intro k
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hinv_tendsto) ε hε
      refine ⟨N, fun n hn => lt_trans (he n k).1 ?_⟩
      simpa [Real.dist_eq, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] using hN n hn
    have he_other : ∀ (k : Fin m) (τ : E →+* ℝ), τ ≠ ν →
        Filter.Tendsto (fun n : ℕ => τ (e n k)) Filter.atTop (nhds 0) := by
      intro k τ hτ
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hinv_tendsto) ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero]
      exact lt_trans ((he n k).2 τ hτ)
        (by simpa [Real.dist_eq, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] using hN n hn)
    have hu_nu : ∀ p : Fin r × H,
        Filter.Tendsto (fun n : ℕ => ν (u n p)) Filter.atTop
          (nhds (∑ k : Fin m, a k * ν (v k p))) := by
      intro p
      have heq : (fun n : ℕ => ν (u n p)) = fun n => ∑ k : Fin m, ν (e n k) * ν (v k p) := by
        ext n; simp [u, map_sum, map_mul]
      rw [heq]
      exact tendsto_finsetSum Finset.univ fun k _ => (he_nu k).mul tendsto_const_nhds
    have hu_other : ∀ (p : Fin r × H) (τ : E →+* ℝ), τ ≠ ν →
        Filter.Tendsto (fun n : ℕ => τ (u n p)) Filter.atTop (nhds 0) := by
      intro p τ hτ
      have heq : (fun n : ℕ => τ (u n p)) = fun n => ∑ k : Fin m, τ (e n k) * τ (v k p) := by
        ext n; simp [u, map_sum, map_mul]
      rw [heq]
      have hzero : (0 : ℝ) = ∑ _k : Fin m, (0 : ℝ) * τ (v _k p) := by simp
      rw [hzero]
      exact tendsto_finsetSum Finset.univ fun k _ => (he_other k τ hτ).mul tendsto_const_nhds
    have hlhs_tendsto :
        Filter.Tendsto
          (fun n : ℕ => ∑ i : Fin r, (c i) ^ 2 * ‖∑ h : H, (χ h : ℂ) * (ν (u n (i, h)) : ℂ)‖ ^ 2)
          Filter.atTop
          (nhds (∑ i : Fin r, (c i) ^ 2 *
            ‖∑ h : H, (χ h : ℂ) * ((∑ k : Fin m, a k * ν (v k (i, h)) : ℝ) : ℂ)‖ ^ 2)) := by
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      refine tendsto_const_nhds.mul ?_
      refine (Filter.Tendsto.norm ?_).pow 2
      refine tendsto_finsetSum Finset.univ fun h _ => ?_
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hu_nu (i, h)))
    have hrhs_tendsto :
        Filter.Tendsto
          (fun n : ℕ => M * ∑ i : Fin r, ∑ h : H, ∑ τ : E →+* ℝ, |τ (u n (i, h))| ^ 2)
          Filter.atTop
          (nhds (M * ∑ i : Fin r, ∑ h : H, (∑ k : Fin m, a k * ν (v k (i, h))) ^ 2)) := by
      refine tendsto_const_nhds.mul ?_
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      refine tendsto_finsetSum Finset.univ fun h _ => ?_
      have hlim_sum :
          (∑ k : Fin m, a k * ν (v k (i, h))) ^ 2 =
          ∑ τ : E →+* ℝ, if τ = ν then (∑ k : Fin m, a k * ν (v k (i, h))) ^ 2 else 0 := by
        simp
      rw [hlim_sum]
      refine tendsto_finsetSum Finset.univ fun τ _ => ?_
      split_ifs with hτ
      · subst τ
        have habs : (fun n : ℕ => |ν (u n (i, h))| ^ 2) = fun n => (ν (u n (i, h))) ^ 2 := by
          ext n; exact sq_abs _
        rw [habs]
        exact (hu_nu (i, h)).pow 2
      · have habs : (fun n : ℕ => |τ (u n (i, h))| ^ 2) = fun n => (τ (u n (i, h))) ^ 2 := by
          ext n; exact sq_abs _
        rw [habs]
        simpa using (hu_other (i, h) τ hτ).pow 2
    exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto
      (Filter.Eventually.of_forall fun n => hrel_E (u n) (hu_ker n))
  -- Step 3: Base change L_E to L_C : (Fin r × H → ℂ) →ₗ[ℂ] (ℂ ⊗[E] W) via tensorPi / tensorPiInv.
  let _ : Algebra E ℂ := (Complex.ofRealHom.comp ν).toAlgebra
  let V : FDRep ℂ H := baseChangeFDRep (Complex.ofRealHom.comp ν) ρE
  let tensorPi : ℂ ⊗[E] (Fin r × H → E) →ₗ[ℂ] (Fin r × H → ℂ) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c =>
          { toFun := fun v p => c * (ν (v p) : ℂ)
            map_add' := fun u v => by ext p; simp [mul_add]
            map_smul' := fun e v => by
              ext p
              change c * (ν (e * v p) : ℂ) = (ν e : ℂ) * (c * (ν (v p) : ℂ))
              simp only [map_mul, Complex.ofReal_mul]
              ring }
        map_add' := fun c₁ c₂ => by ext v p; simp [add_mul]
        map_smul' := fun s c => by ext v p; simp [mul_assoc] }
  let tensorPiInv : (Fin r × H → ℂ) →ₗ[ℂ] ℂ ⊗[E] (Fin r × H → E) :=
    { toFun := fun w => ∑ p : Fin r × H, w p ⊗ₜ[E] Pi.single p (1 : E)
      map_add' := fun u w => by
        simp_rw [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun s w => by
        simp_rw [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, TensorProduct.smul_tmul']
        rfl }
  have htensorPi_right : ∀ w : Fin r × H → ℂ, tensorPi (tensorPiInv w) = w := by
    intro w
    ext q
    simp only [tensorPiInv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply]
    have hpt : ∀ p : Fin r × H,
        tensorPi (w p ⊗ₜ[E] (Pi.single p (1 : E) : Fin r × H → E)) q =
          if q = p then w p else 0 := by
      intro p
      change w p * (ν ((Pi.single p (1 : E) : Fin r × H → E) q) : ℂ) = if q = p then w p else 0
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]
    simp_rw [hpt]
    simp
  let L_C : (Fin r × H → ℂ) →ₗ[ℂ] TensorProduct E ℂ W :=
    (TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ L_E).comp tensorPiInv
  have hL_C_equiv : ∀ (g : H) (w : Fin r × H → ℂ),
      (baseChangeRepAlg ρE) g (L_C w) = L_C (fun p => w (p.1, g⁻¹ * p.2)) := by
    intro g w
    dsimp only [L_C, LinearMap.comp_apply, tensorPiInv, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [map_sum]
    have hact : ∀ p : Fin r × H,
        (baseChangeRepAlg ρE) g
          ((TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ L_E)
            (w p ⊗ₜ[E] (Pi.single p (1 : E) : Fin r × H → E))) =
        (TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ L_E)
          (w p ⊗ₜ[E] (Pi.single (p.1, g * p.2) (1 : E) : Fin r × H → E)) := by
      intro p
      change LinearMap.baseChange ℂ (ρE g) (w p ⊗ₜ[E] L_E (Pi.single p (1 : E))) =
        w p ⊗ₜ[E] L_E (Pi.single (p.1, g * p.2) (1 : E))
      rw [LinearMap.baseChange_tmul, hequiv g]
      congr 2
      ext q
      by_cases hq : q = (p.1, g * p.2)
      · subst hq; simp
      · have hne : (q.1, g⁻¹ * q.2) ≠ p := by
          intro heq
          apply hq
          rcases q with ⟨qi, qa⟩
          rcases p with ⟨pi, pa⟩
          simp only [Prod.mk.injEq] at heq ⊢
          exact ⟨heq.1, by rw [← heq.2, mul_inv_cancel_left]⟩
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hq]
    simp_rw [hact]
    refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl (Fin r)) (Equiv.mulLeft g)) _ _
      fun p => by simp; rfl
  -- Step 4: Any w ∈ ker L_C lies in tensorPi (range (lTensor (ker L_E).subtype)) by flatness.
  have hrel_C : ∀ w : Fin r × H → ℂ, L_C w = 0 →
      ∑ i : Fin r, (c i) ^ 2 * (‖∑ a : H, (χ a : ℂ) * w (i, a)‖ ^ 2 / (Fintype.card H : ℝ)) ≤
        M * ∑ i : Fin r, ∑ a : H, ‖w (i, a)‖ ^ 2 := by
    intro w hw
    have hz_ker : tensorPiInv w ∈
        LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ L_E) := by
      rw [LinearMap.mem_ker]
      exact hw
    rw [Module.Flat.ker_lTensor_eq ℂ ℂ L_E] at hz_ker
    obtain ⟨t, ht⟩ := hz_ker
    have hw_eq : w =
        tensorPi ((TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ (LinearMap.ker L_E).subtype) t) := by
      rw [ht, htensorPi_right]
    have hex_decomp : ∀ t' : ℂ ⊗[E] LinearMap.ker L_E,
        ∃ (m : ℕ) (z : Fin m → ℂ) (b : Fin m → LinearMap.ker L_E),
          t' = ∑ k : Fin m, z k ⊗ₜ[E] b k := by
      intro t'
      induction t' using TensorProduct.inductionOn with
      | tmul c b => exact ⟨1, fun _ => c, fun _ => b, by simp⟩
      | add x y hx hy =>
        obtain ⟨m₁, z₁, b₁, rfl⟩ := hx
        obtain ⟨m₂, z₂, b₂, rfl⟩ := hy
        refine ⟨m₁ + m₂, Fin.append z₁ z₂, Fin.append b₁ b₂, ?_⟩
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => by simp [Fin.append_left]
        · refine Finset.sum_congr rfl fun k _ => by simp [Fin.append_right]
    obtain ⟨m, z, b, ht_eq⟩ := hex_decomp t
    have hw_re_im : ∀ p : Fin r × H,
        (w p).re = (∑ k : Fin m, (z k).re * ν ((b k).1 p)) ∧
        (w p).im = (∑ k : Fin m, (z k).im * ν ((b k).1 p)) := by
      intro p
      have hwp : w p = ∑ k : Fin m, z k * (ν ((b k).1 p) : ℂ) := by
        rw [hw_eq, ht_eq, map_sum, map_sum]
        change (∑ k : Fin m,
          tensorPi ((TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ (LinearMap.ker L_E).subtype)
            (z k ⊗ₜ[E] b k))) p = _
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => rfl
      rw [hwp, Complex.re_sum, Complex.im_sum]
      constructor
      · refine Finset.sum_congr rfl fun k _ => by simp
      · refine Finset.sum_congr rfl fun k _ => by simp
    let x : Fin r × H → ℝ := fun p => ∑ k : Fin m, (z k).re * ν ((b k).1 p)
    let y : Fin r × H → ℝ := fun p => ∑ k : Fin m, (z k).im * ν ((b k).1 p)
    have hw_split : ∀ p : Fin r × H, w p = (x p : ℂ) + (y p : ℂ) * Complex.I := by
      intro p
      apply Complex.ext
      · simp [(hw_re_im p).1, x, y]
      · simp [(hw_re_im p).2, x, y]
    have hx_bound := hrel_R m (fun k => (z k).re) (fun k => (b k).1) (fun k => (b k).2)
    have hy_bound := hrel_R m (fun k => (z k).im) (fun k => (b k).1) (fun k => (b k).2)
    have hnorm_w : ∀ p : Fin r × H, ‖w p‖ ^ 2 = (x p) ^ 2 + (y p) ^ 2 := by
      intro p
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, (hw_re_im p).1, (hw_re_im p).2]
      dsimp only [x, y]
      ring
    by_cases hM : 0 ≤ M
    · have hcard_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
      by_cases hcard1 : Fintype.card H = 1
      · have hsub : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
        have hrealχ : ∀ a : H, ((χ a : ℂ)).im = 0 := by
          intro a
          rw [Subsingleton.elim a 1, map_one, Units.val_one, Complex.one_im]
        have hlhs_eq :
            ∑ i : Fin r, (c i) ^ 2 * (‖∑ a : H, (χ a : ℂ) * w (i, a)‖ ^ 2 / (Fintype.card H : ℝ)) =
            (∑ i : Fin r, (c i) ^ 2 * ‖∑ a : H, (χ a : ℂ) * (x (i, a) : ℂ)‖ ^ 2) +
            (∑ i : Fin r, (c i) ^ 2 * ‖∑ a : H, (χ a : ℂ) * (y (i, a) : ℂ)‖ ^ 2) := by
          rw [hcard1, Nat.cast_one, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [div_one, ← mul_add]
          congr 1
          have hpyth := real_char_pythagorean_block χ hrealχ (fun a => x (i, a)) (fun a => y (i, a))
          simpa [hw_split] using hpyth
        rw [hlhs_eq]
        have hrhs_eq :
            M * ∑ i : Fin r, ∑ a : H, ‖w (i, a)‖ ^ 2 =
            M * (∑ i : Fin r, ∑ a : H, (x (i, a)) ^ 2) +
            M * (∑ i : Fin r, ∑ a : H, (y (i, a)) ^ 2) := by
          simp_rw [hnorm_w, Finset.sum_add_distrib, mul_add]
        rw [hrhs_eq]
        linarith
      · have hcard_ge2 : (2 : ℝ) ≤ (Fintype.card H : ℝ) := by
          have : 2 ≤ Fintype.card H := by omega
          exact_mod_cast this
        have hcard_posR : (0 : ℝ) < (Fintype.card H : ℝ) := by positivity
        have hblock : ∀ i : Fin r,
            ‖∑ a : H, (χ a : ℂ) * w (i, a)‖ ^ 2 ≤
            2 * (‖∑ a : H, (χ a : ℂ) * (x (i, a) : ℂ)‖ ^ 2 +
              ‖∑ a : H, (χ a : ℂ) * (y (i, a) : ℂ)‖ ^ 2) := by
          intro i
          have hdecomp : ∑ a : H, (χ a : ℂ) * w (i, a) =
              (∑ a : H, (χ a : ℂ) * (x (i, a) : ℂ)) +
              Complex.I * (∑ a : H, (χ a : ℂ) * (y (i, a) : ℂ)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ => by rw [hw_split (i, a)]; ring
          rw [hdecomp]
          set u₁ : ℂ := ∑ a : H, (χ a : ℂ) * (x (i, a) : ℂ)
          set u₂ : ℂ := ∑ a : H, (χ a : ℂ) * (y (i, a) : ℂ)
          have htri : ‖u₁ + Complex.I * u₂‖ ≤ ‖u₁‖ + ‖u₂‖ := by
            simpa [norm_mul, Complex.norm_I] using norm_add_le u₁ (Complex.I * u₂)
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖u₁‖ - ‖u₂‖)]
        have hsum_le :
            ∑ i : Fin r, (c i) ^ 2 * (‖∑ a : H, (χ a : ℂ) * w (i, a)‖ ^ 2 / (Fintype.card H : ℝ)) ≤
            (2 / (Fintype.card H : ℝ)) *
              ((∑ i : Fin r, (c i) ^ 2 * ‖∑ a : H, (χ a : ℂ) * (x (i, a) : ℂ)‖ ^ 2) +
               (∑ i : Fin r, (c i) ^ 2 * ‖∑ a : H, (χ a : ℂ) * (y (i, a) : ℂ)‖ ^ 2)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := div_le_div_of_nonneg_right (hblock i) hcard_posR.le
          have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (c i))
          linarith [show (c i) ^ 2 * (2 * (‖∑ a : H, (χ a : ℂ) * (x (i, a) : ℂ)‖ ^ 2 +
              ‖∑ a : H, (χ a : ℂ) * (y (i, a) : ℂ)‖ ^ 2) / (Fintype.card H : ℝ)) =
            (2 / (Fintype.card H : ℝ)) * ((c i) ^ 2 * ‖∑ a : H, (χ a : ℂ) * (x (i, a) : ℂ)‖ ^ 2 +
              (c i) ^ 2 * ‖∑ a : H, (χ a : ℂ) * (y (i, a) : ℂ)‖ ^ 2) by ring]
        have hrhs_eq : ∑ i : Fin r, ∑ a : H, ‖w (i, a)‖ ^ 2 =
            (∑ i : Fin r, ∑ a : H, (x (i, a)) ^ 2) + (∑ i : Fin r, ∑ a : H, (y (i, a)) ^ 2) := by
          simp_rw [hnorm_w, Finset.sum_add_distrib]
        have hrhs_nn : 0 ≤ M * ∑ i : Fin r, ∑ a : H, ‖w (i, a)‖ ^ 2 :=
          mul_nonneg hM (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _)
        calc ∑ i : Fin r, (c i) ^ 2 * (‖∑ a : H, (χ a : ℂ) * w (i, a)‖ ^ 2 / (Fintype.card H : ℝ))
            ≤ (2 / (Fintype.card H : ℝ)) * (M * ∑ i : Fin r, ∑ a : H, ‖w (i, a)‖ ^ 2) :=
              le_trans hsum_le (mul_le_mul_of_nonneg_left (by rw [hrhs_eq, mul_add]; linarith) (by positivity))
          _ ≤ 1 * (M * ∑ i : Fin r, ∑ a : H, ‖w (i, a)‖ ^ 2) :=
              mul_le_mul_of_nonneg_right ((div_le_one hcard_posR).mpr hcard_ge2) hrhs_nn
          _ = M * ∑ i : Fin r, ∑ a : H, ‖w (i, a)‖ ^ 2 := one_mul _
    · have hM_neg : M < 0 := lt_of_not_ge hM
      have hsum_zero : ∀ f : Fin r × H → ℝ,
          0 ≤ ∑ i : Fin r, (c i) ^ 2 * ‖∑ a : H, (χ a : ℂ) * (f (i, a) : ℂ)‖ ^ 2 →
          ∑ i : Fin r, (c i) ^ 2 * ‖∑ a : H, (χ a : ℂ) * (f (i, a) : ℂ)‖ ^ 2 ≤
            M * ∑ i : Fin r, ∑ a : H, (f (i, a)) ^ 2 →
          ∀ p : Fin r × H, f p = 0 := by
        intro f hnn hle ⟨i, a⟩
        have hsq_nn : 0 ≤ ∑ j : Fin r, ∑ b : H, (f (j, b)) ^ 2 :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ => sq_nonneg _
        have h0 : ∑ j : Fin r, ∑ b : H, (f (j, b)) ^ 2 = 0 := by nlinarith
        have hi : ∑ b : H, (f (i, b)) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            Finset.sum_nonneg fun b _ => sq_nonneg _).mp h0 i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          sq_nonneg _).mp hi a (Finset.mem_univ a))
      have hxz := hsum_zero x (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hx_bound
      have hyz := hsum_zero y (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hy_bound
      have hw_zero : ∀ p : Fin r × H, w p = 0 := fun p => by rw [hw_split p, hxz p, hyz p]; simp
      simp [hw_zero]
  -- Step 5: Invoke prop_lower_bound_subspace_dim and identify V^χ with Hom_H(χ, V).
  rw [homMultiplicity_oneDimFDRep_eq_finrank_eigenspace χ V]
  exact prop_lower_bound_subspace_dim (baseChangeRepAlg ρE) χ hunit L_C hL_C_equiv c M hc hrel_C

/-- **Proposition 6.4 Real-Character Quadratic Twist Descent** (`manuscript.tex` L3898–3900):
For any quadratic character `χ : H →* ℂˣ` (`∀ h, χ h ^ 2 = 1`, lifted to `χE : H →* Eˣ` with
`∀ h, (ν (χE h : E) : ℂ) = χ h`), the `E`-dimension of the `H`-invariants of the quadratic-twist
representation `ρE_twist h = (χE h : E) • ρE h` equals
`homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE)`. -/
theorem prop_real_char_quadratic_twist_descent
    {E H W : Type} [Field E] [Group H]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (ν : E →+* ℝ) (ρE : Representation E H W)
    (χ : H →* ℂˣ) (χE : H →* Eˣ)
    (hχE : ∀ h : H, (ν (χE h : E) : ℂ) = (χ h : ℂ))
    (hquad : ∀ h : H, (χ h : ℂ) ^ 2 = 1) :
    let ρE_twist : Representation E H W :=
      { toFun := fun h => (χE h : E) • ρE h
        map_one' := by ext w; simp
        map_mul' := fun g h => by
          ext w
          simp only [LinearMap.smul_apply, Module.End.mul_apply, map_mul, Units.val_mul,
            map_smul, smul_smul, mul_comm] }
    Module.finrank E (Representation.invariants ρE_twist) =
      homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  intro ρE_twist
  let _ : Algebra E ℂ := (Complex.ofRealHom.comp ν).toAlgebra
  let V : FDRep ℂ H := baseChangeFDRep (Complex.ofRealHom.comp ν) ρE
  let V_twist : FDRep ℂ H := baseChangeFDRep (Complex.ofRealHom.comp ν) ρE_twist
  rw [homMultiplicity_oneDimFDRep_eq_finrank_eigenspace χ V]
  have hinv_base :
      Module.finrank E (Representation.invariants ρE_twist) =
        Module.finrank ℂ (Representation.invariants V_twist.ρ) :=
    (finrank_invariants_baseChange (Complex.ofRealHom.comp ν) ρE_twist).symm
  rw [hinv_base]
  have hact : ∀ (g : H) (y : TensorProduct E ℂ W),
      LinearMap.baseChange ℂ (ρE_twist g) y = (χ g : ℂ) • LinearMap.baseChange ℂ (ρE g) y := by
    intro g y
    induction y using TensorProduct.inductionOn with
    | tmul c w =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      change c ⊗ₜ[E] ((χE g : E) • ρE g w) = (χ g : ℂ) • (c ⊗ₜ[E] ρE g w)
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def]
      congr 1
      change (ν (χE g : E) : ℂ) * c = (χ g : ℂ) * c
      rw [hχE g]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂]
  let Vχ : Submodule ℂ V :=
    { carrier := { x : V | ∀ g : H, V.ρ g x = (χ g : ℂ) • x }
      add_mem' := fun hx hy g => by rw [map_add, hx g, hy g, smul_add]
      zero_mem' := fun g => by rw [map_zero, smul_zero]
      smul_mem' := fun c x hx g => by rw [map_smul, hx g, smul_comm] }
  let eqv : Representation.invariants V_twist.ρ ≃ₗ[ℂ] Vχ :=
    { toFun := fun x =>
        ⟨(x.1 : TensorProduct E ℂ W), fun g => by
          let y : TensorProduct E ℂ W := x.1
          have hg : LinearMap.baseChange ℂ (ρE_twist g) y = y := x.2 g
          rw [hact g y] at hg
          have hmul : (χ g : ℂ) • ((χ g : ℂ) • LinearMap.baseChange ℂ (ρE g) y) = (χ g : ℂ) • y :=
            congrArg ((χ g : ℂ) • ·) hg
          rw [smul_smul, ← sq, hquad g, one_smul] at hmul
          exact hmul⟩
      invFun := fun x =>
        ⟨(x.1 : TensorProduct E ℂ W), fun g => by
          let y : TensorProduct E ℂ W := x.1
          have hg : LinearMap.baseChange ℂ (ρE g) y = (χ g : ℂ) • y := x.2 g
          change LinearMap.baseChange ℂ (ρE_twist g) y = y
          rw [hact g y, hg, smul_smul, ← sq, hquad g, one_smul]⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact eqv.finrank_eq

/-- **Proposition 6.4 Field-Case Quadratic Twist Application** (`manuscript.tex` L3898–3900):
Given `r` marks via `L_twist : (Fin r → E) →ₗ[E] (ρE_twist).invariants`, orthonormal `ζ : Fin r → 𝒰`,
and the field-case `𝒪`-linear relation bound on `ker L_twist ∩ 𝒪^{Fin r}` (`∀ i, M < (c i)²`),
deduces `r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE)`. -/
theorem prop_lower_bound_real_char_via_twist_descent
    {E H W 𝒰 : Type} [Field E] [NumberField E] [Group H]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    [NormedAddCommGroup 𝒰] [InnerProductSpace ℝ 𝒰]
    (ρE : Representation E H W) (ν : E →+* ℝ) (χ : H →* ℂˣ) (χE : H →* Eˣ)
    (hχE : ∀ h : H, (ν (χE h : E) : ℂ) = (χ h : ℂ)) (hquad : ∀ h : H, (χ h : ℂ) ^ 2 = 1)
    {r : ℕ}
    (L_twist : (Fin r → E) →ₗ[E]
      Representation.invariants
        ({ toFun := fun h => (χE h : E) • ρE h
           map_one' := by ext w; simp
           map_mul' := fun g h => by
             ext w; simp only [LinearMap.smul_apply, Module.End.mul_apply, map_mul,
               Units.val_mul, map_smul, smul_smul, mul_comm] } : Representation E H W))
    (𝒪 : Subring E) (h𝒪_clear : HasIntDenominators 𝒪)
    (ζ : Fin r → 𝒰) (hgram : ∀ i j : Fin r, inner ℝ (ζ i) (ζ j) = if i = j then 1 else 0)
    (c : Fin r → ℝ) (M : ℝ) (hc : ∀ i, M < (c i) ^ 2)
    (hrel : ∀ v : Fin r → 𝒪, L_twist (fun i => (v i : E)) = 0 →
      ‖∑ i : Fin r, (c i * ν (v i : E)) • ζ i‖ ^ 2 ≤
        M * ∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i : E)| ^ 2) :
    r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  let ρE_twist : Representation E H W :=
    { toFun := fun h => (χE h : E) • ρE h
      map_one' := by ext w; simp
      map_mul' := fun g h => by
        ext w; simp only [LinearMap.smul_apply, Module.End.mul_apply, map_mul, Units.val_mul,
          map_smul, smul_smul, mul_comm] }
  let W_inv := Representation.invariants ρE_twist
  let ρ_triv : Representation E Unit W_inv := Representation.trivial E Unit W_inv
  let L_E : (Fin r × Unit → E) →ₗ[E] W_inv :=
    { toFun := fun v => L_twist (fun i => v (i, ()))
      map_add' := fun _ _ => L_twist.map_add _ _
      map_smul' := fun s _ => L_twist.map_smul s _ }
  have hbound := prop_lower_bound_ekernel_to_homMultiplicity ρ_triv ν (1 : Unit →* ℂˣ)
    L_E (fun _ _ => rfl) 𝒪 h𝒪_clear (fun p => ζ p.1)
    (fun i j _ _ => by simpa using hgram i j) c M hc
    (fun v hv => by simpa using hrel (fun i => v (i, ())) hv)
  have hdim_triv :
      homMultiplicity (oneDimFDRep (1 : Unit →* ℂˣ))
        (baseChangeFDRep (Complex.ofRealHom.comp ν) ρ_triv) = Module.finrank E W_inv := by
    rw [homMultiplicity_oneDimFDRep_eq_finrank_eigenspace (1 : Unit →* ℂˣ)
      (baseChangeFDRep (Complex.ofRealHom.comp ν) ρ_triv)]
    have htop :
        ({ carrier := { x : baseChangeFDRep (Complex.ofRealHom.comp ν) ρ_triv |
              ∀ g : Unit, (baseChangeFDRep (Complex.ofRealHom.comp ν) ρ_triv).ρ g x =
                (((1 : Unit →* ℂˣ) g : ℂ)) • x }
           add_mem' := fun hx hy g => by rw [map_add, hx g, hy g, smul_add]
           zero_mem' := fun g => by rw [map_zero, smul_zero]
           smul_mem' := fun c x hx g => by rw [map_smul, hx g, smul_comm] } :
          Submodule ℂ (baseChangeFDRep (Complex.ofRealHom.comp ν) ρ_triv)) = ⊤ := by
      rw [eq_top_iff]
      intro x _ _
      let _ : Algebra E ℂ := (Complex.ofRealHom.comp ν).toAlgebra
      let y : TensorProduct E ℂ W_inv := x
      change LinearMap.baseChange ℂ (LinearMap.id : W_inv →ₗ[E] W_inv) y = (1 : ℂ) • y
      rw [LinearMap.baseChange_id, LinearMap.id_apply, one_smul]
    rw [htop, finrank_top, finrank_baseChangeFDRep]
  rw [hdim_triv, prop_real_char_quadratic_twist_descent ν ρE χ χE hχE hquad] at hbound
  exact hbound

/-- **Proposition 6.4 Real-Character `r`-Mark Branch** (`manuscript.tex` L3741–3745, L3898–3900):
For any real/quadratic character `χ : H →* ℂˣ` (`∀ h, (χ h : ℂ) = 1 ∨ (χ h : ℂ) = -1`), given
an `r`-mark `E`-linear map `L_E : (Fin r → E) →ₗ[E] W` landing in the `E`-rational `χ`-eigenspace
(`(χ g = 1 → ρE g (L_E w) = L_E w) ∧ (χ g = -1 → ρE g (L_E w) = -L_E w)`), orthonormal vectors
`ζ : Fin r → 𝒰`, and the field-case `𝒪`-linear relation bound on `ker L_E ∩ 𝒪^{Fin r}` with
`∀ i, M < (c i)²`, we deduce
`r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE)`. -/
theorem prop_lower_bound_real_char_rmark
    {E H W 𝒰 : Type} [Field E] [NumberField E] [Group H]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    [NormedAddCommGroup 𝒰] [InnerProductSpace ℝ 𝒰]
    (ρE : Representation E H W) (ν : E →+* ℝ) (χ : H →* ℂˣ)
    (hreal : ∀ h : H, (χ h : ℂ) = 1 ∨ (χ h : ℂ) = -1)
    {r : ℕ} (L_E : (Fin r → E) →ₗ[E] W)
    (heigen : ∀ (g : H) (w : Fin r → E),
      ((χ g : ℂ) = 1 → ρE g (L_E w) = L_E w) ∧
      ((χ g : ℂ) = -1 → ρE g (L_E w) = -L_E w))
    (𝒪 : Subring E) (h𝒪_clear : HasIntDenominators 𝒪)
    (ζ : Fin r → 𝒰)
    (hgram : ∀ i j : Fin r, inner ℝ (ζ i) (ζ j) = if i = j then 1 else 0)
    (c : Fin r → ℝ) (M : ℝ) (hc : ∀ i, M < (c i) ^ 2)
    (hrel : ∀ v : Fin r → 𝒪, L_E (fun i => (v i : E)) = 0 →
      ‖∑ i : Fin r, (c i * ν (v i : E)) • ζ i‖ ^ 2 ≤
        M * ∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i : E)| ^ 2) :
    r ≤ homMultiplicity (oneDimFDRep χ)
      (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  classical
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  let χE : H →* Eˣ :=
    { toFun := fun h => if (χ h : ℂ) = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun g h => by
        rcases hreal g with hg | hg <;> rcases hreal h with hh | hh <;>
          simp [hg, hh, hne] }
  have hχE_one : ∀ h : H, (χ h : ℂ) = 1 → (χE h : E) = 1 := fun h hh => by
    change ((if (χ h : ℂ) = 1 then (1 : Eˣ) else -1 : Eˣ) : E) = 1
    split_ifs
    rfl
  have hχE_neg : ∀ h : H, (χ h : ℂ) = -1 → (χE h : E) = -1 := fun h hh => by
    change ((if (χ h : ℂ) = 1 then (1 : Eˣ) else -1 : Eˣ) : E) = -1
    split_ifs with h1
    · exact (hne (hh.symm.trans h1)).elim
    · rfl
  have hχE : ∀ h : H, (ν (χE h : E) : ℂ) = (χ h : ℂ) := by
    intro h
    rcases hreal h with hh | hh
    · rw [hχE_one h hh, hh, map_one, Complex.ofReal_one]
    · rw [hχE_neg h hh, hh, map_neg, map_one, Complex.ofReal_neg, Complex.ofReal_one]
  have hquad : ∀ h : H, (χ h : ℂ) ^ 2 = 1 := fun h => by
    rcases hreal h with hh | hh <;> simp [hh]
  let ρE_twist : Representation E H W :=
    { toFun := fun h => (χE h : E) • ρE h
      map_one' := by ext w; simp
      map_mul' := fun g h => by
        ext w
        change ((χE (g * h) : E)) • (ρE (g * h)) w = (χE g : E) • ρE g ((χE h : E) • ρE h w)
        rw [map_mul, Units.val_mul, map_mul, Module.End.mul_apply, map_smul, smul_smul] }
  have hmem : ∀ w : Fin r → E, L_E w ∈ Representation.invariants ρE_twist := by
    intro w g
    change (χE g : E) • ρE g (L_E w) = L_E w
    rcases hreal g with hg | hg
    · rw [hχE_one g hg, (heigen g w).1 hg, one_smul]
    · rw [hχE_neg g hg, (heigen g w).2 hg, neg_smul, one_smul, neg_neg]
  let L_twist : (Fin r → E) →ₗ[E] Representation.invariants ρE_twist :=
    LinearMap.codRestrict (Representation.invariants ρE_twist) L_E hmem
  exact prop_lower_bound_real_char_via_twist_descent ρE ν χ χE hχE hquad L_twist 𝒪 h𝒪_clear
    ζ hgram c M hc fun v hv => hrel v (congrArg Subtype.val hv)

end BSDArtinCMRM.Proofs
