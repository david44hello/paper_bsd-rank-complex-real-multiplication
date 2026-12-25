-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.Blocks345Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.NumberField.Norm

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Matrix Classical

/-! ### Block 5 Additional Non-Overlapping List-2 Steps (`Block5List2AlgebraExtras.lean`)

Zero duplication with `v6` (`BlockVolumeGerm`, `SpreadingAndLift`, `CalibrationRetention`) or
`Block5List2FinalSteps.lean`. Proves 8 additional pure-Mathlib List-2 theorems across `1c`, `2c`,
`3b`, and `4e`:
1. **`sec4_conj_avg_commutes_and_selfadjoint`** (Lemma 4.5, `TeX 2350–2360`): Conjugation +
   inverse average equals the `U ⧸ T` coset average, is self-adjoint, and is central in `T_S(U)`.
2. **`sec4_trace_contraction_eq_id`** (Lemma 4.6, `TeX 2694–2696`): Any real linear contraction
   `A : W →ₗ[ℝ] W` with `trace A = finrank ℝ W` equals `LinearMap.id`.
3. **`sec5_norm_one_totally_real_rescaling`** (Prop. 5.4, `TeX 3325–3328`): For totally real `E`
   of degree `g = finrank ℚ E` and `x ≠ 0`, `Q τ = (τ x ^ g / Algebra.norm ℚ x) ^ 2` satisfies
   `0 < Q τ` and `∏ τ, Q τ = 1`.
4. **`sec63_placewise_excess_length_bound`** (`1c`, `TeX 3699–3705`): Local `1/n`-scaled rank
   ratio invariance and excess-length bound `len_ex / (((ρ log q) / n) * rank_low) < γ v` (`q > Q₀`).
5. **`sec64_radical_ideal_nilpotent_linear`** (`2c`, `TeX 3808–3811`): Nilpotent radical-ideal
   containment `I ^ m ≤ J ⇒ I ^ (m * k) ≤ J ^ k` (linear in `k`).
6. **`sec64_galois_deg_one_places_split_below`** (`2c`, `TeX 3836–3843`): Inertia-degree
   multiplicativity and unramified splitting count `W_above.card = h`.
7. **`sec64_pullback_metric_nonexpansive_and_matrix_clear`** (`3b`, `TeX 3600–3612`): Pullback
   sup-norm non-expansiveness uniform over all embeddings (independent of `s`) and
   `(d_N • W_mat) * A_mat = M_mat * (d_N • 1)`.
8. **`sec64_torsion_clear_preserves_relation_bound`** (`3b`, `TeX 3868`): Clearing nonzero integer
   torsion `v' = m • v` preserves Eq. `(6.6)` with zero loss.
-/

/-- **Lemma 4.5 Conjugation-Average Centrality & Self-Adjointness (`TeX 2350–2360`):**
When `T ⊴ U` and `T_S a` commutes with `T_S(T)`, the conjugation + inverse average `M` equals the
`U ⧸ T` coset average, satisfies `star M = M`, and commutes with `T_S g` for all `g : U`. -/
theorem sec4_conj_avg_commutes_and_selfadjoint
    {U S : Type*} [Group U] [Fintype U]
    [Ring S] [StarRing S] [Algebra ℝ S] [StarModule ℝ S]
    (T : Subgroup U) [T.Normal]
    (T_S : U →* Sˣ)
    (hunit : ∀ u : U, star ((T_S u : Sˣ) : S) = ((T_S u⁻¹ : Sˣ) : S))
    (a : U) (hcommT : ∀ t : T, (T_S a : S) * (T_S (t : U) : S) = (T_S (t : U) : S) * (T_S a : S))
    (rep : U ⧸ T → U) (hrep : ∀ q : U ⧸ T, (rep q : U ⧸ T) = q) :
    let M : S :=
      ((2 * Fintype.card U : ℝ)⁻¹) •
        ∑ v : U, (((T_S (v * a * v⁻¹) : Sˣ) : S) + ((T_S (v * a⁻¹ * v⁻¹) : Sˣ) : S))
    M = ((2 * Fintype.card (U ⧸ T) : ℝ)⁻¹) •
          ∑ q : U ⧸ T, (((T_S (rep q * a * (rep q)⁻¹) : Sˣ) : S) +
                        ((T_S (rep q * a⁻¹ * (rep q)⁻¹) : Sˣ) : S)) ∧
    star M = M ∧
    ∀ g : U, ((T_S g : Sˣ) : S) * M = M * ((T_S g : Sˣ) : S) := by
  intro M
  have hcommT_inv : ∀ t : T, (T_S a⁻¹ : S) * (T_S (t : U) : S) = (T_S (t : U) : S) * (T_S a⁻¹ : S) := by
    intro t
    have h2 := congrArg star (hcommT t⁻¹)
    simp only [star_mul, hunit, Subgroup.coe_inv, inv_inv] at h2
    exact h2.symm
  have hcoset_eq : ∀ (x : U) (t : T),
      (((T_S ((x * (t : U)) * a * (x * (t : U))⁻¹) : Sˣ) : S) +
       ((T_S ((x * (t : U)) * a⁻¹ * (x * (t : U))⁻¹) : Sˣ) : S)) =
      (((T_S (x * a * x⁻¹) : Sˣ) : S) + ((T_S (x * a⁻¹ * x⁻¹) : Sˣ) : S)) := by
    intro x t
    have hpos : ((T_S ((x * (t : U)) * a * (x * (t : U))⁻¹) : Sˣ) : S) =
        ((T_S (x * a * x⁻¹) : Sˣ) : S) := by
      have hmul : (x * (t : U)) * a * (x * (t : U))⁻¹ = x * ((t : U) * a * (t : U)⁻¹) * x⁻¹ := by group
      rw [hmul]; simp only [map_mul, Units.val_mul]
      have hmid : (T_S (t : U) : S) * (T_S a : S) * (T_S (t : U)⁻¹ : S) = (T_S a : S) := by
        rw [← hcommT t, mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
          Units.val_one, mul_one]
      rw [hmid]
    have hneg : ((T_S ((x * (t : U)) * a⁻¹ * (x * (t : U))⁻¹) : Sˣ) : S) =
        ((T_S (x * a⁻¹ * x⁻¹) : Sˣ) : S) := by
      have hmul : (x * (t : U)) * a⁻¹ * (x * (t : U))⁻¹ = x * ((t : U) * a⁻¹ * (t : U)⁻¹) * x⁻¹ := by group
      rw [hmul]; simp only [map_mul, Units.val_mul]
      have hmid : (T_S (t : U) : S) * (T_S a⁻¹ : S) * (T_S (t : U)⁻¹ : S) = (T_S a⁻¹ : S) := by
        rw [← hcommT_inv t, mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
          Units.val_one, mul_one]
      rw [hmid]
    rw [hpos, hneg]
  refine ⟨?_, ?_, ?_⟩
  · let f_val : U → S := fun v =>
      ((T_S (v * a * v⁻¹) : Sˣ) : S) + ((T_S (v * a⁻¹ * v⁻¹) : Sˣ) : S)
    let eQT : (U ⧸ T) × T ≃ U :=
      { toFun := fun p => rep p.1 * (p.2 : U)
        invFun := fun u =>
          ⟨(u : U ⧸ T), ⟨(rep (u : U ⧸ T))⁻¹ * u, by rw [← QuotientGroup.eq, hrep]⟩⟩
        left_inv := fun ⟨q, t⟩ => by
          ext
          · simp only [QuotientGroup.mk_mul, hrep]
            have ht : ((t : U) : U ⧸ T) = 1 := (QuotientGroup.eq_one_iff (t : U)).mpr t.2
            rw [ht, mul_one]
          · simp only [QuotientGroup.mk_mul, hrep]
            have ht : ((t : U) : U ⧸ T) = 1 := (QuotientGroup.eq_one_iff (t : U)).mpr t.2
            rw [ht, mul_one, inv_mul_cancel_left]
        right_inv := fun u => by simp [mul_inv_cancel_left] }
    have hsum_eq : ∑ v : U, f_val v = (Fintype.card T : ℝ) • ∑ q : U ⧸ T, f_val (rep q) := by
      calc ∑ v : U, f_val v
          = ∑ p : (U ⧸ T) × T, f_val (eQT p) := (Fintype.sum_equiv eQT _ _ fun _ => rfl).symm
        _ = ∑ q : U ⧸ T, ∑ t : T, f_val (rep q * (t : U)) := Fintype.sum_prod_type _
        _ = ∑ q : U ⧸ T, ∑ _t : T, f_val (rep q) :=
            Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => hcoset_eq (rep q) t
        _ = ∑ q : U ⧸ T, (Fintype.card T : ℝ) • f_val (rep q) :=
            Finset.sum_congr rfl fun q _ => by
              rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
        _ = (Fintype.card T : ℝ) • ∑ q : U ⧸ T, f_val (rep q) := (Finset.smul_sum).symm
    have hcard : Fintype.card U = Fintype.card (U ⧸ T) * Fintype.card T := by
      rw [← Fintype.card_prod]; exact (Fintype.card_congr eQT).symm
    have hT_pos : (Fintype.card T : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
    have hQ_pos : (Fintype.card (U ⧸ T) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨(1 : U ⧸ T)⟩).ne'
    dsimp only [M]
    change ((2 * Fintype.card U : ℝ)⁻¹) • ∑ v : U, f_val v =
      ((2 * Fintype.card (U ⧸ T) : ℝ)⁻¹) • ∑ q : U ⧸ T, f_val (rep q)
    rw [hsum_eq, smul_smul, hcard]
    congr 1; push_cast; field_simp [hT_pos, hQ_pos]
  · dsimp only [M]
    rw [star_smul, star_trivial, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [star_add, hunit, hunit, add_comm]
    have h1 : (v * a * v⁻¹)⁻¹ = v * a⁻¹ * v⁻¹ := by group
    have h2 : (v * a⁻¹ * v⁻¹)⁻¹ = v * a * v⁻¹ := by group
    rw [h1, h2]
  · intro g
    dsimp only [M]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    have hreidx :
        ∑ v : U, (((T_S (v * a * v⁻¹) : Sˣ) : S) + ((T_S (v * a⁻¹ * v⁻¹) : Sˣ) : S)) *
          ((T_S g : Sˣ) : S) =
        ∑ v : U, (((T_S ((g * v) * a * (g * v)⁻¹) : Sˣ) : S) +
                  ((T_S ((g * v) * a⁻¹ * (g * v)⁻¹) : Sˣ) : S)) *
          ((T_S g : Sˣ) : S) :=
      (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl).symm
    rw [hreidx]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_add, add_mul]
    congr 1
    · rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]; congr 2; group
    · rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]; congr 2; group

/-- **Lemma 4.6 Trace-`4b` Contraction Rigidity (`TeX 2694–2696`):**
Any real linear contraction `A : W →ₗ[ℝ] W` with `trace A = finrank ℝ W` equals `LinearMap.id`. -/
theorem sec4_trace_contraction_eq_id
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : W →ₗ[ℝ] W) (hcontr : ∀ x : W, ‖A x‖ ≤ ‖x‖)
    (htrace : LinearMap.trace ℝ W A = (Module.finrank ℝ W : ℝ)) :
    A = LinearMap.id := by
  let b := stdOrthonormalBasis ℝ W
  have htr_sum : LinearMap.trace ℝ W A = ∑ i : Fin (Module.finrank ℝ W), inner ℝ (b i) (A (b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis A, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]
  have hdiag_le : ∀ i : Fin (Module.finrank ℝ W), inner ℝ (b i) (A (b i)) ≤ 1 := fun i => by
    have hnorm_bi : ‖b i‖ = 1 := b.orthonormal.1 i
    calc inner ℝ (b i) (A (b i))
        ≤ ‖b i‖ * ‖A (b i)‖ := real_inner_le_norm (b i) (A (b i))
      _ ≤ ‖b i‖ * ‖b i‖ := mul_le_mul_of_nonneg_left (hcontr (b i)) (norm_nonneg _)
      _ = 1 := by rw [hnorm_bi, mul_one]
  have hsum_zero : ∑ i : Fin (Module.finrank ℝ W), (1 - inner ℝ (b i) (A (b i))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← htr_sum, htrace, sub_self]
  have hdiag_eq : ∀ i : Fin (Module.finrank ℝ W), inner ℝ (b i) (A (b i)) = 1 := fun i => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hdiag_le j)).mp
      hsum_zero i (Finset.mem_univ i)
    linarith
  have hbasis_fix : ∀ i : Fin (Module.finrank ℝ W), A (b i) = b i := fun i => by
    have hnorm_bi : ‖b i‖ = 1 := b.orthonormal.1 i
    have hcontr_i : ‖A (b i)‖ ≤ 1 := by linarith [hcontr (b i)]
    have hsq_le : ‖A (b i) - b i‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_comm, hdiag_eq i, hnorm_bi]
      nlinarith [norm_nonneg (A (b i))]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))))
  exact b.toBasis.ext fun i => by simpa [OrthonormalBasis.coe_toBasis] using hbasis_fix i

/-- **Proposition 5.4 Norm-One Totally Real Rescaling (`TeX 3325–3328`):**
For totally real `E` (`g = finrank ℚ E`) and `x ≠ 0`, `Q τ = (τ x ^ g / Algebra.norm ℚ x) ^ 2`
satisfies `0 < Q τ` and `∏ τ : E →+* ℝ, Q τ = 1`. -/
theorem sec5_norm_one_totally_real_rescaling
    {E : Type*} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    (x : E) (hx : x ≠ 0) :
    let g : ℕ := Module.finrank ℚ E
    let Q : (E →+* ℝ) → ℝ := fun τ => (τ x ^ g / (Algebra.norm ℚ x : ℝ)) ^ 2
    (∀ τ : E →+* ℝ, 0 < Q τ) ∧
    (∏ τ : E →+* ℝ, Q τ) = 1 := by
  intro g Q
  have hnorm_ne : (Algebra.norm ℚ x : ℝ) ≠ 0 := by
    have h0 : Algebra.norm ℚ x ≠ 0 := (Algebra.norm_ne_zero_iff).mpr hx
    exact_mod_cast h0
  have hτ_ne : ∀ τ : E →+* ℝ, τ x ≠ 0 := fun τ => (map_ne_zero_iff τ τ.injective).mpr hx
  refine ⟨fun τ => sq_pos_of_ne_zero (div_ne_zero (pow_ne_zero g (hτ_ne τ)) hnorm_ne), ?_⟩
  have hreal_emb : ∀ φ : E →+* ℂ, ∃ τ : E →+* ℝ, Complex.ofRealHom.comp τ = φ := fun φ => by
    have hisreal : NumberField.ComplexEmbedding.IsReal φ :=
      NumberField.IsTotallyReal.complexEmbedding_isReal φ
    have hre : ∀ y : E, (φ y).im = 0 := fun y => by
      have hconj := RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hisreal) y
      exact Complex.conj_eq_iff_im.mp hconj
    refine ⟨{ toFun := fun y => (φ y).re
              map_one' := by simp
              map_mul' := fun a b => by
                simp only [map_mul, Complex.mul_re, hre a, hre b, mul_zero, sub_zero]
              map_zero' := by simp
              map_add' := fun a b => by simp }, ?_⟩
    ext y
    exact Complex.ext rfl (by simp [hre y])
  let eEmb : (E →+* ℝ) ≃ (E →+* ℂ) :=
    Equiv.ofBijective (fun τ => Complex.ofRealHom.comp τ)
      ⟨fun τ₁ τ₂ h => by ext y; simpa using congrArg Complex.re (RingHom.congr_fun h y), hreal_emb⟩
  let eAlg : (E →+* ℂ) ≃ (E →ₐ[ℚ] ℂ) :=
    { toFun := fun φ => φ.toRatAlgHom
      invFun := fun ψ => ψ.toRingHom
      left_inv := fun _ => by ext y; rfl
      right_inv := fun _ => by ext y; rfl }
  have hcard_real : Fintype.card (E →+* ℝ) = g := by
    rw [Fintype.card_congr eEmb]; exact NumberField.Embeddings.card E ℂ
  have hnorm_prodC : ((Algebra.norm ℚ x : ℝ) : ℂ) = ∏ φ : E →+* ℂ, φ x := by
    have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    have h2 : (∏ σ : E →ₐ[ℚ] ℂ, σ x) = ∏ φ : E →+* ℂ, φ x :=
      (Fintype.prod_equiv eAlg _ _ fun _ => rfl).symm
    rw [h2] at h1
    simpa only [eq_ratCast, Complex.ofReal_ratCast] using h1
  have hnorm_prod : (Algebra.norm ℚ x : ℝ) = ∏ τ : E →+* ℝ, τ x := by
    have h2 : ((∏ τ : E →+* ℝ, τ x : ℝ) : ℂ) = ∏ φ : E →+* ℂ, φ x := by
      rw [Complex.ofReal_prod]; exact Fintype.prod_equiv eEmb _ _ fun _ => rfl
    exact Complex.ofReal_injective (hnorm_prodC.trans h2.symm)
  calc ∏ τ : E →+* ℝ, Q τ
      = (∏ τ : E →+* ℝ, τ x ^ g / (Algebra.norm ℚ x : ℝ)) ^ 2 := by dsimp only [Q]; rw [Finset.prod_pow]
    _ = ((∏ τ : E →+* ℝ, τ x ^ g) / (∏ _τ : E →+* ℝ, (Algebra.norm ℚ x : ℝ))) ^ 2 := by
          rw [Finset.prod_div_distrib]
    _ = (((∏ τ : E →+* ℝ, τ x) ^ g) / ((Algebra.norm ℚ x : ℝ) ^ g)) ^ 2 := by
          rw [Finset.prod_pow, Finset.prod_const, Finset.card_univ, hcard_real]
    _ = (((Algebra.norm ℚ x : ℝ) ^ g) / ((Algebra.norm ℚ x : ℝ) ^ g)) ^ 2 := by rw [← hnorm_prod]
    _ = 1 := by rw [div_self (pow_ne_zero g hnorm_ne), one_pow]

/-- **Section 6.3 Single-Place `1/n` Rank-Ratio Invariance & Excess-Length Bound (`TeX 3699–3705`):**
Under `Prop63BracketParams`, `1/n`-scaled rank ratios cancel `1/n`, and whole-interval excess
length `≤ 2 N D₁ rank_low` divided by local duration-rank `((ρ log q) / n) * rank_low` is `< γ v`
for all `q > Q₀`. -/
theorem sec63_placewise_excess_length_bound
    {n N : ℕ} (hn : 0 < n)
    {D₁ ρ γ v Q₀ : ℝ} (hρ : 0 < ρ) (hQ₀ : 1 < Q₀)
    (rank_low len_ex q : ℝ) (hrank : 0 < rank_low)
    (hlen_ex : len_ex ≤ 2 * (N : ℝ) * D₁ * rank_low) (hq : Q₀ < q)
    (hex_bound : 2 * (n : ℝ) * (N : ℝ) * D₁ / (ρ * Real.log q) < γ * v) :
    (∀ a b : ℝ, ((1 / (n : ℝ)) * a) / ((1 / (n : ℝ)) * b) = a / b) ∧
    len_ex / (((ρ * Real.log q) / (n : ℝ)) * rank_low) < γ * v := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlogq_pos : 0 < Real.log q := Real.log_pos (lt_trans hQ₀ hq)
  refine ⟨fun a b => mul_div_mul_left a b (one_div_ne_zero hn_pos.ne'), ?_⟩
  have hden_pos : 0 < ((ρ * Real.log q) / (n : ℝ)) * rank_low :=
    mul_pos (div_pos (mul_pos hρ hlogq_pos) hn_pos) hrank
  have hdiv_le : len_ex / (((ρ * Real.log q) / (n : ℝ)) * rank_low) ≤
      (2 * (N : ℝ) * D₁ * rank_low) / (((ρ * Real.log q) / (n : ℝ)) * rank_low) :=
    div_le_div_of_nonneg_right hlen_ex hden_pos.le
  have hsimp : (2 * (N : ℝ) * D₁ * rank_low) / (((ρ * Real.log q) / (n : ℝ)) * rank_low) =
      2 * (n : ℝ) * (N : ℝ) * D₁ / (ρ * Real.log q) := by
    field_simp [hn_pos.ne', hrank.ne', hρ.ne', hlogq_pos.ne']
  rw [hsimp] at hdiv_le
  exact lt_of_le_of_lt hdiv_le hex_bound

/-- **Section 6.4 Nilpotent Radical-Ideal Linear-in-`k` Containment (`TeX 3808–3811`):**
If `I ^ m ≤ J` in any commutative ring `R`, then `I ^ (m * k) ≤ J ^ k` for all `k : ℕ`. -/
theorem sec64_radical_ideal_nilpotent_linear
    {R : Type*} [CommRing R] (I J : Ideal R) (m k : ℕ) (hle : I ^ m ≤ J) :
    I ^ (m * k) ≤ J ^ k := by
  rw [pow_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih hle

/-- **Section 6.4 Galois Splitting Count (`TeX 3836–3843`):**
Inertia-degree multiplicativity and unramified splitting count `W_above.card = h`. -/
theorem sec64_galois_deg_one_places_split_below
    {β : Type*} (f_down f_up h : ℕ)
    (W_above : Finset β) (e f : β → ℕ)
    (he : ∀ w' ∈ W_above, e w' = 1) (hf : ∀ w' ∈ W_above, f w' = 1)
    (hfund : ∑ w' ∈ W_above, e w' * f w' = h) :
    (f_down * f_up = 1 ↔ f_down = 1 ∧ f_up = 1) ∧ W_above.card = h := by
  refine ⟨mul_eq_one, ?_⟩
  have hsum : ∑ w' ∈ W_above, e w' * f w' = W_above.card := by
    calc ∑ w' ∈ W_above, e w' * f w'
        = ∑ _w' ∈ W_above, (1 : ℕ) :=
          Finset.sum_congr rfl fun w' hw' => by rw [he w' hw', hf w' hw', mul_one]
      _ = W_above.card := by simp
  omega

/-- **Section 6.4 Pullback Metric Non-Expansiveness & Matrix Clearing (`TeX 3600–3612`):**
Pullback sup-norm never exceeds the uniform embedding maximum (independent of `s`), and
`W_mat * A_mat = M_mat` implies `(d_N • W_mat) * A_mat = M_mat * (d_N • 1)`. -/
theorem sec64_pullback_metric_nonexpansive_and_matrix_clear
    {Idx_inf X_src X_tgt : Type*} [Fintype Idx_inf] [Nonempty Idx_inf]
    (s : X_src → X_tgt) (f : Idx_inf → X_tgt → ℝ) (C : Idx_inf → ℝ)
    (hf : ∀ σ x, f σ x ≤ C σ) :
    (∀ (σ : Idx_inf) (z : X_src), f σ (s z) ≤ Finset.univ.sup' Finset.univ_nonempty C) ∧
    (∀ {R : Type*} [CommRing R] {m : ℕ} (W_mat A_mat M_mat : Matrix (Fin m) (Fin m) R) (d_N : R),
      W_mat * A_mat = M_mat →
      (d_N • W_mat) * A_mat = M_mat * (d_N • (1 : Matrix (Fin m) (Fin m) R))) := by
  refine ⟨fun σ z => le_trans (hf σ (s z)) (Finset.le_sup' C (Finset.mem_univ σ)), ?_⟩
  intro R _ m W_mat A_mat M_mat d_N hWA
  rw [Matrix.smul_mul, hWA, Matrix.mul_smul, Matrix.mul_one]

/-- **Section 6.4 Integer Torsion Clearing Preserves Eq. `(6.6)` (`TeX 3868`):**
Clearing a nonzero integer torsion multiplier `m > 0` (`v' = m • v`) preserves Eq. `(6.6)` with
zero constant loss. -/
theorem sec64_torsion_clear_preserves_relation_bound
    {E H W : Type} [Field E] [NumberField E] [Group H] [Fintype H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (𝒪 : Subring E) (ν : E →+* ℝ) {r : ℕ}
    (c : Fin r → ℝ) (ζ : Fin r × H → W) (K_bound : ℝ)
    (v : Fin r × H → 𝒪) (m : ℕ) (hm : 0 < m)
    (hbound_m :
      ‖∑ i : Fin r, ∑ a : H, (c i * ν (((m : 𝒪) * v (i, a) : 𝒪) : E)) • ζ (i, a)‖ ^ 2 ≤
        K_bound * ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (((m : 𝒪) * v (i, a) : 𝒪) : E)| ^ 2) :
    ‖∑ i : Fin r, ∑ a : H, (c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2 ≤
      K_bound * ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos hm_pos 2
  have hcast : ∀ (p : Fin r × H) (τ : E →+* ℝ),
      τ (((m : 𝒪) * v p : 𝒪) : E) = (m : ℝ) * τ (v p : E) := fun p τ => by
    change τ ((m : E) * (v p : E)) = (m : ℝ) * τ (v p : E); rw [map_mul, map_natCast]
  have hLHS :
      ‖∑ i : Fin r, ∑ a : H, (c i * ν (((m : 𝒪) * v (i, a) : 𝒪) : E)) • ζ (i, a)‖ ^ 2 =
        (m : ℝ) ^ 2 * ‖∑ i : Fin r, ∑ a : H, (c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2 := by
    have hvec :
        ∑ i : Fin r, ∑ a : H, (c i * ν (((m : 𝒪) * v (i, a) : 𝒪) : E)) • ζ (i, a) =
          (m : ℝ) • ∑ i : Fin r, ∑ a : H, (c i * ν (v (i, a) : E)) • ζ (i, a) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcast (i, a) ν, smul_smul]; congr 1; ring
    rw [hvec, norm_smul, Real.norm_of_nonneg hm_pos.le, mul_pow]
  have hRHS :
      ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (((m : 𝒪) * v (i, a) : 𝒪) : E)| ^ 2 =
        (m : ℝ) ^ 2 * ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hcast (i, a) τ, abs_mul, abs_of_pos hm_pos, mul_pow]
  rw [hLHS, hRHS] at hbound_m
  exact le_of_mul_le_mul_left (by linarith) hm2_pos

end BSDArtinCMRM.Proofs
