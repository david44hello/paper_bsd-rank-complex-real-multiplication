-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators

/-! ### Section 3–4 Unconditional Pure-Mathlib Analytic, Matrix & Algebraic Cores -/

/-- **Lemma 3.4 (Step 2)** (`lem:mixed-local-test`, Eq. (3.7)): Exact weighted quadratic-form
identity for any quadratic form `Q` over `ℝ` and positive weights `ω : Fin d → ℝ` summing to `1`. -/
theorem lem_mixed_local_weighted_nef
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {d : ℕ} (ω : Fin d → ℝ) (f : Fin d → V)
    (hω_pos : ∀ i, 0 < ω i) (hω_sum : ∑ i, ω i = 1) :
    (∑ i, (ω i)⁻¹ * Q (f i)) - Q (∑ i, f i) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
        (ω i * ω j) * Q ((ω i)⁻¹ • f i - (ω j)⁻¹ • f j) ∧
    ((∀ v, 0 ≤ Q v) → Q (∑ i, f i) ≤ ∑ i, (ω i)⁻¹ * Q (f i)) := by
  have hQ_sub : ∀ x y : V, Q (x - y) = Q x + Q y - QuadraticMap.polarBilin Q x y := by
    intro x y
    have h1 : Q (x + (-y)) = Q x + Q (-y) + QuadraticMap.polarBilin Q x (-y) := by
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
      ring
    rw [sub_eq_add_neg, h1, QuadraticMap.map_neg, map_neg]
    ring
  have hterm : ∀ i j : Fin d,
      (ω i * ω j) * Q ((ω i)⁻¹ • f i - (ω j)⁻¹ • f j) =
        ω j * ((ω i)⁻¹ * Q (f i)) + ω i * ((ω j)⁻¹ * Q (f j)) -
          QuadraticMap.polarBilin Q (f i) (f j) := by
    intro i j
    have hi : ω i ≠ 0 := (hω_pos i).ne'
    have hj : ω j ≠ 0 := (hω_pos j).ne'
    rw [hQ_sub, Q.map_smul, Q.map_smul, smul_eq_mul, smul_eq_mul]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hi, hj]
  have hsym : ∀ i j : Fin d,
      (ω i * ω j) * Q ((ω i)⁻¹ • f i - (ω j)⁻¹ • f j) =
        (ω j * ω i) * Q ((ω j)⁻¹ • f j - (ω i)⁻¹ • f i) := by
    intro i j
    rw [mul_comm (ω i) (ω j), ← neg_sub ((ω j)⁻¹ • f j), QuadraticMap.map_neg]
  have hdiag : ∀ i : Fin d, (ω i * ω i) * Q ((ω i)⁻¹ • f i - (ω i)⁻¹ • f i) = 0 := by
    intro i
    simp
  have hdouble :
      2 * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
          (ω i * ω j) * Q ((ω i)⁻¹ • f i - (ω j)⁻¹ • f j)) =
        ∑ i : Fin d, ∑ j : Fin d,
          (ω i * ω j) * Q ((ω i)⁻¹ • f i - (ω j)⁻¹ • f j) := by
    set T : Fin d → Fin d → ℝ := fun i j => (ω i * ω j) * Q ((ω i)⁻¹ • f i - (ω j)⁻¹ • f j)
    have hsplit : ∀ i : Fin d,
        ∑ j : Fin d, T i j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j), T i j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i), T i j) := by
      intro i
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => i < j)]
      congr 1
      have hne : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ i < j), T i j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i), T i j + T i i := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun j : Fin d => ¬ i < j)) (fun j : Fin d => j < i)]
        congr 1
        · congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          exact fun h => not_lt.mpr (le_of_lt h)
        · have hsing : Finset.filter (fun j : Fin d => ¬ j < i)
              (Finset.filter (fun j : Fin d => ¬ i < j) Finset.univ) = {i} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_lt]
            exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
          rw [hsing, Finset.sum_singleton]
      have hdiagT : T i i = 0 := hdiag i
      rw [hne, hdiagT, add_zero]
    change 2 * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j), T i j) =
      ∑ i : Fin d, ∑ j : Fin d, T i j
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have hswap :
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i), T i j =
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j), T i j := by
      calc ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i), T i j
          = ∑ i : Fin d, ∑ j : Fin d, if j < i then T i j else 0 := by
              simp [Finset.sum_filter]
        _ = ∑ j : Fin d, ∑ i : Fin d, if j < i then T i j else 0 := Finset.sum_comm
        _ = ∑ j : Fin d, ∑ i : Fin d, if j < i then T j i else 0 := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> [exact hsym i j; rfl]
        _ = ∑ j : Fin d, ∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), T j i := by
              simp [Finset.sum_filter]
    rw [hswap, two_mul]
  have hrhs :
      ∑ i : Fin d, ∑ j : Fin d,
          (ω i * ω j) * Q ((ω i)⁻¹ • f i - (ω j)⁻¹ • f j) =
        2 * ((∑ i, (ω i)⁻¹ * Q (f i)) - Q (∑ i, f i)) := by
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin d, ∑ j : Fin d, ω j * ((ω i)⁻¹ * Q (f i)) =
        ∑ i : Fin d, (ω i)⁻¹ * Q (f i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hω_sum, one_mul]
    have h2 : ∑ i : Fin d, ∑ j : Fin d, ω i * ((ω j)⁻¹ * Q (f j)) =
        ∑ j : Fin d, (ω j)⁻¹ * Q (f j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hω_sum, one_mul]
    have h3 : ∑ i : Fin d, ∑ j : Fin d, QuadraticMap.polarBilin Q (f i) (f j) =
        2 * Q (∑ i, f i) := by
      have hbil : ∑ i : Fin d, ∑ j : Fin d, QuadraticMap.polarBilin Q (f i) (f j) =
          QuadraticMap.polarBilin Q (∑ i, f i) (∑ j, f j) := by
        simp only [map_sum, LinearMap.sum_apply]
        exact Finset.sum_comm
      rw [hbil, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
      have h2 : (∑ i, f i) + (∑ i, f i) = (2 : ℝ) • (∑ i, f i) := by rw [two_smul]
      rw [h2, Q.map_smul, smul_eq_mul]
      ring
    rw [h1, h2, h3]
    ring
  have hid : (∑ i, (ω i)⁻¹ * Q (f i)) - Q (∑ i, f i) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
        (ω i * ω j) * Q ((ω i)⁻¹ • f i - (ω j)⁻¹ • f j) := by
    linarith
  refine ⟨hid, fun hQ_nn => ?_⟩
  have hnn : 0 ≤ (∑ i, (ω i)⁻¹ * Q (f i)) - Q (∑ i, f i) := by
    rw [hid]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (le_of_lt (hω_pos i)) (le_of_lt (hω_pos j))) (hQ_nn _)
  linarith

/-- **Proposition 3.5 (Integral Three-Coordinate Exchange)** (`prop:mixed-exchange`). -/
theorem prop_mixed_exchange_matrix
    {R : Type*} [CommRing R] (d : R) :
    exchangeMatrixR0 d = !![1 - d ^ 2, -2 * d + d ^ 3; d, 1 - d ^ 2] ∧
    (exchangeMatrixR0 d).det = 1 ∧
    exchangeMatrixR0 d * exchangeMatrixR0 (-d) = 1 ∧
    ∀ {m : ℕ} (H Hinv G G' : Matrix (Fin m) (Fin m) R) (N₀ k : R),
      H * Hinv = N₀ • 1 →
      IsUnit G.det →
      H * G * (G⁻¹ * ((k • Hinv) * G')) = (k * N₀) • G' := by
  have hR0 : exchangeMatrixR0 d = !![1 - d ^ 2, -2 * d + d ^ 3; d, 1 - d ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exchangeMatrixR0, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨hR0, ?_, ?_, ?_⟩
  · rw [hR0, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  · have hRm : exchangeMatrixR0 (-d) = !![1 - (-d) ^ 2, -2 * (-d) + (-d) ^ 3; -d, 1 - (-d) ^ 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [exchangeMatrixR0, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hR0, hRm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro m H Hinv G G' N₀ k hHH hG
    calc H * G * (G⁻¹ * ((k • Hinv) * G'))
        = H * (G * G⁻¹) * ((k • Hinv) * G') := by simp [Matrix.mul_assoc]
      _ = H * 1 * ((k • Hinv) * G') := by rw [Matrix.mul_nonsing_inv G hG]
      _ = (k • (H * Hinv)) * G' := by
            rw [Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
              Matrix.smul_mul]
      _ = (k • (N₀ • (1 : Matrix (Fin m) (Fin m) R))) * G' := by rw [hHH]
      _ = (k * N₀) • G' := by rw [smul_smul, Matrix.smul_mul, Matrix.one_mul]

/-- **Proposition 3.6 (Step 4a — Integer-`λ` Terminal Limit Squeeze)** (`prop:upper-rm`,
TeX L1708): If `m ≥ 0` and `r` satisfy
`2 * m * exp (-m / lam) ≤ m * ((lam / 2) * (exp (2 / lam) - 1)) + r` for all sufficiently large
integers `lam : ℕ` (`lam ≥ 1`), then `m ≤ r`. -/
theorem prop_upper_rm_limit_squeeze (m r : ℝ) (hm : 0 ≤ m)
    (hbound : ∃ N : ℕ, ∀ lam : ℕ, N ≤ lam → 1 ≤ lam →
      2 * m * Real.exp (-m / (lam : ℝ)) ≤
        m * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) + r) :
    m ≤ r := by
  have _ := hm
  rcases hbound with ⟨N, hN⟩
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h2div : Filter.Tendsto (fun n : ℕ => 2 / (n : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds.div_atTop Filter.tendsto_id).comp hcast
  have hmdiv : Filter.Tendsto (fun n : ℕ => -m / (n : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds.div_atTop Filter.tendsto_id).comp hcast
  have hLHS : Filter.Tendsto (fun n : ℕ => 2 * m * Real.exp (-m / (n : ℝ)))
      Filter.atTop (nhds (2 * m)) := by
    have h := (Real.continuous_exp.tendsto 0).comp hmdiv
    simpa [Real.exp_zero] using h.const_mul (2 * m)
  have hexp_deriv : HasDerivAt Real.exp 1 0 := by
    simpa [Real.exp_zero] using Real.hasDerivAt_exp 0
  have hslope : Filter.Tendsto (fun u : ℝ => (Real.exp u - 1) / u)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h := hexp_deriv.tendsto_slope_zero
    simpa [Real.exp_zero, smul_eq_mul, div_eq_inv_mul] using h
  have h2div_ne : Filter.Tendsto (fun n : ℕ => 2 / (n : ℝ)) Filter.atTop
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨h2div, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact div_ne_zero two_ne_zero hn0
  have hfactor : Filter.Tendsto (fun n : ℕ => ((n : ℝ) / 2) * (Real.exp (2 / (n : ℝ)) - 1))
      Filter.atTop (nhds 1) := by
    have hcomp := hslope.comp h2div_ne
    refine hcomp.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp only [Function.comp_apply]
    field_simp [hn0]
  have hRHS : Filter.Tendsto (fun n : ℕ => m * (((n : ℝ) / 2) * (Real.exp (2 / (n : ℝ)) - 1)) + r)
      Filter.atTop (nhds (m * 1 + r)) :=
    (hfactor.const_mul m).add tendsto_const_nhds
  have hle : 2 * m ≤ m * 1 + r :=
    le_of_tendsto_of_tendsto hLHS hRHS
      (Filter.eventually_atTop.mpr ⟨max N 1, fun n hn =>
        hN n (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)⟩)
  linarith

/-- **Proposition 3.6 (Step 4b)** (`prop:upper-rm`, Frobenius angle irrationality). -/
theorem prop_upper_rm_frobenius_irrational
    {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    (p : ℕ) (hp : 5 ≤ p) (a : NumberField.RingOfIntegers E) (ha : a ≠ 0)
    (hweil : ∀ σ : E →+* ℝ, |σ (a : E)| ≤ 2 * Real.sqrt (p : ℝ))
    (hunram : ((p : NumberField.RingOfIntegers E) ∣ a ^ 2) →
      ((p : NumberField.RingOfIntegers E) ∣ a)) :
    ¬ ((p : NumberField.RingOfIntegers E) ∣ a ^ 2) := by
  intro hdvd2
  rcases hunram hdvd2 with ⟨b, hb⟩
  have hb_ne : b ≠ 0 := by
    intro h0
    apply ha
    rw [hb, h0, mul_zero]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlt_p : 2 * Real.sqrt (p : ℝ) < (p : ℝ) := by
    have h1 : (2 * Real.sqrt (p : ℝ)) ^ 2 < ((p : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hp_pos)]
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      nlinarith
    nlinarith [Real.sqrt_nonneg (p : ℝ)]
  have hall_lt : ∀ w : NumberField.InfinitePlace E, w (b : E) < 1 := by
    intro w
    have hreal : NumberField.ComplexEmbedding.IsReal w.embedding :=
      NumberField.IsTotallyReal.complexEmbedding_isReal w.embedding
    let σ : E →+* ℝ := NumberField.ComplexEmbedding.IsReal.embedding hreal
    have hw_eq : ∀ x : E, w x = |σ x| := by
      intro x
      rw [← NumberField.InfinitePlace.norm_embedding_eq]
      have hcomp : w.embedding x = (σ x : ℂ) := by
        simp [σ]
      rw [hcomp, Complex.norm_real, Real.norm_eq_abs]
    rw [hw_eq (b : E)]
    have hab : σ (a : E) = (p : ℝ) * σ (b : E) := by
      have hcast : (a : E) = (p : E) * (b : E) := by
        simpa using congrArg (fun x : NumberField.RingOfIntegers E => (x : E)) hb
      rw [hcast, map_mul, map_natCast]
    have hmul : (p : ℝ) * |σ (b : E)| ≤ 2 * Real.sqrt (p : ℝ) := by
      calc (p : ℝ) * |σ (b : E)|
          = |(p : ℝ)| * |σ (b : E)| := by rw [abs_of_pos hp_pos]
        _ = |(p : ℝ) * σ (b : E)| := (abs_mul _ _).symm
        _ = |σ (a : E)| := by rw [hab]
        _ ≤ 2 * Real.sqrt (p : ℝ) := hweil σ
    nlinarith
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace E))
  have h1 : 1 ≤ w₀ (b : E) :=
    NumberField.InfinitePlace.one_le_of_lt_one hb_ne (fun z _ => hall_lt z)
  linarith [hall_lt w₀]

/-- **Section 4.3 (Unital Quaternion `⋆`-Homomorphism)** (`sc:energy`). -/
theorem sec4_quaternion_star_inclusion
    {S : Type*} [Ring S] [StarRing S] [Algebra ℝ S] [StarModule ℝ S] (I J : S)
    (hI : I * I = -1) (hJ : J * J = -1) (hIJ : I * J = -(J * I))
    (hI_star : star I = -I) (hJ_star : star J = -J) :
    ∃ ι : Quaternion ℝ →ₐ[ℝ] S,
      ι ⟨0, 1, 0, 0⟩ = I ∧ ι ⟨0, 0, 1, 0⟩ = J ∧ ι ⟨0, 0, 0, 1⟩ = I * J ∧
      (∀ q : Quaternion ℝ, ι (star q) = star (ι q)) := by
  have hJI : J * I = -(I * J) := by
    rw [hIJ, neg_neg]
  have hIK : I * (I * J) = -J := by
    rw [← mul_assoc, hI, neg_one_mul]
  have hKI : (I * J) * I = J := by
    rw [mul_assoc, hJI, mul_neg, hIK, neg_neg]
  have hJK : J * (I * J) = I := by
    rw [← mul_assoc, hJI, neg_mul, mul_assoc, hJ, mul_neg_one, neg_neg]
  have hKJ : (I * J) * J = -I := by
    rw [mul_assoc, hJ, mul_neg_one]
  have hKK : (I * J) * (I * J) = -1 := by
    rw [mul_assoc I J (I * J), hJK, hI]
  have hK_star : star (I * J) = -(I * J) := by
    rw [star_mul, hJ_star, hI_star, neg_mul_neg, hJI]
  let f : Quaternion ℝ → S := fun q =>
    algebraMap ℝ S q.re + q.imI • I + q.imJ • J + q.imK • (I * J)
  refine ⟨{
    toFun := f
    map_one' := by simp [f]
    map_zero' := by simp [f]
    map_add' := fun p q => by
      cases p; cases q
      change algebraMap ℝ S (_ + _) + (_ + _) • I + (_ + _) • J + (_ + _) • (I * J) = _
      simp only [map_add, add_smul, f]
      abel
    map_mul' := fun p q => by
      rcases p with ⟨a, b, c, d⟩
      rcases q with ⟨x, y, z, w⟩
      have hre : (⟨a, b, c, d⟩ * ⟨x, y, z, w⟩ : Quaternion ℝ).re =
          a * x - b * y - c * z - d * w := by simp; ring
      have hi : (⟨a, b, c, d⟩ * ⟨x, y, z, w⟩ : Quaternion ℝ).imI =
          a * y + b * x + c * w - d * z := by simp; ring
      have hj : (⟨a, b, c, d⟩ * ⟨x, y, z, w⟩ : Quaternion ℝ).imJ =
          a * z - b * w + c * x + d * y := by simp; ring
      have hk : (⟨a, b, c, d⟩ * ⟨x, y, z, w⟩ : Quaternion ℝ).imK =
          a * w + b * z - c * y + d * x := by simp
      change algebraMap ℝ S _ + _ • I + _ • J + _ • (I * J) =
        (algebraMap ℝ S a + b • I + c • J + d • (I * J)) *
          (algebraMap ℝ S x + y • I + z • J + w • (I * J))
      rw [hre, hi, hj, hk]
      simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, smul_add, smul_neg,
        hI, hJ, hJI, hIK, hKI, hJK, hKJ, hKK, mul_one, one_mul]
      module
    commutes' := fun r => by simp [f]
  }, by simp [f], by simp [f], by simp [f], fun q => by
    rcases q with ⟨a, b, c, d⟩
    have hre_s : (star (⟨a, b, c, d⟩ : Quaternion ℝ)).re = a := by simp
    have hi_s : (star (⟨a, b, c, d⟩ : Quaternion ℝ)).imI = -b := by simp
    have hj_s : (star (⟨a, b, c, d⟩ : Quaternion ℝ)).imJ = -c := by simp
    have hk_s : (star (⟨a, b, c, d⟩ : Quaternion ℝ)).imK = -d := by simp
    simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, f,
      hre_s, hi_s, hj_s, hk_s, star_add, star_smul, Algebra.algebraMap_eq_smul_one,
      star_one, star_trivial, hI_star, hJ_star, hK_star, smul_neg, neg_smul]⟩

/-- **Lemma 4.3 (Integrality)** (`sc:volume`, Falling-factorial integrality of `b_S / q`). -/
theorem lem_block_volume_integrality (x : ℝ) (hx : 0 < x)
    (hnonneg : ∀ m : ℕ, 0 ≤ fallingFact x m) :
    ∃ k : ℕ, 0 < k ∧ x = (k : ℝ) := by
  let k : ℕ := Nat.floor x
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le (le_of_lt hx)
  have hk_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hxeq : x = (k : ℝ) := by
    by_contra hne
    have hk_strict : (k : ℝ) < x := lt_of_le_of_ne hk_le (Ne.symm hne)
    have hprod_pos : 0 < ∏ j ∈ Finset.range (k + 1), (x - (j : ℝ)) := by
      refine Finset.prod_pos fun j hj => ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj_cast : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj_le
      linarith
    have hlast_neg : x - ((k + 1 : ℕ) : ℝ) < 0 := by
      push_cast
      linarith
    have hneg : fallingFact x (k + 2) < 0 := by
      unfold fallingFact
      rw [Finset.prod_range_succ]
      exact mul_neg_of_pos_of_neg hprod_pos hlast_neg
    linarith [hnonneg (k + 2)]
  refine ⟨k, ?_, hxeq⟩
  by_contra hk0
  have : k = 0 := by omega
  rw [this, Nat.cast_zero] at hxeq
  linarith

end BSDArtinCMRM.Proofs
