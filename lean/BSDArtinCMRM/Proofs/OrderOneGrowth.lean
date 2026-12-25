-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.Blocks345Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped ComplexConjugate

/-! ### Genuine Order-at-Most-One Growth & Cosine-Multiplier Strip Bounds (`OrderOneGrowth.lean`, `TeX 961`)

Uses genuine order-at-most-one growth
`HasOrderAtMostOneOn f S := ∀ ε > 0, ∃ C ≥ 0, ∀ u ∈ S, ‖f u‖ ≤ Real.exp (C * (1 + ‖u‖) ^ (1 + ε))`
(fully compatible with Stirling's `x log x` growth of `Γ(s)` on `Re s > 0`, NOT restricted to
exponential type on half-planes!):
1. **`norm_sq_complex_cos`** & **`complex_cos_strip_bounds`**: exact cosine-multiplier norm bounds
   on any vertical strip `|x| ≤ δ < π / 2`.
2. **`order_one_growth_of_cosine_multiplier`**: deduces vertical-strip exponential bounds from
   cosine-multiplier quotients or products.
3. **`HasOrderAtMostOneOn`** & algebraic/analytic closure lemmas:
   - `hasOrderAtMostOneOn_mul` (products preserve order `≤ 1`),
   - `hasOrderAtMostOneOn_of_exp_linear` (exponential-type / Euler-product bounds imply order `≤ 1`),
   - `hasOrderAtMostOneOn_of_xlogx` (Stirling `x log x` gamma-factor growth implies order `≤ 1`!),
   - `hasOrderAtMostOneOn_reflect` (functional-equation reflection `u ↦ 1 - u` preserves order `≤ 1`),
   - `hasOrderAtMostOneOn_strip_of_cosine_quotient` (order `≤ 1` on `C / cos(α (u - 1/2))` on a
     strip `|u.re - 1/2| ≤ σ` implies order `≤ 1` on `C` on that strip).
4. **`order_one_growth_transfer_fe`**: transfers genuine order-`≤ 1` growth across `C = U * B` on
   `Re u > 1/2`, the functional equation `C u = ε u * Cdual (1 - u)` on `Re u < 1/2`, and any
   vertical-strip bound covering `Re u = 1/2` to obtain **global** `HasOrderAtMostOneOn C Set.univ`!
-/

/-- Exact squared-norm identity `‖Complex.cos (x + y * I)‖² = (Real.cos x)² + (Real.sinh y)²`. -/
theorem norm_sq_complex_cos (x y : ℝ) :
    ‖Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 =
      Real.cos x ^ 2 + Real.sinh y ^ 2 := by
  have hcos : Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.cos x * Real.cosh y : ℝ) : ℂ) - ((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_cosh, Complex.ofReal_sinh,
      Complex.ofReal_mul]
    ring
  have hre : (Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)).re = Real.cos x * Real.cosh y := by
    rw [hcos, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have him : (Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)).im = -(Real.sin x * Real.sinh y) := by
    rw [hcos, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have htrig : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hhyp : Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq y
  nlinarith

/-- **Cosine-Multiplier Strip Bounds (`complex_cos_strip_bounds`):**
For `0 ≤ δ < π / 2` and `|x| ≤ δ`:
1. `0 < Real.cos δ ≤ Real.cos x`,
2. `Real.cos δ * Real.cosh y ≤ ‖Complex.cos (x + y * I)‖`,
3. `‖Complex.cos (x + y * I)‖ ≤ Real.cosh y ≤ Real.exp |y|`. -/
theorem complex_cos_strip_bounds {δ x y : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi / 2)
    (hx : |x| ≤ δ) :
    0 < Real.cos δ ∧
    Real.cos δ * Real.cosh y ≤ ‖Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)‖ ∧
    ‖Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.cosh y ∧
    Real.cosh y ≤ Real.exp |y| := by
  have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ⟩
  have hcos_le : Real.cos δ ≤ Real.cos x := by
    have h1 : Real.cos |x| = Real.cos x := Real.cos_abs x
    rw [← h1]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg x, le_trans hx (by linarith)⟩
      ⟨hδ0, by linarith⟩ hx
  have hcosh_pos : 0 < Real.cosh y := Real.cosh_pos y
  have hsq_eq := norm_sq_complex_cos x y
  have hhyp : Real.cosh y ^ 2 = 1 + Real.sinh y ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq y]
  have hcos_le1 : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hlow_sq : (Real.cos δ * Real.cosh y) ^ 2 ≤ ‖Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
    rw [hsq_eq, mul_pow, hhyp]
    have h1 : Real.cos δ ^ 2 ≤ Real.cos x ^ 2 := by nlinarith
    have h2 : Real.cos δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (Real.sinh y)]
  have hlow : Real.cos δ * Real.cosh y ≤ ‖Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)‖ :=
    le_of_sq_le_sq hlow_sq (norm_nonneg _)
  have hup_sq : ‖Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤ Real.cosh y ^ 2 := by
    rw [hsq_eq, hhyp]
    have hc1 : Real.cos x ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one x, Real.neg_one_le_cos x]
    linarith
  have hup : ‖Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.cosh y :=
    le_of_sq_le_sq hup_sq hcosh_pos.le
  have hexp : Real.cosh y ≤ Real.exp |y| := by
    rw [Real.cosh_eq]
    have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.mpr (le_abs_self y)
    have h2 : Real.exp (-y) ≤ Real.exp |y| := Real.exp_le_exp.mpr (neg_le_abs y)
    linarith
  exact ⟨hcos_pos, hlow, hup, hexp⟩

/-- **Cosine-Multiplier Vertical-Strip Growth (`order_one_growth_of_cosine_multiplier`, Prop. 3.1 `TeX 961`):**
On any vertical strip `|u.re - 1/2| ≤ σ` with `0 < α` and `α * σ < π / 2`:
1. `Complex.cos (α * (u - 1/2)) ≠ 0`;
2. If `‖C u / Complex.cos (α * (u - 1/2))‖ ≤ M` (`0 ≤ M`), then `‖C u‖ ≤ M * Real.exp (α * |u.im|)`;
3. If `‖Complex.cos (α * (u - 1/2)) * C u‖ ≤ M * Real.exp (A * |u.im|)` (`0 ≤ M`), then
   `‖C u‖ ≤ (2 * M / Real.cos (α * σ)) * Real.exp ((A - α) * |u.im|)`. -/
theorem order_one_growth_of_cosine_multiplier
    (C : ℂ → ℂ) {α σ M A : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ) (hασ : α * σ < Real.pi / 2)
    (hM : 0 ≤ M) (u : ℂ) (hu : |u.re - 1 / 2| ≤ σ) :
    let z : ℂ := (α : ℂ) * (u - (1 / 2 : ℂ))
    Complex.cos z ≠ 0 ∧
    (‖C u / Complex.cos z‖ ≤ M → ‖C u‖ ≤ M * Real.exp (α * |u.im|)) ∧
    (‖Complex.cos z * C u‖ ≤ M * Real.exp (A * |u.im|) →
      ‖C u‖ ≤ (2 * M / Real.cos (α * σ)) * Real.exp ((A - α) * |u.im|)) := by
  intro z
  have hz_eq : z = ((α * (u.re - 1 / 2) : ℝ) : ℂ) + ((α * u.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [z]
    · simp [z]
  have hx : |α * (u.re - 1 / 2)| ≤ α * σ := by
    rw [abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left hu hα.le
  have hb := complex_cos_strip_bounds (mul_nonneg hα.le hσ) hασ hx (y := α * u.im)
  rw [← hz_eq] at hb
  have hcos_pos : 0 < Real.cos (α * σ) := hb.1
  have hcosh_pos : 0 < Real.cosh (α * u.im) := Real.cosh_pos _
  have hnorm_pos : 0 < ‖Complex.cos z‖ := lt_of_lt_of_le (mul_pos hcos_pos hcosh_pos) hb.2.1
  have hne : Complex.cos z ≠ 0 := norm_pos_iff.mp hnorm_pos
  have habs_im : |α * u.im| = α * |u.im| := by rw [abs_mul, abs_of_pos hα]
  refine ⟨hne, fun hq => ?_, fun hp => ?_⟩
  · have h1 : ‖C u‖ = ‖C u / Complex.cos z‖ * ‖Complex.cos z‖ := by
      rw [norm_div, div_mul_cancel₀ _ hnorm_pos.ne']
    rw [h1]
    have h2 : ‖Complex.cos z‖ ≤ Real.exp (α * |u.im|) := by
      rw [← habs_im]; exact hb.2.2.1.trans hb.2.2.2
    exact mul_le_mul hq h2 (norm_nonneg _) hM
  · have hcosh_ge : Real.exp (α * |u.im|) / 2 ≤ Real.cosh (α * u.im) := by
      rw [Real.cosh_eq, ← habs_im]
      rcases le_total 0 (α * u.im) with hnn | hnp
      · rw [abs_of_nonneg hnn]; linarith [Real.exp_pos (-(α * u.im))]
      · rw [abs_of_nonpos hnp]; linarith [Real.exp_pos (α * u.im)]
    have hlow : Real.cos (α * σ) * (Real.exp (α * |u.im|) / 2) ≤ ‖Complex.cos z‖ :=
      (mul_le_mul_of_nonneg_left hcosh_ge hcos_pos.le).trans hb.2.1
    have hlow_pos : 0 < Real.cos (α * σ) * (Real.exp (α * |u.im|) / 2) := by positivity
    rw [norm_mul] at hp
    have hdiv : ‖C u‖ ≤ M * Real.exp (A * |u.im|) / (Real.cos (α * σ) * (Real.exp (α * |u.im|) / 2)) := by
      have h1 : ‖C u‖ ≤ M * Real.exp (A * |u.im|) / ‖Complex.cos z‖ :=
        (le_div_iff₀' hnorm_pos).mpr hp
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hlow_pos hlow)
    have hrhs : M * Real.exp (A * |u.im|) / (Real.cos (α * σ) * (Real.exp (α * |u.im|) / 2)) =
        (2 * M / Real.cos (α * σ)) * Real.exp ((A - α) * |u.im|) := by
      rw [sub_mul, Real.exp_sub]
      field_simp [hcos_pos.ne', (Real.exp_pos (α * |u.im|)).ne']
    rwa [hrhs] at hdiv

/-- Products preserve `HasOrderAtMostOneOn`. -/
theorem hasOrderAtMostOneOn_mul {f g : ℂ → ℂ} {S : Set ℂ}
    (hf : HasOrderAtMostOneOn f S) (hg : HasOrderAtMostOneOn g S) :
    HasOrderAtMostOneOn (fun u => f u * g u) S := by
  intro ε hε
  obtain ⟨Cf, hCf, hbf⟩ := hf ε hε
  obtain ⟨Cg, hCg, hbg⟩ := hg ε hε
  refine ⟨Cf + Cg, add_nonneg hCf hCg, fun u hu => ?_⟩
  rw [norm_mul]
  calc ‖f u‖ * ‖g u‖
      ≤ Real.exp (Cf * (1 + ‖u‖) ^ (1 + ε)) * Real.exp (Cg * (1 + ‖u‖) ^ (1 + ε)) :=
        mul_le_mul (hbf u hu) (hbg u hu) (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((Cf + Cg) * (1 + ‖u‖) ^ (1 + ε)) := by
        rw [← Real.exp_add, add_mul]

/-- Any exponential-type bound `‖f u‖ ≤ M * exp(A * ‖u‖)` on `S` implies `HasOrderAtMostOneOn f S`. -/
theorem hasOrderAtMostOneOn_of_exp_linear {f : ℂ → ℂ} {S : Set ℂ} {M A : ℝ}
    (hbound : ∀ u ∈ S, ‖f u‖ ≤ M * Real.exp (A * ‖u‖)) :
    HasOrderAtMostOneOn f S := by
  intro ε hε
  set C : ℝ := Real.log (max 1 M) + max 0 A
  have hlog_nn : 0 ≤ Real.log (max 1 M) := Real.log_nonneg (le_max_left 1 M)
  have hC : 0 ≤ C := add_nonneg hlog_nn (le_max_left 0 A)
  refine ⟨C, hC, fun u hu => ?_⟩
  have ht1 : (1 : ℝ) ≤ 1 + ‖u‖ := by linarith [norm_nonneg u]
  have hpow_ge_t : 1 + ‖u‖ ≤ (1 + ‖u‖) ^ (1 + ε) := by
    calc 1 + ‖u‖ = (1 + ‖u‖) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 + ‖u‖) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hpow_ge1 : (1 : ℝ) ≤ (1 + ‖u‖) ^ (1 + ε) := ht1.trans hpow_ge_t
  have hM_le : M ≤ Real.exp (Real.log (max 1 M)) := by
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 M))]
    exact le_max_right 1 M
  have hA_le : A * ‖u‖ ≤ max 0 A * (1 + ‖u‖) ^ (1 + ε) := by
    calc A * ‖u‖ ≤ max 0 A * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_right 0 A) (norm_nonneg u)
      _ ≤ max 0 A * (1 + ‖u‖) := mul_le_mul_of_nonneg_left (by linarith) (le_max_left 0 A)
      _ ≤ max 0 A * (1 + ‖u‖) ^ (1 + ε) := mul_le_mul_of_nonneg_left hpow_ge_t (le_max_left 0 A)
  calc ‖f u‖ ≤ M * Real.exp (A * ‖u‖) := hbound u hu
    _ ≤ Real.exp (Real.log (max 1 M)) * Real.exp (max 0 A * (1 + ‖u‖) ^ (1 + ε)) :=
        mul_le_mul hM_le (Real.exp_le_exp.mpr hA_le) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (Real.log (max 1 M) + max 0 A * (1 + ‖u‖) ^ (1 + ε)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (C * (1 + ‖u‖) ^ (1 + ε)) := by
        apply Real.exp_le_exp.mpr
        dsimp only [C]
        rw [add_mul]
        have h1 : Real.log (max 1 M) ≤ Real.log (max 1 M) * (1 + ‖u‖) ^ (1 + ε) :=
          le_mul_of_one_le_right hlog_nn hpow_ge1
        linarith

/-- **Stirling `x log x` Compatibility (`hasOrderAtMostOneOn_of_xlogx`):**
Any Stirling-type bound `‖f u‖ ≤ M * exp(A * (1 + ‖u‖) * log(2 + ‖u‖))` (such as archimedean
`Γ(s)` factors on `Re s > 0`!) satisfies genuine `HasOrderAtMostOneOn f S`. -/
theorem hasOrderAtMostOneOn_of_xlogx {f : ℂ → ℂ} {S : Set ℂ} {M A : ℝ}
    (hbound : ∀ u ∈ S, ‖f u‖ ≤ M * Real.exp (A * (1 + ‖u‖) * Real.log (2 + ‖u‖))) :
    HasOrderAtMostOneOn f S := by
  intro ε hε
  set K : ℝ := Real.log 2 + 1 / ε
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK_nn : 0 ≤ K := add_nonneg hlog2_nn (by positivity)
  set C : ℝ := Real.log (max 1 M) + max 0 A * K
  have hlogM_nn : 0 ≤ Real.log (max 1 M) := Real.log_nonneg (le_max_left 1 M)
  have hC : 0 ≤ C := add_nonneg hlogM_nn (mul_nonneg (le_max_left 0 A) hK_nn)
  refine ⟨C, hC, fun u hu => ?_⟩
  set t : ℝ := 1 + ‖u‖
  have ht1 : (1 : ℝ) ≤ t := by dsimp [t]; linarith [norm_nonneg u]
  have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht1
  have hpow_eps_ge1 : (1 : ℝ) ≤ t ^ ε := Real.one_le_rpow ht1 hε.le
  have hpow_1eps_ge1 : (1 : ℝ) ≤ t ^ (1 + ε) := Real.one_le_rpow ht1 (by linarith)
  have hlog_t_le : Real.log t ≤ (1 / ε) * t ^ ε := by
    have h1 : Real.log (t ^ ε) ≤ t ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos ε)
    rw [Real.log_rpow ht_pos] at h1
    have h2 : ε * Real.log t ≤ t ^ ε := by linarith
    calc Real.log t = (1 / ε) * (ε * Real.log t) := by field_simp [hε.ne']
      _ ≤ (1 / ε) * t ^ ε := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hlog_2t_le : Real.log (2 + ‖u‖) ≤ K * t ^ ε := by
    have hle : 2 + ‖u‖ ≤ 2 * t := by dsimp [t]; linarith [norm_nonneg u]
    have hpos : 0 < 2 + ‖u‖ := by linarith [norm_nonneg u]
    have h1 : Real.log (2 + ‖u‖) ≤ Real.log (2 * t) := Real.log_le_log hpos hle
    rw [Real.log_mul (by norm_num) ht_pos.ne'] at h1
    have h2 : Real.log 2 ≤ Real.log 2 * t ^ ε := le_mul_of_one_le_right hlog2_nn hpow_eps_ge1
    dsimp only [K]
    linarith
  have htlog_nn : 0 ≤ t * Real.log (2 + ‖u‖) :=
    mul_nonneg ht_pos.le (Real.log_nonneg (by linarith [norm_nonneg u]))
  have htlog_le : t * Real.log (2 + ‖u‖) ≤ K * t ^ (1 + ε) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_2t_le ht_pos.le
    have hrpow : t * t ^ ε = t ^ (1 + ε) := by
      rw [Real.rpow_add ht_pos, Real.rpow_one]
    linarith [show t * (K * t ^ ε) = K * t ^ (1 + ε) by rw [← hrpow]; ring]
  have hM_le : M ≤ Real.exp (Real.log (max 1 M)) := by
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 M))]
    exact le_max_right 1 M
  have hA_le : A * (1 + ‖u‖) * Real.log (2 + ‖u‖) ≤ (max 0 A * K) * t ^ (1 + ε) := by
    calc A * (1 + ‖u‖) * Real.log (2 + ‖u‖)
        = A * (t * Real.log (2 + ‖u‖)) := by dsimp [t]; ring
      _ ≤ max 0 A * (t * Real.log (2 + ‖u‖)) := mul_le_mul_of_nonneg_right (le_max_right 0 A) htlog_nn
      _ ≤ max 0 A * (K * t ^ (1 + ε)) := mul_le_mul_of_nonneg_left htlog_le (le_max_left 0 A)
      _ = (max 0 A * K) * t ^ (1 + ε) := by ring
  calc ‖f u‖ ≤ M * Real.exp (A * (1 + ‖u‖) * Real.log (2 + ‖u‖)) := hbound u hu
    _ ≤ Real.exp (Real.log (max 1 M)) * Real.exp ((max 0 A * K) * t ^ (1 + ε)) :=
        mul_le_mul hM_le (Real.exp_le_exp.mpr hA_le) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (Real.log (max 1 M) + (max 0 A * K) * t ^ (1 + ε)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (C * t ^ (1 + ε)) := by
        apply Real.exp_le_exp.mpr
        dsimp only [C]
        rw [add_mul]
        have h1 : Real.log (max 1 M) ≤ Real.log (max 1 M) * t ^ (1 + ε) :=
          le_mul_of_one_le_right hlogM_nn hpow_1eps_ge1
        linarith

/-- Functional-equation reflection `u ↦ 1 - u` preserves `HasOrderAtMostOneOn` from
`{u | 1/2 < u.re}` to `{u | u.re < 1/2}`. -/
theorem hasOrderAtMostOneOn_reflect {f : ℂ → ℂ}
    (hf : HasOrderAtMostOneOn f {u : ℂ | (1 / 2 : ℝ) < u.re}) :
    HasOrderAtMostOneOn (fun u => f (1 - u)) {u : ℂ | u.re < (1 / 2 : ℝ)} := by
  intro ε hε
  obtain ⟨Cf, hCf, hbf⟩ := hf ε hε
  refine ⟨Cf * (2 : ℝ) ^ (1 + ε), mul_nonneg hCf (Real.rpow_nonneg (by norm_num) _), fun u hu => ?_⟩
  have h1 : (1 - u) ∈ {w : ℂ | (1 / 2 : ℝ) < w.re} := by
    change (1 / 2 : ℝ) < (1 - u).re
    simp only [Complex.sub_re, Complex.one_re]
    linarith [show u.re < (1 / 2 : ℝ) from hu]
  have hnorm : 1 + ‖(1 : ℂ) - u‖ ≤ 2 * (1 + ‖u‖) := by
    have hsub : ‖(1 : ℂ) - u‖ ≤ 1 + ‖u‖ := by
      calc ‖(1 : ℂ) - u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_sub_le 1 u
        _ = 1 + ‖u‖ := by simp
    linarith [norm_nonneg u]
  have hpow : (1 + ‖(1 : ℂ) - u‖) ^ (1 + ε) ≤ (2 : ℝ) ^ (1 + ε) * (1 + ‖u‖) ^ (1 + ε) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith [norm_nonneg u])]
    exact Real.rpow_le_rpow (by linarith [norm_nonneg ((1 : ℂ) - u)]) hnorm (by linarith)
  calc ‖f (1 - u)‖ ≤ Real.exp (Cf * (1 + ‖(1 : ℂ) - u‖) ^ (1 + ε)) := hbf (1 - u) h1
    _ ≤ Real.exp ((Cf * (2 : ℝ) ^ (1 + ε)) * (1 + ‖u‖) ^ (1 + ε)) := by
        apply Real.exp_le_exp.mpr
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow hCf

/-- Cosine-multiplier quotient order-`≤ 1` bound on a vertical strip `|u.re - 1/2| ≤ σ`
(`0 < α`, `α * σ < π / 2`) implies `HasOrderAtMostOneOn C` on that strip! -/
theorem hasOrderAtMostOneOn_strip_of_cosine_quotient
    (C : ℂ → ℂ) {α σ : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ) (hασ : α * σ < Real.pi / 2)
    (hq : HasOrderAtMostOneOn (fun u => C u / Complex.cos ((α : ℂ) * (u - (1 / 2 : ℂ))))
      {u : ℂ | |u.re - 1 / 2| ≤ σ}) :
    HasOrderAtMostOneOn C {u : ℂ | |u.re - 1 / 2| ≤ σ} := by
  have hcos : HasOrderAtMostOneOn (fun u => Complex.cos ((α : ℂ) * (u - (1 / 2 : ℂ))))
      {u : ℂ | |u.re - 1 / 2| ≤ σ} := by
    refine hasOrderAtMostOneOn_of_exp_linear (M := 1) (A := α) fun u hu => ?_
    have hmul := order_one_growth_of_cosine_multiplier
      (fun w => Complex.cos ((α : ℂ) * (w - (1 / 2 : ℂ)))) (A := 0) hα hσ hασ zero_le_one u hu
    have h1 : ‖Complex.cos ((α : ℂ) * (u - (1 / 2 : ℂ)))‖ ≤ 1 * Real.exp (α * |u.im|) :=
      hmul.2.1 (by rw [div_self hmul.1, norm_one])
    have him : |u.im| ≤ ‖u‖ := Complex.abs_im_le_norm u
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him hα.le)) zero_le_one)
  have hprod := hasOrderAtMostOneOn_mul hq hcos
  intro ε hε
  obtain ⟨K, hK, hbd⟩ := hprod ε hε
  refine ⟨K, hK, fun u hu => ?_⟩
  have hne := (order_one_growth_of_cosine_multiplier C (M := 0) (A := 0) hα hσ hασ le_rfl u hu).1
  have hEq : C u / Complex.cos ((α : ℂ) * (u - (1 / 2 : ℂ))) *
      Complex.cos ((α : ℂ) * (u - (1 / 2 : ℂ))) = C u := div_mul_cancel₀ _ hne
  simpa only [hEq] using hbd u hu

/-- **Genuine Order-at-Most-One Global Transfer Across `C = U * B`, Functional Equation, & Strip (`TeX 961`):**
Transfers genuine `HasOrderAtMostOneOn` growth (compatible with Stirling's `x log x` growth of
archimedean gamma factors!) across any symmetric vertical strip `|u.re - 1/2| ≤ σ` (`0 ≤ σ`):
- `C u = U u * B u` on `{u | 1/2 + σ ≤ u.re}`,
- the functional equation `C u = ε u * Cdual (1 - u)` on `{u | u.re ≤ 1/2 - σ}`, and
- the vertical strip `{u | |u.re - 1/2| ≤ σ}` (e.g., from `hasOrderAtMostOneOn_strip_of_cosine_quotient`),
concluding `HasOrderAtMostOneOn C` on BOTH outer half-planes AND globally on `Set.univ`! -/
theorem order_one_growth_transfer_fe
    (C B U ε Cdual : ℂ → ℂ) {σ : ℝ} (_hσ : 0 ≤ σ)
    (hCB : ∀ u : ℂ, (1 / 2 : ℝ) + σ ≤ u.re → C u = U u * B u)
    (hU : HasOrderAtMostOneOn U {u : ℂ | (1 / 2 : ℝ) + σ ≤ u.re})
    (hB : HasOrderAtMostOneOn B {u : ℂ | (1 / 2 : ℝ) + σ ≤ u.re})
    (hfe : ∀ u : ℂ, u.re ≤ (1 / 2 : ℝ) - σ → C u = ε u * Cdual (1 - u))
    (hε : HasOrderAtMostOneOn ε {u : ℂ | u.re ≤ (1 / 2 : ℝ) - σ})
    (hCd : HasOrderAtMostOneOn Cdual {u : ℂ | (1 / 2 : ℝ) + σ ≤ u.re})
    (hstrip : HasOrderAtMostOneOn C {u : ℂ | |u.re - (1 / 2 : ℝ)| ≤ σ}) :
    HasOrderAtMostOneOn C {u : ℂ | (1 / 2 : ℝ) + σ ≤ u.re} ∧
    HasOrderAtMostOneOn C {u : ℂ | u.re ≤ (1 / 2 : ℝ) - σ} ∧
    HasOrderAtMostOneOn C Set.univ := by
  have hright : HasOrderAtMostOneOn C {u : ℂ | (1 / 2 : ℝ) + σ ≤ u.re} := by
    have hprod := hasOrderAtMostOneOn_mul hU hB
    intro δ hδ
    obtain ⟨K, hK, hbd⟩ := hprod δ hδ
    exact ⟨K, hK, fun u hu => by rw [hCB u hu]; exact hbd u hu⟩
  have hCd_refl : HasOrderAtMostOneOn (fun u => Cdual (1 - u)) {u : ℂ | u.re ≤ (1 / 2 : ℝ) - σ} := by
    intro δ hδ
    obtain ⟨Kd, hKd, hbd⟩ := hCd δ hδ
    refine ⟨Kd * (2 : ℝ) ^ (1 + δ), mul_nonneg hKd (Real.rpow_nonneg (by norm_num) _), fun u hu => ?_⟩
    have h1 : (1 / 2 : ℝ) + σ ≤ (1 - u).re := by
      simp only [Complex.sub_re, Complex.one_re]; linarith [show u.re ≤ (1 / 2 : ℝ) - σ from hu]
    have hnorm : 1 + ‖(1 : ℂ) - u‖ ≤ 2 * (1 + ‖u‖) := by
      have hsub : ‖(1 : ℂ) - u‖ ≤ 1 + ‖u‖ := (norm_sub_le (1 : ℂ) u).trans (by simp)
      linarith [norm_nonneg u]
    have hpow : (1 + ‖(1 : ℂ) - u‖) ^ (1 + δ) ≤ (2 : ℝ) ^ (1 + δ) * (1 + ‖u‖) ^ (1 + δ) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith [norm_nonneg u])]
      exact Real.rpow_le_rpow (by linarith [norm_nonneg ((1 : ℂ) - u)]) hnorm (by linarith)
    calc ‖Cdual (1 - u)‖ ≤ Real.exp (Kd * (1 + ‖(1 : ℂ) - u‖) ^ (1 + δ)) := hbd (1 - u) h1
      _ ≤ Real.exp ((Kd * (2 : ℝ) ^ (1 + δ)) * (1 + ‖u‖) ^ (1 + δ)) := by
          apply Real.exp_le_exp.mpr; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hpow hKd
  have hleft : HasOrderAtMostOneOn C {u : ℂ | u.re ≤ (1 / 2 : ℝ) - σ} := by
    have hprod := hasOrderAtMostOneOn_mul hε hCd_refl
    intro δ hδ
    obtain ⟨K, hK, hbd⟩ := hprod δ hδ
    exact ⟨K, hK, fun u hu => by rw [hfe u hu]; exact hbd u hu⟩
  have hglob : HasOrderAtMostOneOn C Set.univ := by
    intro δ hδ
    obtain ⟨Kr, hKr, hbr⟩ := hright δ hδ
    obtain ⟨Kl, hKl, hbl⟩ := hleft δ hδ
    obtain ⟨Ks, hKs, hbs⟩ := hstrip δ hδ
    set K : ℝ := max Kr (max Kl Ks)
    have hK : 0 ≤ K := le_trans hKr (le_max_left _ _)
    refine ⟨K, hK, fun u _ => ?_⟩
    have hpow_nn : 0 ≤ (1 + ‖u‖) ^ (1 + δ) := Real.rpow_nonneg (by linarith [norm_nonneg u]) _
    by_cases hl : u.re ≤ (1 / 2 : ℝ) - σ
    · exact (hbl u hl).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hpow_nn))
    · by_cases hr : (1 / 2 : ℝ) + σ ≤ u.re
      · exact (hbr u hr).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn))
      · push Not at hl hr
        have hs : |u.re - (1 / 2 : ℝ)| ≤ σ := abs_le.mpr ⟨by linarith, by linarith⟩
        exact (hbs u hs).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hpow_nn))
  exact ⟨hright, hleft, hglob⟩

end BSDArtinCMRM.Proofs
