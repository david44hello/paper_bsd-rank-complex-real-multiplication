-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators

/-! ### Sections 5.2, 6.1 & 6.2 — Simplex Factorial Convolution, Row-Mask Crossings & Placewise Bracket Parameters

Self-contained pure-Mathlib proofs of three analytic/combinatorial steps feeding Sections 5–6:
1. **`lem_calibration_simplex_convolution`** (Lemma 5.2, `sc:calibration`, `TeX 3037–3046`):
   For all `a b : ℕ` and `R : ℝ` (modeling `R = (e - L u)_+`), proves the exact simplex-density
   convolution identity
   `∫ x in (0 : ℝ)..R, (x^a / a!) * ((R - x)^b / b!) = R^(a + b + 1) / (a + b + 1)!`
   by induction on `a` via integration by parts, specializing (`a = g - 1`, `b = g * p`) to the
   inductive step producing `R^{g(p+1)} / (g(p+1))!` from `x^{g-1}/(g-1)!` and `R^{gp}/(gp)!`.
2. **`lem_rm_row_crossing_pullback`** (Lemma 6.1, `lem:rm-row-crossing`, `TeX 3427–3441`):
   For any group `J`, commutative group `H`, homomorphism `π : J →* H`, row masks
   `Ω_a = {k ∈ J | π k = a⁻¹}`, and lift `f_v ∈ J` with `π f_v = σ_w`, proves the mask bijection
   `k ↦ f_v * k` from low `Ω_{σ_w * a}` to high `Ω_a` (with common receiver `σ_w * a = 1` when
   `σ_w = a⁻¹`; note `TeX 1753–1755` uses inverse arithmetic colours as slot labels, so left
   multiplication on `k` agrees with right multiplication on projected `H`-labels, not necessarily
   as maps on `J`). For finite `J, H` and surjective `π`, `lem_rm_row_mask_card` gives
   `|Ω_a| * |H| = |J|` relative to `J` (the additional index `n = [K : J]` gives mass `1/(nh)` in `K`).
3. **`prop_rm_placewise_bracket_parameters`** (Proposition 6.3, `prop:rm-placewise-return`,
   `TeX 3655–3727`):
   Given any `g`, `κ, a₀, a₁ > 0`, `l₀, n, N ≥ 1`, `D₁ > 0` (`D₁ = β R*/4` at `TeX 3620`), `p > 1`,
   and prescribed common loss `lam₀ > 0`, constructs positive parameters
   `(c_*, ξ, t, γ, δ', β, α, ε, ℓ, h', ρ, Q₀)` satisfying the displayed scalar parameter and error
   inequalities of Proposition 6.3 with `Φ(x) = x^g / (g! * κ)`, together with the eventual prime
   threshold `2 n N D₁ / (ρ log q) < γ Φ(t)` (`TeX 3712–3715`) and the combined `l₀²`-minor
   relative-gap bound (`TeX 3722–3727`). (Pre-return parameter ordering, transverse bounds on `ξ`,
   local error budget `α τ₀² / (10 n)` at `TeX 3669–3697`, and the cone/cut/minor estimates remain
   separate.) -/

/-- Base `a = 0` integral `∫ x in 0..R, (R - x)^b / b! = R^(b + 1) / (b + 1)!`. -/
lemma integral_sub_pow_div_factorial (b : ℕ) (R : ℝ) :
    ∫ x in (0 : ℝ)..R, (R - x) ^ b / (Nat.factorial b : ℝ) =
      R ^ (b + 1) / (Nat.factorial (b + 1) : ℝ) := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun y => y ^ b) R]
  simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero b)]
  rw [div_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- **Simplex-Density Convolution Identity (Lemma 5.2, `TeX 3032–3036`):**
For all `a b : ℕ` and `R : ℝ`,
`∫ x in (0 : ℝ)..R, (x ^ a / a!) * ((R - x) ^ b / b!) = R ^ (a + b + 1) / (a + b + 1)!`. -/
theorem lem_calibration_simplex_convolution (a : ℕ) :
    ∀ (b : ℕ) (R : ℝ),
      ∫ x in (0 : ℝ)..R, (x ^ a / (Nat.factorial a : ℝ)) * ((R - x) ^ b / (Nat.factorial b : ℝ)) =
        R ^ (a + b + 1) / (Nat.factorial (a + b + 1) : ℝ) := by
  induction a with
  | zero =>
    intro b R
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add]
    exact integral_sub_pow_div_factorial b R
  | succ a ih =>
    intro b R
    let u : ℝ → ℝ := fun x => x ^ (a + 1) / (Nat.factorial (a + 1) : ℝ)
    let u' : ℝ → ℝ := fun x => x ^ a / (Nat.factorial a : ℝ)
    let v : ℝ → ℝ := fun x => -((R - x) ^ (b + 1) / (Nat.factorial (b + 1) : ℝ))
    let v' : ℝ → ℝ := fun x => (R - x) ^ b / (Nat.factorial b : ℝ)
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt u (u' x) x := by
      intro x _
      have ha1_ne : ((a : ℝ) + 1) ≠ 0 := by positivity
      have hfac : (Nat.factorial (a + 1) : ℝ) = ((a : ℝ) + 1) * (Nat.factorial a : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have h1 : HasDerivAt (fun t : ℝ => t ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * x ^ a) x :=
        hasDerivAt_pow (a + 1) x
      have h2 := h1.div_const (Nat.factorial (a + 1) : ℝ)
      convert h2 using 1
      dsimp only [u']
      rw [hfac, Nat.cast_add, Nat.cast_one]
      field_simp [ha1_ne]
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt v (v' x) x := by
      intro x _
      have hb1_ne : ((b : ℝ) + 1) ≠ 0 := by positivity
      have hfac : (Nat.factorial (b + 1) : ℝ) = ((b : ℝ) + 1) * (Nat.factorial b : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hsub : HasDerivAt (fun t : ℝ => R - t) (-1 : ℝ) x := by
        simpa using (hasDerivAt_id x).const_sub R
      have hpow : HasDerivAt (fun t : ℝ => (R - t) ^ (b + 1))
          (((b + 1 : ℕ) : ℝ) * (R - x) ^ b * (-1)) x :=
        (hasDerivAt_pow (b + 1) (R - x)).comp x hsub
      have hdiv := (hpow.div_const (Nat.factorial (b + 1) : ℝ)).neg
      convert hdiv using 1
      dsimp only [v']
      rw [hfac, Nat.cast_add, Nat.cast_one]
      field_simp [hb1_ne]
    have hu'_int : IntervalIntegrable u' MeasureTheory.volume 0 R :=
      ((continuous_pow a).div_const _).intervalIntegrable 0 R
    have hv'_int : IntervalIntegrable v' MeasureTheory.volume 0 R :=
      (((continuous_const.sub continuous_id).pow b).div_const _).intervalIntegrable 0 R
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    change ∫ x in (0 : ℝ)..R, u x * v' x = _
    rw [hibp]
    have hbdry : u R * v R - u 0 * v 0 = 0 := by
      simp [u, v, sub_self, zero_pow (Nat.succ_ne_zero _)]
    rw [hbdry, zero_sub]
    have hneg : (∫ x in (0 : ℝ)..R, u' x * v x) =
        -(∫ x in (0 : ℝ)..R, u' x * ((R - x) ^ (b + 1) / (Nat.factorial (b + 1) : ℝ))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp [v]
    rw [hneg, neg_neg, ih (b + 1) R]
    have hexp : a + (b + 1) + 1 = a + 1 + b + 1 := by omega
    rw [hexp]

/-- **Lemma 5.2 Inductive Simplex-Density Step (`g ≥ 1`, `p : ℕ`):**
Integrating `x^{g-1}/(g-1)!` against `(R - x)^{gp}/(gp)!` on `[0, R]` gives `R^{g(p+1)}/(g(p+1))!`. -/
theorem lem_calibration_simplex_step {g : ℕ} (hg : 0 < g) (p : ℕ) (R : ℝ) :
    ∫ x in (0 : ℝ)..R,
      (x ^ (g - 1) / (Nat.factorial (g - 1) : ℝ)) *
        ((R - x) ^ (g * p) / (Nat.factorial (g * p) : ℝ)) =
      R ^ (g * (p + 1)) / (Nat.factorial (g * (p + 1)) : ℝ) := by
  have h := lem_calibration_simplex_convolution (g - 1) (g * p) R
  have hexp : g - 1 + g * p + 1 = g * (p + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rwa [hexp] at h

/-- **Lemma 6.1 (`lem:rm-row-crossing`, `TeX 3427–3441`) Row-Mask Bijection:**
For any group `J`, commutative group `H`, homomorphism `π : J →* H`, row masks
`Ω a = {k : J | π k = a⁻¹}`, and lift `f_v : J` with `π f_v = σ_w`:
1. Left multiplication `k ↦ f_v * k` gives a mask bijection from low `Ω (σ_w * a)` to high `Ω a`
   (matching the projected `H`-label action; note `TeX 1753–1755` uses inverse colours on slots);
2. When `σ_w = a⁻¹`, the receiving row is `σ_w * a = 1` (common receiver `Ω 1`). -/
theorem lem_rm_row_crossing_pullback
    {J H : Type*} [Group J] [CommGroup H]
    (π : J →* H) (f_v : J) (σ_w a : H) (hπ : π f_v = σ_w) :
    let Ω : H → Set J := fun b => { k : J | π k = b⁻¹ }
    (Set.BijOn (fun k => f_v * k) (Ω (σ_w * a)) (Ω a)) ∧
    (σ_w = a⁻¹ → σ_w * a = 1) := by
  intro Ω
  refine ⟨⟨?_, ?_, ?_⟩, fun h => by rw [h, inv_mul_cancel]⟩
  · intro k hk
    change π (f_v * k) = a⁻¹
    have hk' : π k = (σ_w * a)⁻¹ := hk
    rw [map_mul, hπ, hk', mul_inv_rev, mul_comm a⁻¹ σ_w⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
  · intro k₁ _ k₂ _ heq
    exact mul_left_cancel heq
  · intro y hy
    refine ⟨f_v⁻¹ * y, ?_, mul_inv_cancel_left f_v y⟩
    change π (f_v⁻¹ * y) = (σ_w * a)⁻¹
    have hy' : π y = a⁻¹ := hy
    rw [map_mul, map_inv, hπ, hy', mul_inv_rev, mul_comm a⁻¹ σ_w⁻¹]

/-- For finite `J, H` and surjective `π : J →* H`, every row mask `Ω a = {k : J | π k = a⁻¹}`
has cardinality relative to `J` satisfying `|Ω a| * |H| = |J|` (with the additional index
`n = [K : J]` giving mass `1 / (n * h)` in `K`). -/
theorem lem_rm_row_mask_card
    {J H : Type*} [Group J] [Group H] [Fintype J] [Fintype H] [DecidableEq H]
    (π : J →* H) (hsurj : Function.Surjective π) (a : H) :
    (Finset.univ.filter fun k : J => π k = a⁻¹).card * Fintype.card H = Fintype.card J := by
  classical
  have hfib : ∀ b : H, (Finset.univ.filter fun k : J => π k = b).card =
      (Finset.univ.filter fun k : J => π k = a⁻¹).card := by
    intro b
    obtain ⟨j₀, hj₀⟩ := hsurj (b * a)
    refine Finset.card_bij (fun k _ => j₀⁻¹ * k) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, map_inv, hj₀, hk.2]
      group
    · intro k₁ _ k₂ _ heq
      exact mul_left_cancel heq
    · intro k hk
      rw [Finset.mem_filter] at hk
      refine ⟨j₀ * k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left j₀ k⟩
      rw [map_mul, hj₀, hk.2, mul_assoc, mul_inv_cancel, mul_one]
  have hsum : ∑ b : H, (Finset.univ.filter fun k : J => π k = b).card = Fintype.card J := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ)
      (fun k _ => Finset.mem_univ (π k))).symm
  simp_rw [hfib] at hsum
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum
  exact hsum

/-- Algebraic gap bound helper for Proposition 6.3 (`TeX 3708–3712`). -/
lemma placewise_minor_gap_bound {l₀ : ℕ} (hl₀ : 0 < l₀) {v γ α lam₀ : ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hγ_small : γ ≤ 1 / 1000)
    (hγ_lam : γ ≤ lam₀ / (18 * (l₀ : ℝ) ^ 2)) (hlam₀ : 0 < lam₀)
    (hα : α = γ ^ 2 * v / 200) :
    (l₀ : ℝ) ^ 2 * (1 - ((1 - 11 * γ) * v - α / 10) / ((1 + 5 * γ) * v)) < lam₀ := by
  have hl₀R : (0 : ℝ) < (l₀ : ℝ) := Nat.cast_pos.mpr hl₀
  have hden_pos : 0 < (1 + 5 * γ) * v := mul_pos (by linarith) hv
  have hsimp : 1 - ((1 - 11 * γ) * v - α / 10) / ((1 + 5 * γ) * v) =
      (16 * γ * v + α / 10) / ((1 + 5 * γ) * v) := by
    field_simp [hden_pos.ne']; ring
  rw [hsimp]
  have hα_bound : α / 10 < γ * v := by
    rw [hα]
    have hsq : γ ^ 2 ≤ γ := by nlinarith
    nlinarith
  have hfrac : (16 * γ * v + α / 10) / ((1 + 5 * γ) * v) < 17 * γ := by
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have hmul : (l₀ : ℝ) ^ 2 * ((16 * γ * v + α / 10) / ((1 + 5 * γ) * v)) <
      (l₀ : ℝ) ^ 2 * (17 * γ) :=
    mul_lt_mul_of_pos_left hfrac (sq_pos_of_pos hl₀R)
  have hfinal : (l₀ : ℝ) ^ 2 * (17 * γ) ≤ 17 / 18 * lam₀ := by
    have h1 := mul_le_mul_of_nonneg_left hγ_lam (show 0 ≤ 17 * (l₀ : ℝ) ^ 2 by positivity)
    have heq : 17 * (l₀ : ℝ) ^ 2 * (lam₀ / (18 * (l₀ : ℝ) ^ 2)) = 17 / 18 * lam₀ := by
      field_simp [hl₀R.ne']
    linarith
  linarith

/-- **Proposition 6.3 (`prop:rm-placewise-return`, `TeX 3655–3727`) Constructive Parameter & `l₀²`-Minor Gap Theorem:**
Given fixed `g`, `κ, a₀, a₁ > 0`, `l₀, n, N ≥ 1`, `D₁ > 0`, `p > 1`, and prescribed common loss
`lam₀ > 0`, with `Φ(x) = x^g / (g! * κ)`, constructs positive real parameters
`(c_*, ξ, t, γ, δ', β, α, ε, ℓ, h', ρ, Q₀)` satisfying the displayed scalar parameter and error
inequalities of Proposition 6.3 AND proves:
1. Eventual prime error bound (`TeX 3712–3715`): `∀ q > Q₀, 2 * n * N * D₁ / (ρ * Real.log q) < γ * Φ(t)`;
2. Total `l₀²`-minor relative-gap bound (`TeX 3722–3727`):
   `(l₀ : ℝ)^2 * (1 - ((1 - 11 * γ) * Φ(t) - α / 10) / ((1 + 5 * γ) * Φ(t))) < lam₀`.
(Pre-return choices, transverse bounds on `ξ`, local error budget `α τ₀² / (10 n)` at `TeX 3669–3697`,
and the cone/cut/minor estimates leading to the gap remain separate.) -/
theorem prop_rm_placewise_bracket_parameters
    {g l₀ n N : ℕ} (hl₀ : 0 < l₀) (hn : 0 < n) (hN : 0 < N)
    {κ a₀ a₁ D₁ p lam₀ : ℝ}
    (hκ : 0 < κ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hD₁ : 0 < D₁) (hp : 1 < p)
    (hlam₀ : 0 < lam₀) :
    let Φ : ℝ → ℝ := fun x => x ^ g / ((Nat.factorial g : ℝ) * κ)
    ∃ (c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ : ℝ),
      0 < c_star ∧ 0 < ξ ∧ 0 < t ∧ 0 < γ ∧ 0 < δ' ∧ δ' < 1 / 20 ∧
      0 < β ∧ 0 < α ∧ 0 < ε ∧ 0 < ℓ ∧ 0 < h' ∧ h' < ℓ ∧ 0 < ρ ∧ 1 < Q₀ ∧
      -- Coupled parameter inequalities (TeX 3657–3677)
      t < c_star / 12 ∧
      (l₀ : ℝ) * a₁ * c_star < 1 ∧
      (l₀ : ℝ) ^ 2 * c_star + 2 * ξ + 2 * t < 1 / 10 ∧
      a₁ * ((l₀ : ℝ) ^ 2 * c_star + t) < 1 / 4 ∧
      (1 - γ) * Φ t ≤ Φ ((1 - δ') * t) ∧
      ((1 + γ) / (1 - γ)) * Φ ((1 + 5 * δ') * t) ≤ (1 + 5 * γ) * Φ t ∧
      2 * β / a₀ < δ' * t / 4 ∧
      α < γ ^ 2 * Φ t / 100 ∧
      ε * (1 + 4 / β) < min (α / 100) (β / 4) ∧
      Real.exp ℓ - 1 < α * ((1 / 2) * Φ (β / a₀)) / 100 ∧
      h' * Real.log p < 1 / 4 ∧
      ρ < min t (γ * h') ∧
      -- Eventual prime error & combined l₀²-minor gap bound (TeX 3695–3712)
      (∀ q : ℝ, Q₀ < q → 2 * (n : ℝ) * (N : ℝ) * D₁ / (ρ * Real.log q) < γ * Φ t) ∧
      (l₀ : ℝ) ^ 2 * (1 - ((1 - 11 * γ) * Φ t - α / 10) / ((1 + 5 * γ) * Φ t)) < lam₀ := by
  intro Φ
  have hl₀R : (0 : ℝ) < (l₀ : ℝ) := Nat.cast_pos.mpr hl₀
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hfac_pos : (0 : ℝ) < (Nat.factorial g : ℝ) * κ :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos g)) hκ
  have hΦ_pos : ∀ x : ℝ, 0 < x → 0 < Φ x := fun x hx => div_pos (pow_pos hx g) hfac_pos
  have hΦ_mul : ∀ s x : ℝ, Φ (s * x) = s ^ g * Φ x := fun s x => by
    dsimp only [Φ]; rw [mul_pow, mul_div_assoc]
  -- Parameter choices in exact dependency order:
  let c_star : ℝ := min (1 / (2 * (l₀ : ℝ) * a₁))
    (min (1 / (20 * (l₀ : ℝ) ^ 2)) (1 / (8 * a₁ * (l₀ : ℝ) ^ 2)))
  have hc_pos : 0 < c_star := by
    dsimp only [c_star]; positivity
  have hc1 : c_star ≤ 1 / (2 * (l₀ : ℝ) * a₁) := min_le_left _ _
  have hc2 : c_star ≤ 1 / (20 * (l₀ : ℝ) ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c_star ≤ 1 / (8 * a₁ * (l₀ : ℝ) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  let t : ℝ := min (c_star / 24) (min (1 / 80) (1 / (16 * a₁)))
  have ht_pos : 0 < t := by
    dsimp only [t]; positivity
  have ht1 : t ≤ c_star / 24 := min_le_left _ _
  have ht2 : t ≤ 1 / 80 := (min_le_right _ _).trans (min_le_left _ _)
  have ht3 : t ≤ 1 / (16 * a₁) := (min_le_right _ _).trans (min_le_right _ _)
  let ξ : ℝ := 1 / 100
  have hξ_pos : 0 < ξ := by norm_num
  have hv_pos : 0 < Φ t := hΦ_pos t ht_pos
  let γ : ℝ := min (1 / 1000) (lam₀ / (18 * (l₀ : ℝ) ^ 2))
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; positivity
  have hγ_le_small : γ ≤ 1 / 1000 := min_le_left _ _
  have hγ_le_lam : γ ≤ lam₀ / (18 * (l₀ : ℝ) ^ 2) := min_le_right _ _
  have h1mγ_pos : 0 < 1 - γ := by linarith
  -- Choose δ' ∈ (0, 1/20) via continuity at 0 of x ↦ (1 - x)^g and x ↦ ((1+γ)/(1-γ))*(1+5x)^g.
  have hcont1 : Continuous (fun x : ℝ => (1 - x) ^ g) :=
    (continuous_const.sub continuous_id).pow g
  have hcont2 : Continuous (fun x : ℝ => ((1 + γ) / (1 - γ)) * (1 + 5 * x) ^ g) :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).pow g)
  have hlim1 : Filter.Tendsto (fun x : ℝ => (1 - x) ^ g) (nhds (0 : ℝ)) (nhds 1) := by
    simpa using hcont1.tendsto (0 : ℝ)
  have hlim2 : Filter.Tendsto (fun x : ℝ => ((1 + γ) / (1 - γ)) * (1 + 5 * x) ^ g)
      (nhds (0 : ℝ)) (nhds ((1 + γ) / (1 - γ))) := by
    simpa using hcont2.tendsto (0 : ℝ)
  have hlt1 : (1 - γ : ℝ) < 1 := by linarith
  have hlt2 : (1 + γ) / (1 - γ) < 1 + 5 * γ := by
    rw [div_lt_iff₀ h1mγ_pos]
    nlinarith
  have hev1 : ∀ᶠ x in nhds (0 : ℝ), 1 - γ < (1 - x) ^ g :=
    hlim1.eventually (Ioi_mem_nhds hlt1)
  have hev2 : ∀ᶠ x in nhds (0 : ℝ), ((1 + γ) / (1 - γ)) * (1 + 5 * x) ^ g < 1 + 5 * γ :=
    hlim2.eventually (Iio_mem_nhds hlt2)
  have hev3 : ∀ᶠ x in nhds (0 : ℝ), x < 1 / 20 :=
    (continuous_id.tendsto (0 : ℝ)).eventually (Iio_mem_nhds (by norm_num))
  have hev_all : ∀ᶠ x in nhds (0 : ℝ),
      1 - γ < (1 - x) ^ g ∧ ((1 + γ) / (1 - γ)) * (1 + 5 * x) ^ g < 1 + 5 * γ ∧ x < 1 / 20 :=
    hev1.and (hev2.and hev3)
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨rδ, hrδ_pos, hrδ⟩ := hev_all
  let δ' : ℝ := min (rδ / 2) (1 / 40)
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; positivity
  have hδ'_dist : dist δ' 0 < rδ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ'_pos]
    have : δ' ≤ rδ / 2 := min_le_left _ _
    linarith
  obtain ⟨hδ'_1, hδ'_2, hδ'_lt20⟩ := hrδ hδ'_dist
  -- Remaining parameters:
  let β : ℝ := δ' * t * a₀ / 16
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  let τ₀ : ℝ := (1 / 2) * Φ (β / a₀)
  have hτ₀_pos : 0 < τ₀ := mul_pos (by norm_num) (hΦ_pos _ (div_pos hβ_pos ha₀))
  let α : ℝ := γ ^ 2 * Φ t / 200
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  let ε : ℝ := min (α / 100) (β / 4) / (2 * (1 + 4 / β))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  let ℓ : ℝ := Real.log (1 + α * τ₀ / 200)
  have hℓ_pos : 0 < ℓ := Real.log_pos (by linarith [mul_pos hα_pos hτ₀_pos])
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp
  let h' : ℝ := min (ℓ / 2) (1 / (8 * Real.log p))
  have hh'_pos : 0 < h' := by dsimp only [h']; positivity
  let ρ : ℝ := min (t / 2) (γ * h' / 2)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  let Q₀ : ℝ := Real.exp (2 * (n : ℝ) * (N : ℝ) * D₁ / (ρ * γ * Φ t))
  have hQ₀_gt1 : 1 < Q₀ := Real.one_lt_exp_iff.mpr (by positivity)
  refine ⟨c_star, ξ, t, γ, δ', β, α, ε, ℓ, h', ρ, Q₀,
    hc_pos, hξ_pos, ht_pos, hγ_pos, hδ'_pos, hδ'_lt20, hβ_pos, hα_pos, hε_pos, hℓ_pos,
    hh'_pos, ?_, hρ_pos, hQ₀_gt1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- h' < ℓ
    have : h' ≤ ℓ / 2 := min_le_left _ _
    linarith
  · -- t < c_star / 12
    linarith
  · -- l₀ * a₁ * c_star < 1
    have hmul : (l₀ : ℝ) * a₁ * c_star ≤ (l₀ : ℝ) * a₁ * (1 / (2 * (l₀ : ℝ) * a₁)) :=
      mul_le_mul_of_nonneg_left hc1 (by positivity)
    have heq : (l₀ : ℝ) * a₁ * (1 / (2 * (l₀ : ℝ) * a₁)) = 1 / 2 := by
      field_simp [hl₀R.ne', ha₁.ne']
    linarith
  · -- l₀² * c_star + 2 * ξ + 2 * t < 1/10
    have hmul : (l₀ : ℝ) ^ 2 * c_star ≤ (l₀ : ℝ) ^ 2 * (1 / (20 * (l₀ : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hc2 (by positivity)
    have heq : (l₀ : ℝ) ^ 2 * (1 / (20 * (l₀ : ℝ) ^ 2)) = 1 / 20 := by
      field_simp [hl₀R.ne']
    linarith
  · -- a₁ * (l₀² * c_star + t) < 1/4
    have hmul1 : a₁ * ((l₀ : ℝ) ^ 2 * c_star) ≤ a₁ * ((l₀ : ℝ) ^ 2 * (1 / (8 * a₁ * (l₀ : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc3 (by positivity)) ha₁.le
    have heq1 : a₁ * ((l₀ : ℝ) ^ 2 * (1 / (8 * a₁ * (l₀ : ℝ) ^ 2))) = 1 / 8 := by
      field_simp [hl₀R.ne', ha₁.ne']
    have hmul2 : a₁ * t ≤ a₁ * (1 / (16 * a₁)) := mul_le_mul_of_nonneg_left ht3 ha₁.le
    have heq2 : a₁ * (1 / (16 * a₁)) = 1 / 16 := by field_simp [ha₁.ne']
    linarith
  · -- (1 - γ) * Φ t ≤ Φ ((1 - δ') * t)
    rw [hΦ_mul]
    exact mul_le_mul_of_nonneg_right hδ'_1.le hv_pos.le
  · -- ((1 + γ)/(1 - γ)) * Φ ((1 + 5*δ')*t) ≤ (1 + 5*γ) * Φ t
    rw [hΦ_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ'_2.le hv_pos.le
  · -- 2 * β / a₀ < δ' * t / 4
    have heq : 2 * β / a₀ = δ' * t / 8 := by
      dsimp only [β]; field_simp [ha₀.ne']; ring
    rw [heq]; linarith [mul_pos hδ'_pos ht_pos]
  · -- α < γ^2 * Φ t / 100
    dsimp only [α]; linarith [mul_pos (sq_pos_of_pos hγ_pos) hv_pos]
  · -- ε * (1 + 4 / β) < min (α / 100) (β / 4)
    have hden : 0 < 1 + 4 / β := by positivity
    have heq : ε * (1 + 4 / β) = min (α / 100) (β / 4) / 2 := by
      dsimp only [ε]; field_simp [hden.ne']
    rw [heq]
    have hm : 0 < min (α / 100) (β / 4) := lt_min (by positivity) (by positivity)
    linarith
  · -- exp ℓ - 1 < α * τ₀ / 100
    have h1 : 0 < 1 + α * τ₀ / 200 := by positivity
    change Real.exp (Real.log (1 + α * τ₀ / 200)) - 1 < α * τ₀ / 100
    rw [Real.exp_log h1]
    linarith [mul_pos hα_pos hτ₀_pos]
  · -- h' * log p < 1/4
    have hh2 : h' ≤ 1 / (8 * Real.log p) := min_le_right _ _
    have hmul : h' * Real.log p ≤ (1 / (8 * Real.log p)) * Real.log p :=
      mul_le_mul_of_nonneg_right hh2 hlogp_pos.le
    have heq : (1 / (8 * Real.log p)) * Real.log p = 1 / 8 := by field_simp [hlogp_pos.ne']
    linarith
  · -- ρ < min t (γ * h')
    refine lt_min ?_ ?_
    · have : ρ ≤ t / 2 := min_le_left _ _; linarith
    · have : ρ ≤ γ * h' / 2 := min_le_right _ _; linarith [mul_pos hγ_pos hh'_pos]
  · -- ∀ q > Q₀, 2 * n * N * D₁ / (ρ * log q) < γ * Φ t
    intro q hq
    have hq_pos : 0 < q := lt_trans (by linarith) hq
    have hlog_gt : 2 * (n : ℝ) * (N : ℝ) * D₁ / (ρ * γ * Φ t) < Real.log q := by
      have h1 := Real.log_lt_log (by linarith : (0 : ℝ) < Q₀) hq
      rwa [Real.log_exp] at h1
    have hlogq_pos : 0 < Real.log q := lt_trans (by positivity) hlog_gt
    rw [div_lt_iff₀ (mul_pos hρ_pos hlogq_pos)]
    have h2 := (div_lt_iff₀ (by positivity : 0 < ρ * γ * Φ t)).mp hlog_gt
    linarith
  · -- l₀² * (1 - ((1 - 11*γ)*Φ t - α/10)/((1 + 5*γ)*Φ t)) < lam₀
    exact placewise_minor_gap_bound hl₀ hv_pos hγ_pos hγ_le_small hγ_le_lam hlam₀ rfl

end BSDArtinCMRM.Proofs
