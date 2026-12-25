-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Proofs.DirectionsDescent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Filter.AtTopBot.Tendsto

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Classical

/-! ### Section 6 (`Proposition 6.4`, `TeX 3745–3886`): Geometric Support, Binary Form, Field of Definition, & Relation Cutoff

Pure-Mathlib formalization of the four remaining arithmetic/combinatorial pillars of
**Proposition 6.4** (`prop:rm-lower-bound`, `TeX 3745–3886`):
1. **Modified-Slope Prefix Cut Rank Bound (`TeX 3751–3760`):**
   - `prop64_prefix_cut_rank_bound`: reverse-Markov lower bound proving that for any finite
     non-empty set of nonpositive slopes `s_i ≤ 0` with average
     `≥ -(2β + ε + 4ε/β) D_1 b` (`ε + 4ε/β ≤ β / 4`), the prefix subset
     `S = {i | s_i ≥ -4β D_1 b}` has cardinality fraction **at least `7 / 16`**.
2. **Binary-Form Prime-Sum Positivity (`TeX 3790–3798`):**
   - `prop64_binary_form_prime_sum_positivity`: for `a_1 > 0`, `N ≥ 1`, `ρ > 0`, and
     `b' = ⌈10 N / ρ⌉`, proves the exact positive drift
     `0.98 * ρ / (a_1 * b' * N) - 2 / (a_1 * (b')²) ≥ (39 / 5) / (a_1 * (b')²) > 0`,
     and shows that if `∑_{q ∈ Q_n} (log q / q) → +∞`, any threshold is exceeded by a finite
     prime collection.
3. **Field-of-Definition `0.98 · h · d` Degree-One Place Count & `d = 1` Wiring (`TeX 3826–3850`):**
   - `prop64_field_of_def_deg_one_count`: from `∑_{v'} f(v') = h · d`, `0 ≤ κ(v') ≤ 1`,
     `κ(v') = 0` for `f(v') > 1`, and weighted average `≥ 98 / 100`, proves
     `#{v' | f(v') = 1} ≥ (98 / 100) * h * d`.
   - `prop64_field_of_def_forces_d_eq_one`: wires `prop64_field_of_def_deg_one_count` directly
     into `prop_lower_bound_field_and_relation_proof` (i.e. `prop_lower_bound_field_and_relation`)
     to conclude `d = 1`.
4. **Relation Cutoff `h_rel` & Cauchy–Schwarz Check (`TeX 3865–3880`):**
   - `prop64_relation_cutoff_and_cauchy_schwarz`: for `C_0 = 4 (g + 1) (g + 2)` and
     `h_rel(M_0) = 2 ⌊M_0 / (4 C_0 a_2 V)⌋`, proves the effective threshold for `h_rel > 4 s_0 e_N`,
     the uniform upper bound `h_rel * (2 C_0 a_2 V) ≤ M_0`, and Cauchy–Schwarz
     `∑ |τ(v_{i,a})| ≤ √s_0 √(∑ |τ(v_{i,a})|²)` at every real embedding `τ`.
-/

/-! ### Part 1: Modified-Slope Prefix Cut Rank Bound (`TeX 3751–3760`) -/

/-- **Proposition 6.4 Modified-Slope Prefix Cut Rank Bound (`TeX 3751–3760`):**
For a finite non-empty set `T` of nonpositive slope values `s_i ≤ 0` with average at least
`-(2β + ε + 4ε/β) D_1 b` (`β, D_1, b > 0`, `ε ≥ 0`, `ε + 4ε/β ≤ β / 4`), reverse Markov forces
the prefix cut `S = {i ∈ T | s_i ≥ -4β D_1 b}` to have cardinality at least `(7 / 16) · |T|`. -/
theorem prop64_prefix_cut_rank_bound
    {α : Type*} (T : Finset α) (hT : T.Nonempty)
    (s : α → ℝ) (hs_le : ∀ i ∈ T, s i ≤ 0)
    (β D1 b ε : ℝ) (hβ : 0 < β) (hD1 : 0 < D1) (hb : 0 < b) (_hε : 0 ≤ ε)
    (hε_small : ε + 4 * ε / β ≤ β / 4)
    (havg : -(2 * β + ε + 4 * ε / β) * D1 * b ≤ ((T.card : ℝ)⁻¹) * ∑ i ∈ T, s i) :
    let S := T.filter (fun i => -(4 * β * D1 * b) ≤ s i)
    (7 / 16 : ℝ) * (T.card : ℝ) ≤ (S.card : ℝ) ∧
    (7 / 16 : ℝ) ≤ (S.card : ℝ) / (T.card : ℝ) := by
  intro S
  set Tbad := T.filter (fun i => ¬(-(4 * β * D1 * b) ≤ s i))
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hcard_sum : (S.card : ℝ) + (Tbad.card : ℝ) = (T.card : ℝ) := by
    simpa [S, Tbad] using
      (Finset.sum_filter_add_sum_filter_not T (fun i => -(4 * β * D1 * b) ≤ s i)
        (fun _ => (1 : ℝ)))
  have hsum_split : ∑ i ∈ T, s i = (∑ i ∈ S, s i) + (∑ i ∈ Tbad, s i) :=
    (Finset.sum_filter_add_sum_filter_not T (fun i => -(4 * β * D1 * b) ≤ s i) s).symm
  have hS_nonpos : ∑ i ∈ S, s i ≤ 0 :=
    Finset.sum_nonpos fun i hi => hs_le i (Finset.mem_filter.mp hi).1
  have hTbad_upper : ∑ i ∈ Tbad, s i ≤ (Tbad.card : ℝ) * (-(4 * β * D1 * b)) := by
    calc ∑ i ∈ Tbad, s i
        ≤ ∑ _i ∈ Tbad, (-(4 * β * D1 * b)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hlt := not_le.mp (Finset.mem_filter.mp hi).2
          exact le_of_lt hlt
      _ = (Tbad.card : ℝ) * (-(4 * β * D1 * b)) := by simp
  have hsum_upper : ∑ i ∈ T, s i ≤ -(4 * β * D1 * b) * (Tbad.card : ℝ) := by
    linarith
  have hD1b_pos : 0 < D1 * b := mul_pos hD1 hb
  have hβD1b_pos : 0 < β * D1 * b := by
    have := mul_pos hβ hD1b_pos
    linarith
  have hsum_lower : -((9 / 4 : ℝ) * β * D1 * b) * (T.card : ℝ) ≤ ∑ i ∈ T, s i := by
    have h1 : -(2 * β + ε + 4 * ε / β) * D1 * b * (T.card : ℝ) ≤ ∑ i ∈ T, s i := by
      have hmul := mul_le_mul_of_nonneg_right havg (le_of_lt hT_pos)
      have hcancel : ((T.card : ℝ)⁻¹) * (∑ i ∈ T, s i) * (T.card : ℝ) = ∑ i ∈ T, s i := by
        field_simp [ne_of_gt hT_pos]
      linarith
    have h2 : -((9 / 4 : ℝ) * β * D1 * b) ≤ -(2 * β + ε + 4 * ε / β) * D1 * b := by
      nlinarith
    have h3 : -((9 / 4 : ℝ) * β * D1 * b) * (T.card : ℝ) ≤
        -(2 * β + ε + 4 * ε / β) * D1 * b * (T.card : ℝ) :=
      mul_le_mul_of_nonneg_right h2 (le_of_lt hT_pos)
    linarith
  have hTbad_le : (Tbad.card : ℝ) ≤ (9 / 16 : ℝ) * (T.card : ℝ) := by
    have hcomb : -((9 / 4 : ℝ) * β * D1 * b) * (T.card : ℝ) ≤
        -(4 * β * D1 * b) * (Tbad.card : ℝ) := le_trans hsum_lower hsum_upper
    nlinarith
  have hS_ge : (7 / 16 : ℝ) * (T.card : ℝ) ≤ (S.card : ℝ) := by linarith
  refine ⟨hS_ge, ?_⟩
  rw [le_div_iff₀ hT_pos]
  exact hS_ge

/-! ### Part 2: Binary-Form Prime-Sum Positivity (`TeX 3790–3798`) -/

/-- **Proposition 6.4 Binary-Form Prime-Sum Positivity (`TeX 3790–3798`):**
For `a_1 > 0`, `N ≥ 1`, `ρ > 0`, and `b' = ⌈10 N / ρ⌉₊`:
1. The drift coefficient satisfies
   `0.98 * ρ / (a_1 * b' * N) - 2 / (a_1 * (b')²) ≥ (39 / 5) / (a_1 * (b')²) > 0`;
2. If a sequence of finite prime sets `Q_n` has divergent sum `∑_{q ∈ Q_n} (log q / q) → +∞`,
   then for every threshold `T : ℝ` there exists `n` whose weighted prime sum exceeds `T`. -/
theorem prop64_binary_form_prime_sum_positivity
    (a1 N ρ : ℝ) (ha1 : 0 < a1) (hN : 1 ≤ N) (hρ : 0 < ρ) :
    let b' : ℝ := (Nat.ceil (10 * N / ρ) : ℝ)
    let drift : ℝ := (98 / 100 : ℝ) * ρ / (a1 * b' * N) - 2 / (a1 * b' ^ 2)
    (39 / 5 : ℝ) / (a1 * b' ^ 2) ≤ drift ∧
    0 < drift ∧
    (∀ (Q : ℕ → Finset ℕ),
      Filter.Tendsto (fun n => ∑ q ∈ Q n, Real.log (q : ℝ) / (q : ℝ))
        Filter.atTop Filter.atTop →
      ∀ T : ℝ, ∃ n : ℕ, T < drift * ∑ q ∈ Q n, Real.log (q : ℝ) / (q : ℝ)) := by
  intro b' drift
  have hN_pos : 0 < N := by linarith
  have hb'_ge : 10 * N / ρ ≤ b' := Nat.le_ceil (10 * N / ρ)
  have hb'_pos : 0 < b' := lt_of_lt_of_le (div_pos (by linarith) hρ) hb'_ge
  have hρb' : 10 * N ≤ ρ * b' := by
    have := (div_le_iff₀ hρ).mp hb'_ge
    linarith
  have hden_pos : 0 < a1 * b' ^ 2 * N := by positivity
  have hdrift_eq : drift = ((98 / 100 : ℝ) * (ρ * b') - 2 * N) / (a1 * b' ^ 2 * N) := by
    simp only [drift]
    field_simp [ne_of_gt ha1, ne_of_gt hb'_pos, ne_of_gt hN_pos]
  have hnum_ge : (39 / 5 : ℝ) * N ≤ (98 / 100 : ℝ) * (ρ * b') - 2 * N := by
    linarith
  have hdrift_ge : (39 / 5 : ℝ) / (a1 * b' ^ 2) ≤ drift := by
    rw [hdrift_eq]
    have hdiv := div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_pos)
    have hlhs : (39 / 5 : ℝ) * N / (a1 * b' ^ 2 * N) = (39 / 5 : ℝ) / (a1 * b' ^ 2) := by
      field_simp [ne_of_gt ha1, ne_of_gt hb'_pos, ne_of_gt hN_pos]
    rwa [hlhs] at hdiv
  have hdrift_pos : 0 < drift := lt_of_lt_of_le (by positivity) hdrift_ge
  refine ⟨hdrift_ge, hdrift_pos, ?_⟩
  intro Q hQ_top T
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      T / drift < ∑ q ∈ Q n, Real.log (q : ℝ) / (q : ℝ) :=
    hQ_top.eventually (Filter.eventually_gt_atTop (T / drift))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨n, ?_⟩
  have hmul := mul_lt_mul_of_pos_left hn hdrift_pos
  have hcancel : drift * (T / drift) = T := mul_div_cancel₀ T (ne_of_gt hdrift_pos)
  linarith

/-! ### Part 3: Field-of-Definition `0.98 · h · d` Degree-One Count & `d = 1` Wiring (`TeX 3826–3850`) -/

/-- **Proposition 6.4 Field-of-Definition Degree-One Place Count (`TeX 3826–3844`):**
For a finite fiber `P_w` of places `v' | w` with positive integer degrees `f(v') ≥ 1` summing to
`h · d`, local kernel fractions `0 ≤ κ(v') ≤ 1` vanishing whenever `f(v') > 1`, and weighted
average `(h · d)⁻¹ ∑_{v'} f(v') κ(v') ≥ 98 / 100`, the number of degree-one places in `P_w`
satisfies `#{v' ∈ P_w | f(v') = 1} ≥ (98 / 100) · h · d`. -/
theorem prop64_field_of_def_deg_one_count
    {β : Type*} (P_w : Finset β) (h d : ℕ) (hh : 1 ≤ h) (hd : 1 ≤ d)
    (f : β → ℕ) (hf_pos : ∀ v ∈ P_w, 1 ≤ f v) (_hf_sum : ∑ v ∈ P_w, f v = h * d)
    (κ : β → ℝ) (hκ_bounds : ∀ v ∈ P_w, 0 ≤ κ v ∧ κ v ≤ 1)
    (hκ_vanish : ∀ v ∈ P_w, 1 < f v → κ v = 0)
    (havg : (98 / 100 : ℝ) ≤ (((h * d : ℕ) : ℝ)⁻¹) * ∑ v ∈ P_w, (f v : ℝ) * κ v) :
    (98 / 100 : ℝ) * (h : ℝ) * (d : ℝ) ≤ ((P_w.filter (fun v => f v = 1)).card : ℝ) := by
  have hhd_pos : (0 : ℝ) < ((h * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hh hd
  have hsum_lower : (98 / 100 : ℝ) * (h : ℝ) * (d : ℝ) ≤ ∑ v ∈ P_w, (f v : ℝ) * κ v := by
    have hmul := mul_le_mul_of_nonneg_right havg (le_of_lt hhd_pos)
    have hcancel : (((h * d : ℕ) : ℝ)⁻¹) * (∑ v ∈ P_w, (f v : ℝ) * κ v) * ((h * d : ℕ) : ℝ) =
        ∑ v ∈ P_w, (f v : ℝ) * κ v := by
      field_simp [ne_of_gt hhd_pos]
    have hcast : (98 / 100 : ℝ) * ((h * d : ℕ) : ℝ) = (98 / 100 : ℝ) * (h : ℝ) * (d : ℝ) := by
      push_cast; ring
    linarith
  have hsum_split :
      ∑ v ∈ P_w, (f v : ℝ) * κ v =
        (∑ v ∈ P_w.filter (fun v => f v = 1), (f v : ℝ) * κ v) +
        (∑ v ∈ P_w.filter (fun v => ¬(f v = 1)), (f v : ℝ) * κ v) :=
    (Finset.sum_filter_add_sum_filter_not P_w (fun v => f v = 1) (fun v => (f v : ℝ) * κ v)).symm
  have hdeg_gt_zero :
      ∑ v ∈ P_w.filter (fun v => ¬(f v = 1)), (f v : ℝ) * κ v = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    obtain ⟨hvP, hvne⟩ := Finset.mem_filter.mp hv
    have hgt : 1 < f v := by
      have hge := hf_pos v hvP
      omega
    rw [hκ_vanish v hvP hgt, mul_zero]
  have hdeg_one_upper :
      ∑ v ∈ P_w.filter (fun v => f v = 1), (f v : ℝ) * κ v ≤
        ((P_w.filter (fun v => f v = 1)).card : ℝ) := by
    calc ∑ v ∈ P_w.filter (fun v => f v = 1), (f v : ℝ) * κ v
        ≤ ∑ _v ∈ P_w.filter (fun v => f v = 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hvP, hv1⟩ := Finset.mem_filter.mp hv
          rw [hv1]
          simpa using (hκ_bounds v hvP).2
      _ = ((P_w.filter (fun v => f v = 1)).card : ℝ) := by simp
  linarith

/-- **Proposition 6.4 Field-of-Definition End-to-End `d = 1` Deduction (`TeX 3826–3850`):**
Wires `prop64_field_of_def_deg_one_count` directly into `prop_lower_bound_field_and_relation_proof`
(the implementation of `prop_lower_bound_field_and_relation`): summing the per-place `0.98 · h · d`
degree-one lower bound over all split degree-one places `w ∈ W_x` of `B` gives
`(98 / 100) · d · π_P(x) ≤ π_{P(α)}(x) + C`, which forces `d = [P(α) : P] = 1`. -/
theorem prop64_field_of_def_forces_d_eq_one
    {γ β : Type*} (h d : ℕ) (hh : 1 ≤ h) (hd : 1 ≤ d)
    (π_P π_Pa : ℝ → ℝ) (C_excl : ℝ) (hC_nn : 0 ≤ C_excl)
    (hπ_top : Filter.Tendsto π_P Filter.atTop Filter.atTop)
    (hratio : Filter.Tendsto (fun x => π_Pa x / π_P x) Filter.atTop (nhds 1))
    (hlocal : ∀ᶠ x in Filter.atTop,
      ∃ (W_x : Finset γ) (P_w : γ → Finset β) (f : γ → β → ℕ) (κ : γ → β → ℝ),
        (∀ w ∈ W_x,
          (∀ v ∈ P_w w, 1 ≤ f w v) ∧
          (∑ v ∈ P_w w, f w v = h * d) ∧
          (∀ v ∈ P_w w, 0 ≤ κ w v ∧ κ w v ≤ 1) ∧
          (∀ v ∈ P_w w, 1 < f w v → κ w v = 0) ∧
          (98 / 100 : ℝ) ≤ (((h * d : ℕ) : ℝ)⁻¹) * ∑ v ∈ P_w w, (f w v : ℝ) * κ w v) ∧
        π_P x ≤ (h : ℝ) * (W_x.card : ℝ) + C_excl ∧
        (∑ w ∈ W_x, (((P_w w).filter (fun v => f w v = 1)).card : ℝ)) ≤ π_Pa x) :
    d = 1 := by
  have hineq : ∀ᶠ x in Filter.atTop,
      (98 / 100 : ℝ) * (d : ℝ) * π_P x ≤ π_Pa x + (98 / 100 : ℝ) * (d : ℝ) * C_excl := by
    filter_upwards [hlocal] with x hx
    obtain ⟨W_x, P_w, f, κ, hfibers, hP_cov, hPa_ge⟩ := hx
    have hsum_deg1 :
        (98 / 100 : ℝ) * (h : ℝ) * (d : ℝ) * (W_x.card : ℝ) ≤
          ∑ w ∈ W_x, (((P_w w).filter (fun v => f w v = 1)).card : ℝ) := by
      calc (98 / 100 : ℝ) * (h : ℝ) * (d : ℝ) * (W_x.card : ℝ)
          = ∑ _w ∈ W_x, ((98 / 100 : ℝ) * (h : ℝ) * (d : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ w ∈ W_x, (((P_w w).filter (fun v => f w v = 1)).card : ℝ) := by
            refine Finset.sum_le_sum fun w hw => ?_
            obtain ⟨hf_pos, hf_sum, hκ_b, hκ_v, havg⟩ := hfibers w hw
            exact prop64_field_of_def_deg_one_count (P_w w) h d hh hd (f w) hf_pos hf_sum
              (κ w) hκ_b hκ_v havg
    have hcoeff_nn : 0 ≤ (98 / 100 : ℝ) * (d : ℝ) := by positivity
    have hmul_cov : (98 / 100 : ℝ) * (d : ℝ) * π_P x ≤
        (98 / 100 : ℝ) * (d : ℝ) * ((h : ℝ) * (W_x.card : ℝ) + C_excl) :=
      mul_le_mul_of_nonneg_left hP_cov hcoeff_nn
    have _ := hC_nn
    linarith
  exact (prop_lower_bound_field_and_relation_proof d hd π_P π_Pa
    ((98 / 100 : ℝ) * (d : ℝ) * C_excl) hπ_top hratio hineq
    (r := 0) Fin.elim0 0 (fun i => i.elim0) Fin.elim0 (by simp)).1

/-! ### Part 4: Relation Cutoff `h_rel` & Cauchy–Schwarz Check (`TeX 3865–3880`) -/

/-- **Proposition 6.4 Relation Cutoff `h_rel` & Cauchy–Schwarz Check (`TeX 3865–3880`):**
For `C_0 = 4 (g + 1) (g + 2)`, `a_2 > 0`, `V > 0`, `e_N > 0`, and
`h_rel(M_0) = 2 ⌊M_0 / (4 C_0 a_2 V)⌋`:
1. For every `M_0 > (2 s_0 e_N + 1) (4 C_0 a_2 V)` (hence eventually as `M_0 → +∞`),
   `4 s_0 e_N < h_rel(M_0)` and `0 < h_rel(M_0)`;
2. For every `M_0 : ℝ`, `h_rel(M_0) * (2 C_0 a_2 V) ≤ M_0`;
3. At every real embedding `τ`, Cauchy–Schwarz yields
   `∑ |τ(v_{i,a})| ≤ √s_0 · √(∑ |τ(v_{i,a})|²)`, and when `V = ∑_{τ', i, a} |τ'(v_{i,a})|²`,
   `∑ |τ(v_{i,a})| ≤ √s_0 · √V`. -/
theorem prop64_relation_cutoff_and_cauchy_schwarz
    (g s0 : ℕ) (a2 V eN : ℝ) (ha2 : 0 < a2) (hV : 0 < V) (heN : 0 < eN)
    {κ : Type*} [Fintype κ] (v : κ → Fin s0 → ℝ) :
    let C0 : ℕ := 4 * (g + 1) * (g + 2)
    let h_rel : ℝ → ℝ := fun M0 => 2 * (⌊M0 / (4 * (C0 : ℝ) * a2 * V)⌋ : ℝ)
    (∀ M0 : ℝ, (2 * (s0 : ℝ) * eN + 1) * (4 * (C0 : ℝ) * a2 * V) < M0 →
      4 * (s0 : ℝ) * eN < h_rel M0 ∧ 0 < h_rel M0) ∧
    (∀ᶠ M0 : ℝ in Filter.atTop, 4 * (s0 : ℝ) * eN < h_rel M0) ∧
    (∀ M0 : ℝ, h_rel M0 * (2 * (C0 : ℝ) * a2 * V) ≤ M0) ∧
    (∀ τ : κ,
      ∑ idx : Fin s0, |v τ idx| ≤
        Real.sqrt (s0 : ℝ) * Real.sqrt (∑ idx : Fin s0, (v τ idx) ^ 2)) ∧
    (V = ∑ τ' : κ, ∑ idx : Fin s0, (v τ' idx) ^ 2 →
      ∀ τ : κ, ∑ idx : Fin s0, |v τ idx| ≤ Real.sqrt (s0 : ℝ) * Real.sqrt V) := by
  intro C0 h_rel
  have hC0_pos : (0 : ℝ) < (C0 : ℝ) := by
    have hnat : 0 < C0 := by positivity
    exact_mod_cast hnat
  set K : ℝ := 4 * (C0 : ℝ) * a2 * V
  have hK_pos : 0 < K := by positivity
  have hcutoff : ∀ M0 : ℝ, (2 * (s0 : ℝ) * eN + 1) * K < M0 →
      4 * (s0 : ℝ) * eN < h_rel M0 ∧ 0 < h_rel M0 := by
    intro M0 hM0
    have hdiv : 2 * (s0 : ℝ) * eN + 1 < M0 / K := (lt_div_iff₀ hK_pos).mpr hM0
    have hfl : M0 / K - 1 < (⌊M0 / K⌋ : ℝ) := Int.sub_one_lt_floor (M0 / K)
    have hgt : 4 * (s0 : ℝ) * eN < h_rel M0 := by
      simp only [h_rel]
      linarith
    have hnn : 0 ≤ 4 * (s0 : ℝ) * eN := by positivity
    exact ⟨hgt, lt_of_le_of_lt hnn hgt⟩
  have hev : ∀ᶠ M0 : ℝ in Filter.atTop, 4 * (s0 : ℝ) * eN < h_rel M0 := by
    filter_upwards [Filter.eventually_gt_atTop ((2 * (s0 : ℝ) * eN + 1) * K)] with M0 hM0
    exact (hcutoff M0 hM0).1
  have hupper : ∀ M0 : ℝ, h_rel M0 * (2 * (C0 : ℝ) * a2 * V) ≤ M0 := by
    intro M0
    have hfl : (⌊M0 / K⌋ : ℝ) ≤ M0 / K := Int.floor_le (M0 / K)
    have hmul := mul_le_mul_of_nonneg_right hfl (le_of_lt hK_pos)
    have hcancel : M0 / K * K = M0 := div_mul_cancel₀ M0 (ne_of_gt hK_pos)
    have hident : h_rel M0 * (2 * (C0 : ℝ) * a2 * V) = (⌊M0 / K⌋ : ℝ) * K := by
      simp only [h_rel, K]
      ring
    linarith
  have hcs : ∀ τ : κ,
      ∑ idx : Fin s0, |v τ idx| ≤
        Real.sqrt (s0 : ℝ) * Real.sqrt (∑ idx : Fin s0, (v τ idx) ^ 2) := by
    intro τ
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin s0)) (fun _ => (1 : ℝ)) (fun idx => |v τ idx|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hsq
    have hsum_nn : 0 ≤ ∑ idx : Fin s0, |v τ idx| :=
      Finset.sum_nonneg fun idx _ => abs_nonneg _
    have hsq_nn : 0 ≤ ∑ idx : Fin s0, (v τ idx) ^ 2 :=
      Finset.sum_nonneg fun idx _ => sq_nonneg _
    calc ∑ idx : Fin s0, |v τ idx|
        = Real.sqrt ((∑ idx : Fin s0, |v τ idx|) ^ 2) := (Real.sqrt_sq hsum_nn).symm
      _ ≤ Real.sqrt ((s0 : ℝ) * ∑ idx : Fin s0, (v τ idx) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (s0 : ℝ) * Real.sqrt (∑ idx : Fin s0, (v τ idx) ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg s0) _
  refine ⟨hcutoff, hev, hupper, hcs, ?_⟩
  intro hV_eq τ
  have hle_V : ∑ idx : Fin s0, (v τ idx) ^ 2 ≤ V := by
    rw [hV_eq]
    exact Finset.single_le_sum (f := fun τ' : κ => ∑ idx : Fin s0, (v τ' idx) ^ 2)
      (fun τ' _ => Finset.sum_nonneg fun idx _ => sq_nonneg _) (Finset.mem_univ τ)
  exact le_trans (hcs τ)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_V) (Real.sqrt_nonneg _))

end BSDArtinCMRM.Proofs
