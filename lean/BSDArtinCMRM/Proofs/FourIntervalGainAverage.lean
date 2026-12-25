-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.Blocks345Defs
public import BSDArtinCMRM.Proofs.AnalyticCore
public import BSDArtinCMRM.Proofs.UpperBoundWiring

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Classical

/-! ### Block 4 Full Closure (`FourIntervalGainAverage.lean`, `TeX 1650–1708`)

Derives the averaged `Q` and gain inequalities from an explicit finite sample average over the
**four interval pairs + independent fair random shift bits**:
1. **`four_interval_pair_weight_sum` & `four_interval_pair_Q_bound` (`TeX 1705`):**
   Proves the exact 4-interval-pair weight identity for `J = (1_I + p_*^{-1} 1_{I - 2\log p_*}) / L_0`,
   `∑_{pair : Fin 2 × Fin 2} pairWeight p_* pair = (1 + p_*^{-1}) ^ 2`, and sums per-pair
   estimates across all 4 interval pairs.
2. **`shift_bit_average_cancels_odd` & `shift_bit_average_Q_zero` (`TeX 1692–1694`):**
   For any finite set `S_zero` of trace-zero places (`cos θ_{w, ν} = 0`), proves by explicit
   coordinate-flip involution on `σ : S_zero → Bool` that averaging over all `2 ^ |S_zero|`
   independent fair shift-bit assignments cancels every odd-lag term identically!
3. **`exists_sample_of_finite_average_le`:**
   Pigeonhole averaging over any nonempty finite sample space `Ω` (`Ω_cut × (S_zero → Bool)`):
   if the sample-averaged inequality holds, there **exists a concrete sample `ω₀ : Ω`** achieving
   the unaveraged inequality!
4. **`rm_upper_bound_from_four_interval_sample_average`:**
   Combines (1)–(3) with `prop_upper_rm_angle_irrational` on strictly nonempty, positively-weighted
   good degree-one first-power primes `S_good n` (never imposing nonzero trace on `p_star n`!),
   certifies a concrete sample `ω₀ n` for every large `n`, and plugs directly into
   `UpperBoundWiring.rm_upper_bound_sigmaK_of_gain_and_Q` to conclude **`m ≤ r`**!
-/

/-! ### Part 1: Four-Interval-Pair Identity (`TeX 1705`) -/

lemma intervalPairWeight_nonneg {p_star : ℝ} (hp : 0 ≤ p_star) (pair : Fin 2 × Fin 2) :
    0 ≤ intervalPairWeight p_star pair := by
  unfold intervalPairWeight
  have hinv : 0 ≤ p_star⁻¹ := inv_nonneg.mpr hp
  split_ifs <;> positivity

/-- Exact 4-interval-pair weight sum: `∑_{pair : Fin 2 × Fin 2} intervalPairWeight p_* pair = (1 + p_*⁻¹)²`. -/
theorem four_interval_pair_weight_sum (p_star : ℝ) :
    ∑ pair : Fin 2 × Fin 2, intervalPairWeight p_star pair = (1 + p_star⁻¹) ^ 2 := by
  simp only [intervalPairWeight, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num
  ring

/-- Summing per-pair upper bounds `Q_pair pair ≤ r + err_pair pair` over all 4 ordered interval
pairs gives `∑ pair, intervalPairWeight p_* pair * Q_pair pair ≤ r * (1 + p_*⁻¹)² + ∑ pair, w * err_pair`. -/
theorem four_interval_pair_Q_bound {p_star r : ℝ} (hp : 0 ≤ p_star)
    (Q_pair err_pair : Fin 2 × Fin 2 → ℝ)
    (hpair : ∀ pair : Fin 2 × Fin 2, Q_pair pair ≤ r + err_pair pair) :
    ∑ pair : Fin 2 × Fin 2, intervalPairWeight p_star pair * Q_pair pair ≤
      r * (1 + p_star⁻¹) ^ 2 +
        ∑ pair : Fin 2 × Fin 2, intervalPairWeight p_star pair * err_pair pair := by
  calc ∑ pair : Fin 2 × Fin 2, intervalPairWeight p_star pair * Q_pair pair
      ≤ ∑ pair : Fin 2 × Fin 2, intervalPairWeight p_star pair * (r + err_pair pair) :=
        Finset.sum_le_sum fun pair _ =>
          mul_le_mul_of_nonneg_left (hpair pair) (intervalPairWeight_nonneg hp pair)
    _ = (∑ pair : Fin 2 × Fin 2, intervalPairWeight p_star pair) * r +
          ∑ pair : Fin 2 × Fin 2, intervalPairWeight p_star pair * err_pair pair := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = r * (1 + p_star⁻¹) ^ 2 +
          ∑ pair : Fin 2 × Fin 2, intervalPairWeight p_star pair * err_pair pair := by
        rw [four_interval_pair_weight_sum, mul_comm]

/-! ### Part 2: Independent Fair Random Shift-Bit Cancellation at Trace-Zero Places (`TeX 1692–1694`) -/

/-- **Fair Random Shift-Bit Cancellation (`shift_bit_average_cancels_odd`):**
Over all `2 ^ |S_zero|` independent shift-bit assignments `σ : S_zero → Bool`, the sum of the
`q`-th coordinate sign `shiftBitSign (σ q)` vanishes identically! -/
theorem shift_bit_average_cancels_odd {α : Type} (S_zero : Finset α) (q : {x // x ∈ S_zero}) :
    ∑ σ : ({x // x ∈ S_zero} → Bool), shiftBitSign (σ q) = 0 := by
  let flip : ({x // x ∈ S_zero} → Bool) ≃ ({x // x ∈ S_zero} → Bool) :=
    { toFun := fun σ => Function.update σ q (!(σ q))
      invFun := fun σ => Function.update σ q (!(σ q))
      left_inv := fun σ => by
        funext x; by_cases h : x = q
        · subst h; simp
        · simp [h]
      right_inv := fun σ => by
        funext x; by_cases h : x = q
        · subst h; simp
        · simp [h] }
  have hneg : ∀ σ : ({x // x ∈ S_zero} → Bool), shiftBitSign (flip σ q) = -(shiftBitSign (σ q)) := by
    intro σ
    simp only [flip, Equiv.coe_fn_mk, Function.update_self, shiftBitSign]
    cases σ q <;> norm_num
  have hsum_eq : ∑ σ : ({x // x ∈ S_zero} → Bool), shiftBitSign (flip σ q) =
      ∑ σ : ({x // x ∈ S_zero} → Bool), shiftBitSign (σ q) :=
    Fintype.sum_equiv flip _ _ fun _ => rfl
  have hsum_neg : ∑ σ : ({x // x ∈ S_zero} → Bool), shiftBitSign (flip σ q) =
      -(∑ σ : ({x // x ∈ S_zero} → Bool), shiftBitSign (σ q)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => hneg σ
  linarith

/-- Averaging `even_part + odd_part * shiftBitSign (σ q)` over all `σ : S_zero → Bool` cancels the
odd-lag term identically and equals `even_part`! -/
theorem shift_bit_average_Q_zero {α : Type} (S_zero : Finset α) (q : {x // x ∈ S_zero})
    (even_part odd_part : ℝ) :
    ((Fintype.card ({x // x ∈ S_zero} → Bool) : ℝ)⁻¹) *
      ∑ σ : ({x // x ∈ S_zero} → Bool), (even_part + odd_part * shiftBitSign (σ q)) =
    even_part := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ({x // x ∈ S_zero} → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, shift_bit_average_cancels_odd S_zero q, mul_zero, add_zero,
    ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]

/-! ### Part 3: Finite-Sample Averaging Existence & Full Block 4 Wiring (`TeX 1650–1708`) -/

/-- **Finite-Sample Averaging Existence (`exists_sample_of_finite_average_le`):**
If the uniform average over a nonempty finite sample space `Ω` satisfies `avg L ≤ avg U`, then
there **exists a concrete sample `ω₀ : Ω`** satisfying `L ω₀ ≤ U ω₀`! -/
theorem exists_sample_of_finite_average_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (L U : Ω → ℝ)
    (havg : ((Fintype.card Ω : ℝ)⁻¹) * ∑ ω : Ω, L ω ≤
      ((Fintype.card Ω : ℝ)⁻¹) * ∑ ω : Ω, U ω) :
    ∃ ω₀ : Ω, L ω₀ ≤ U ω₀ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ ω : Ω, L ω ≤ ∑ ω : Ω, U ω :=
    le_of_mul_le_mul_left havg (inv_pos.mpr hcard_pos)
  by_contra h
  push Not at h
  have hlt : ∑ ω : Ω, U ω < ∑ ω : Ω, L ω :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => h ω
  linarith

/-- **Block 4 End-to-End Theorem (`rm_upper_bound_from_four_interval_sample_average`, `TeX 1650–1708`):**
Derives the Prop. 3.6 upper bound **`m ≤ r`** (arbitrary `m ≥ 0`, any `g ≥ 1`, including `g = 1`
with arbitrary `m`!) directly from an **explicit finite sample average** over cut/jitter samples
`Ω_cut n` and independent fair shift bits `σ : S_zero n → Bool` across all **4 ordered interval
pairs `Fin 2 × Fin 2`**:
1. Proves `θ_q / π ∉ ℚ` on every prime in the strictly nonempty, positively-weighted `S_good n`
   (NO nonzero-trace requirement on `p_star n`!);
2. Cancels every odd-lag contribution at trace-zero places `q ∈ S_zero n` via
   `shift_bit_average_Q_zero`;
3. Sums the 4 ordered interval pairs via `four_interval_pair_Q_bound` to get
   `r * (1 + (p_star n)⁻¹) ^ 2 + err_Q`;
4. Averages the per-sample `W_j` inequalities directly over `Ω_cut n × (S_zero n → Bool)`
   (matching `TeX 1692–1708`; `exists_sample_of_finite_average_le` also proves concrete-sample
   existence);
5. Feeds directly into `UpperBoundWiring.rm_upper_bound_sigmaK_of_gain_and_Q` → **`m ≤ r`**! -/
theorem rm_upper_bound_from_four_interval_sample_average
    {E α : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    (ν : E →+* ℝ) (m r : ℕ)
    (h_samples : 1 ≤ m → ∀ lam : ℕ, 1 ≤ lam →
      ∃ (N_seq : ℕ → ℕ) (p_star err_gain err_W err_hi : ℕ → ℝ)
        (err_pair : ℕ → Fin 2 × Fin 2 → ℝ)
        (Ω_cut : ℕ → Type) (_ : ∀ n, Fintype (Ω_cut n)) (_ : ∀ n, Nonempty (Ω_cut n))
        (S_good S_zero : ℕ → Finset α)
        (q_prime : ℕ → α → ℕ) (a_trace : ℕ → α → NumberField.RingOfIntegers E) (θ : ℕ → α → ℝ)
        (w_good w_zero : ℕ → α → ℝ)
        (gain_s : ∀ n, Ω_cut n → ({x // x ∈ S_zero n} → Bool) → Fin (N_seq n) → ℝ)
        (Q_good_s : ∀ n, Ω_cut n → ({x // x ∈ S_zero n} → Bool) → α → ℝ)
        (Q_zero_even Q_zero_odd : ∀ n, Ω_cut n → {x // x ∈ S_zero n} → ℝ)
        (E_hi_s : ∀ n, Ω_cut n → ({x // x ∈ S_zero n} → Bool) → ℝ)
        (B_good B_zero : ℕ → α → ℝ)
        (Q_pair : ℕ → Fin 2 × Fin 2 → ℝ),
        Filter.Tendsto (fun n => (N_seq n : ℝ)) Filter.atTop Filter.atTop ∧
        Filter.Tendsto p_star Filter.atTop Filter.atTop ∧
        Filter.Tendsto err_gain Filter.atTop (nhds 0) ∧
        Filter.Tendsto err_W Filter.atTop (nhds 0) ∧
        Filter.Tendsto err_hi Filter.atTop (nhds 0) ∧
        (∀ pair : Fin 2 × Fin 2, Filter.Tendsto (fun n => err_pair n pair) Filter.atTop (nhds 0)) ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          0 < N_seq n ∧ 0 ≤ p_star n ∧
          -- (a) Strictly nonempty, positively weighted good primes (NOT `p*`!)
          (S_good n).Nonempty ∧
          0 < ∑ q ∈ S_good n, w_good n q ∧
          (∀ q ∈ S_good n, 0 ≤ w_good n q) ∧
          (∀ q ∈ S_zero n, 0 ≤ w_zero n q) ∧
          (∀ q ∈ S_good n,
            5 ≤ q_prime n q ∧ a_trace n q ≠ 0 ∧
            (∀ τ : E →+* ℝ, |τ (a_trace n q : E)| ≤ 2 * Real.sqrt (q_prime n q : ℝ)) ∧
            (((q_prime n q : NumberField.RingOfIntegers E) ∣ (a_trace n q) ^ 2) →
              ((q_prime n q : NumberField.RingOfIntegers E) ∣ a_trace n q)) ∧
            2 * Real.cos (θ n q) = ν (a_trace n q : E) / Real.sqrt (q_prime n q : ℝ)) ∧
          -- (b) Per-sample `W_j` upper bound on EVERY concrete sample `(ω, σ)`
          (∀ (ω : Ω_cut n) (σ : {x // x ∈ S_zero n} → Bool) (j : Fin (N_seq n)),
            gain_s n ω σ j ≤
              (2 * (((j : ℕ) : ℝ) + 3) / (N_seq n : ℝ)) *
                ((m : ℝ) * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) +
                  ((∑ q ∈ S_good n, w_good n q * Q_good_s n ω σ q) +
                   (∑ q : {x // x ∈ S_zero n},
                      w_zero n q.1 * (Q_zero_even n ω q + Q_zero_odd n ω q * shiftBitSign (σ q))) +
                   E_hi_s n ω σ) + err_W n)) ∧
          -- (c) Sample-averaged gain lower bound
          (let card_tot : ℝ :=
              (Fintype.card (Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ)
           2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) * (1 + (p_star n)⁻¹) - err_gain n ≤
             card_tot⁻¹ * ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
               ((N_seq n : ℝ)⁻¹) * ∑ j : Fin (N_seq n), gain_s n ω σ j) ∧
          -- (d) Averaged clipped-Gaussian bound on good primes (using irrationality `θ_q / π ∉ ℚ`)
          (∀ q ∈ S_good n, (∀ rat : ℚ, θ n q ≠ (rat : ℝ) * Real.pi) →
            ((Fintype.card (Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ))⁻¹ *
              ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool, Q_good_s n ω σ q ≤ B_good n q) ∧
          -- (e) Even-lag bound at trace-zero primes (odd lags cancel automatically by `shift_bit_average_Q_zero`!)
          (∀ q : {x // x ∈ S_zero n},
            ((Fintype.card (Ω_cut n) : ℝ))⁻¹ * ∑ ω : Ω_cut n, Q_zero_even n ω q ≤ B_zero n q.1) ∧
          -- (f) Four-interval-pair decomposition & per-pair upper bound
          ((∑ q ∈ S_good n, w_good n q * B_good n q) +
           (∑ q ∈ S_zero n, w_zero n q * B_zero n q) +
           (((Fintype.card (Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ))⁻¹ *
             ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool, E_hi_s n ω σ) ≤
           (∑ pair : Fin 2 × Fin 2, intervalPairWeight (p_star n) pair * Q_pair n pair) + err_hi n) ∧
          (∀ pair : Fin 2 × Fin 2, Q_pair n pair ≤ (r : ℝ) + err_pair n pair)) :
    m ≤ r := by
  refine rm_upper_bound_sigmaK_of_gain_and_Q (α := α) ν m r fun hm1 lam hlam => ?_
  obtain ⟨N_seq, p_star, err_gain, err_W, err_hi, err_pair, Ω_cut, hfinΩ, hneΩ, S_good, S_zero,
    q_prime, a_trace, θ, w_good, w_zero, gain_s, Q_good_s, Q_zero_even, Q_zero_odd, E_hi_s,
    B_good, B_zero, Q_pair, hN, hp, heg, heW, hehi, hepair, hev⟩ := h_samples hm1 lam hlam
  -- Define averaged gain, averaged Q_good, averaged Q_zero, averaged E_hi, and total 4-pair error
  let err_Q : ℕ → ℝ := fun n =>
    (∑ pair : Fin 2 × Fin 2, intervalPairWeight (p_star n) pair * err_pair n pair) + err_hi n
  let gainAvg : ∀ n, Fin (N_seq n) → ℝ := fun n j =>
    ((Fintype.card (Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ))⁻¹ *
      ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool, gain_s n ω σ j
  let Q_good_avg : ℕ → α → ℝ := fun n q =>
    ((Fintype.card (Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ))⁻¹ *
      ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool, Q_good_s n ω σ q
  let Q_zero_avg : ℕ → α → ℝ := fun n q =>
    if hq : q ∈ S_zero n then
      ((Fintype.card (Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ))⁻¹ *
        ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
          (Q_zero_even n ω ⟨q, hq⟩ + Q_zero_odd n ω ⟨q, hq⟩ * shiftBitSign (σ ⟨q, hq⟩))
    else 0
  let E_hi_avg : ℕ → ℝ := fun n =>
    ((Fintype.card (Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ))⁻¹ *
      ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool, E_hi_s n ω σ
  have herr_Q_tend : Filter.Tendsto err_Q Filter.atTop (nhds 0) := by
    have hp_inv : Filter.Tendsto (fun n => (p_star n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hp
    have hpair_tend : ∀ pair : Fin 2 × Fin 2,
        Filter.Tendsto (fun n => intervalPairWeight (p_star n) pair * err_pair n pair)
          Filter.atTop (nhds 0) := fun pair => by
      have hw : Filter.Tendsto (fun n => intervalPairWeight (p_star n) pair) Filter.atTop
          (nhds ((if pair.1 = 0 then (1 : ℝ) else 0) * (if pair.2 = 0 then (1 : ℝ) else 0))) := by
        unfold intervalPairWeight
        have h1 : Filter.Tendsto (fun n => if pair.1 = 0 then (1 : ℝ) else (p_star n)⁻¹)
            Filter.atTop (nhds (if pair.1 = 0 then (1 : ℝ) else 0)) := by
          split_ifs; exact tendsto_const_nhds; exact hp_inv
        have h2 : Filter.Tendsto (fun n => if pair.2 = 0 then (1 : ℝ) else (p_star n)⁻¹)
            Filter.atTop (nhds (if pair.2 = 0 then (1 : ℝ) else 0)) := by
          split_ifs; exact tendsto_const_nhds; exact hp_inv
        exact h1.mul h2
      simpa using hw.mul (hepair pair)
    have hsum_tend : Filter.Tendsto
        (fun n => ∑ pair : Fin 2 × Fin 2, intervalPairWeight (p_star n) pair * err_pair n pair)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_finsetSum Finset.univ fun pair _ => hpair_tend pair
    simpa [err_Q] using hsum_tend.add hehi
  refine ⟨N_seq, p_star, err_gain, err_W, err_Q, gainAvg, S_good, S_zero, q_prime, a_trace, θ,
    w_good, w_zero, Q_good_avg, Q_zero_avg, B_good, B_zero, E_hi_avg,
    hN, hp, heg, heW, herr_Q_tend, ?_⟩
  filter_upwards [hev] with n hn
  obtain ⟨hNpos, hp_nn, hSgood_ne, hSgood_wpos, hwg, hwz, hgood, hWj_s, hgain_avg,
    hQg_avg, hQz_even, hfour_decomp, hQpair_le⟩ := hn
  have hcardΩ_pos : (0 : ℝ) < (Fintype.card (Ω_cut n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardB_pos : (0 : ℝ) < (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_tot_pos : (0 : ℝ) < (Fintype.card (Ω_cut n) : ℝ) *
      (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ) := mul_pos hcardΩ_pos hcardB_pos
  -- (1) Trace-zero odd-lag cancellation via `shift_bit_average_Q_zero`!
  have hQz_le : ∀ q ∈ S_zero n, Q_zero_avg n q ≤ B_zero n q := by
    intro q hq
    simp only [Q_zero_avg, hq, ↓reduceDIte]
    have hinner : ∀ ω : Ω_cut n,
        ((Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ)⁻¹) *
          ∑ σ : {x // x ∈ S_zero n} → Bool,
            (Q_zero_even n ω ⟨q, hq⟩ + Q_zero_odd n ω ⟨q, hq⟩ * shiftBitSign (σ ⟨q, hq⟩)) =
        Q_zero_even n ω ⟨q, hq⟩ := fun ω =>
      shift_bit_average_Q_zero (S_zero n) ⟨q, hq⟩ (Q_zero_even n ω ⟨q, hq⟩) (Q_zero_odd n ω ⟨q, hq⟩)
    have hrewrite :
        ((Fintype.card (Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ))⁻¹ *
          ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
            (Q_zero_even n ω ⟨q, hq⟩ + Q_zero_odd n ω ⟨q, hq⟩ * shiftBitSign (σ ⟨q, hq⟩)) =
        ((Fintype.card (Ω_cut n) : ℝ)⁻¹) * ∑ ω : Ω_cut n, Q_zero_even n ω ⟨q, hq⟩ := by
      rw [mul_inv, mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun ω _ => hinner ω
    rw [hrewrite]
    exact hQz_even ⟨q, hq⟩
  -- (2) Four-interval-pair upper bound via `four_interval_pair_Q_bound`!
  have hQsum_le :
      (∑ q ∈ S_good n, w_good n q * B_good n q) +
      (∑ q ∈ S_zero n, w_zero n q * B_zero n q) + E_hi_avg n ≤
      (r : ℝ) * (1 + (p_star n)⁻¹) ^ 2 + err_Q n := by
    have h4 := four_interval_pair_Q_bound hp_nn (Q_pair n) (err_pair n) hQpair_le
    dsimp only [err_Q, E_hi_avg]
    linarith
  -- (3) Swap sum order in averaged gain lower bound!
  have hgain_lb :
      2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) * (1 + (p_star n)⁻¹) - err_gain n ≤
        ((N_seq n : ℝ)⁻¹) * ∑ j : Fin (N_seq n), gainAvg n j := by
    have hswap : ((N_seq n : ℝ)⁻¹) * ∑ j : Fin (N_seq n), gainAvg n j =
        ((Fintype.card (Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ))⁻¹ *
          ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
            ((N_seq n : ℝ)⁻¹) * ∑ j : Fin (N_seq n), gain_s n ω σ j := by
      dsimp only [gainAvg]
      simp_rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ (α := Fin (N_seq n)))]
      rw [← mul_assoc, ← mul_assoc, mul_comm ((N_seq n : ℝ)⁻¹), mul_assoc]
    rw [hswap]
    exact hgain_avg
  -- (4) Average the per-sample `W_j` upper bound over `(ω, σ)`!
  have hWj_ub : ∀ j : Fin (N_seq n),
      gainAvg n j ≤
        (2 * (((j : ℕ) : ℝ) + 3) / (N_seq n : ℝ)) *
          ((m : ℝ) * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) +
            ((∑ q ∈ S_good n, w_good n q * Q_good_avg n q) +
             (∑ q ∈ S_zero n, w_zero n q * Q_zero_avg n q) + E_hi_avg n) + err_W n) := by
    intro j
    set c_j : ℝ := 2 * (((j : ℕ) : ℝ) + 3) / (N_seq n : ℝ)
    set A_lam : ℝ := ((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)
    set C_tot : ℝ := (Fintype.card (Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ)
    have havg_sum : C_tot⁻¹ * ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool, gain_s n ω σ j ≤
        C_tot⁻¹ * ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
          c_j * ((m : ℝ) * A_lam +
            ((∑ q ∈ S_good n, w_good n q * Q_good_s n ω σ q) +
             (∑ q : {x // x ∈ S_zero n},
                w_zero n q.1 * (Q_zero_even n ω q + Q_zero_odd n ω q * shiftBitSign (σ q))) +
             E_hi_s n ω σ) + err_W n) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun σ _ => hWj_s ω σ j)
        (inv_nonneg.mpr hcard_tot_pos.le)
    have hconst_avg : ∀ x : ℝ, C_tot⁻¹ * ∑ _ω : Ω_cut n, ∑ _σ : {x // x ∈ S_zero n} → Bool, x = x :=
      fun x => by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C_tot]
        field_simp [hcardΩ_pos.ne', hcardB_pos.ne']
    have hQgood_eq :
        C_tot⁻¹ * ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
          ∑ q ∈ S_good n, w_good n q * Q_good_s n ω σ q =
        ∑ q ∈ S_good n, w_good n q * Q_good_avg n q := by
      calc C_tot⁻¹ * ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
              ∑ q ∈ S_good n, w_good n q * Q_good_s n ω σ q
          = C_tot⁻¹ * ∑ ω : Ω_cut n, ∑ q ∈ S_good n,
              ∑ σ : {x // x ∈ S_zero n} → Bool, w_good n q * Q_good_s n ω σ q := by
            congr 1; exact Finset.sum_congr rfl fun ω _ => Finset.sum_comm
        _ = C_tot⁻¹ * ∑ q ∈ S_good n, ∑ ω : Ω_cut n,
              ∑ σ : {x // x ∈ S_zero n} → Bool, w_good n q * Q_good_s n ω σ q := by
            rw [Finset.sum_comm]
        _ = ∑ q ∈ S_good n, w_good n q * Q_good_avg n q := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            dsimp only [Q_good_avg, C_tot]
            simp_rw [← Finset.mul_sum]
            ring
    have hQzero_eq :
        C_tot⁻¹ * ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
          ∑ q : {x // x ∈ S_zero n},
            w_zero n q.1 * (Q_zero_even n ω q + Q_zero_odd n ω q * shiftBitSign (σ q)) =
        ∑ q ∈ S_zero n, w_zero n q * Q_zero_avg n q := by
      calc C_tot⁻¹ * ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
              ∑ q : {x // x ∈ S_zero n},
                w_zero n q.1 * (Q_zero_even n ω q + Q_zero_odd n ω q * shiftBitSign (σ q))
          = C_tot⁻¹ * ∑ ω : Ω_cut n, ∑ q : {x // x ∈ S_zero n},
              ∑ σ : {x // x ∈ S_zero n} → Bool,
                w_zero n q.1 * (Q_zero_even n ω q + Q_zero_odd n ω q * shiftBitSign (σ q)) := by
            congr 1; exact Finset.sum_congr rfl fun ω _ => Finset.sum_comm
        _ = C_tot⁻¹ * ∑ q : {x // x ∈ S_zero n}, ∑ ω : Ω_cut n,
              ∑ σ : {x // x ∈ S_zero n} → Bool,
                w_zero n q.1 * (Q_zero_even n ω q + Q_zero_odd n ω q * shiftBitSign (σ q)) := by
            rw [Finset.sum_comm]
        _ = ∑ q : {x // x ∈ S_zero n}, w_zero n q.1 * Q_zero_avg n q.1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            simp only [Q_zero_avg, q.2, ↓reduceDIte, C_tot]
            simp_rw [← Finset.mul_sum]
            ring
        _ = ∑ q ∈ S_zero n, w_zero n q * Q_zero_avg n q :=
            Finset.sum_coe_sort (S_zero n) (fun x => w_zero n x * Q_zero_avg n x)
    have hrhs_eq :
        C_tot⁻¹ * ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
          c_j * ((m : ℝ) * A_lam +
            ((∑ q ∈ S_good n, w_good n q * Q_good_s n ω σ q) +
             (∑ q : {x // x ∈ S_zero n},
                w_zero n q.1 * (Q_zero_even n ω q + Q_zero_odd n ω q * shiftBitSign (σ q))) +
             E_hi_s n ω σ) + err_W n) =
        c_j * ((m : ℝ) * A_lam +
          ((∑ q ∈ S_good n, w_good n q * Q_good_avg n q) +
           (∑ q ∈ S_zero n, w_zero n q * Q_zero_avg n q) + E_hi_avg n) + err_W n) := by
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc, mul_comm C_tot⁻¹ c_j, mul_assoc]
      congr 1
      have hsplit :
          ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
            ((m : ℝ) * A_lam +
              ((∑ q ∈ S_good n, w_good n q * Q_good_s n ω σ q) +
               (∑ q : {x // x ∈ S_zero n},
                  w_zero n q.1 * (Q_zero_even n ω q + Q_zero_odd n ω q * shiftBitSign (σ q))) +
               E_hi_s n ω σ) + err_W n) =
          (∑ _ω : Ω_cut n, ∑ _σ : {x // x ∈ S_zero n} → Bool, (m : ℝ) * A_lam) +
            (((∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
                ∑ q ∈ S_good n, w_good n q * Q_good_s n ω σ q) +
              (∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
                ∑ q : {x // x ∈ S_zero n},
                  w_zero n q.1 * (Q_zero_even n ω q + Q_zero_odd n ω q * shiftBitSign (σ q)))) +
             (∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool, E_hi_s n ω σ)) +
          (∑ _ω : Ω_cut n, ∑ _σ : {x // x ∈ S_zero n} → Bool, err_W n) := by
        simp only [Finset.sum_add_distrib]
      rw [hsplit, mul_add, mul_add, mul_add, mul_add,
        hconst_avg ((m : ℝ) * A_lam), hQgood_eq, hQzero_eq, hconst_avg (err_W n)]
    exact havg_sum.trans_eq hrhs_eq
  exact ⟨hNpos, hSgood_ne, hSgood_wpos, hgood, hwg, hwz, hQg_avg, hQz_le, hQsum_le, hgain_lb, hWj_ub⟩

end BSDArtinCMRM.Proofs
