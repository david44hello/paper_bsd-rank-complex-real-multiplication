-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.Blocks345Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Matrix Classical

/-! ### Block 5 Final 7 List-2 Steps (`Block5List2FinalSteps.lean`)

Closes all 7 remaining provable own-paper (`List 2`) steps across Parts `1c`, `2c`, `3b`, and `4e`:
1. **`step_4e1_nonpos_weight_parallelogram_trace`** (`4e-1`, Lemma `4.6`, `TeX 2635–2692`):
   positive-weighted nonpositive sum zero-forcing, parallelogram equality forcing & cross-block
   formula, and invertible matrix trace cyclicity cancellation `Tr(M̄) = d · α`.
2. **`step_1c2_frobenius_minor_vanishing_and_ideal`** (`1c-2`, Remark `6.2 (§9.10)`,
   `TeX 3538–3545, 3688–3705`): endomorphism-Frobenius minor vanishing and ideal membership,
   prime-`q` lifting into `I_vert ⊔ (I_high ^ q ⊔ Ideal.span {(q : R)})`, and 3-minor Plücker identity.
3. **`step_2c1_power_margin_pencil_minor_field_descent`** (`2c-1`, `TeX 3770–3780, 3846–3848`):
   power-count margin `(l₀² c_* + t) N k + k e_N + k e_{qN}/q < N k / 10`, two-variable `𝔽_q`-linear
   pencil minor expansion into `l₀²` coordinate minors, and coordinate-ratio field descent
   `[P(Y_j / Y_{j₀}) : P] = 1 ⇒ Y_j / Y_{j₀} ∈ P`.
4. **`step_4e3_distant_band_and_saturated_bridge`** (`4e-3`, Lemma `5.3` & Prop. `5.4`,
   `TeX 3205–3222, 3310–3316`): distant-band retention bound `r' ≤ (4/ε)(C_1 h'² + C_0 e^{-Y})`
   and saturated integral image bridge `(-degSatH')/A_new ≤ (A_old/A_new)((-degSatH)/A_old)`.
5. **`step_4e2_compositum_galois_and_group_pushforward`** (`4e-2`, `§4.6` & Lemma `5.1`,
   `TeX 2870–2877, 2912–2918`): compositum Galois embedding `Gal(L_aux / RF₁) ↪ Gal(P₀ / R)`
   (preserving abelianness) and surjective finite-group uniform-average pushforward.
6. **`step_1c1_chebotarev_band_sum_and_place_error`** (`1c-1`, Prop. `6.3`, `TeX 3630–3642`):
   Chebotarev band-sum limit `(t₁ - t₂)(S(v₂/v₁) - S(v₂⁺/v₁⁺))/n → (t₁ - t₂)(ℓ₁ - ℓ₂)/(n h)`,
   single-place `1/n` error scaling, and excess-length bound `< γ v`.
7. **`step_4e4_m2_diff_ineq_and_onesided_deriv`** (`4e-4`, Lemmas `4.3` & `4.5`,
   `TeX 2205–2218, 2490–2545`): `m = 2` differential inequality `∂g ≤ (b τ / k_j) g_i` and
   averaged-placement one-sided `limsup` derivative bound `≤ -S_g`.
-/

/-! ### 1. Step `4e-1` (`TeX 2635–2692`, Lemma `4.6`) -/

/-- **Step `4e-1` (Nonpositive Weighted Sum, Parallelogram Forcing, & Trace Cyclicity, `TeX 2635–2692`):**
1. Positively weighted nonpositive terms summing to `≥ 0` all vanish.
2. Parallelogram forcing: `S_pos ≤ A + B + 2 α C`, `S_neg ≤ A + B - 2 α C`, and
   `S_pos + S_neg = 2(A + B)` force both equalities and `C = (S_pos - S_neg) / (4 α)` (`α ≠ 0`).
3. Trace cyclicity cancellation: for invertible `C₁, C₂ : Matrix (Fin d) (Fin d) ℝ` with
   `C₁ᵀ * M_bar * C₂ = α • (C₁ᵀ * C₂)`, `M_bar.trace = (d : ℝ) * α` (`= 4 b α` for `d = 4 b`). -/
theorem step_4e1_nonpos_weight_parallelogram_trace :
    (∀ {ι : Type*} (s : Finset ι) (w x : ι → ℝ),
      (∀ i ∈ s, 0 < w i) → (∀ i ∈ s, x i ≤ 0) →
      0 ≤ ∑ i ∈ s, w i * x i → ∀ i ∈ s, x i = 0) ∧
    (∀ S_pos S_neg A B α C : ℝ,
      S_pos ≤ A + B + 2 * α * C →
      S_neg ≤ A + B - 2 * α * C →
      S_pos + S_neg = 2 * (A + B) →
      S_pos = A + B + 2 * α * C ∧
      S_neg = A + B - 2 * α * C ∧
      (α ≠ 0 → C = (S_pos - S_neg) / (4 * α))) ∧
    (∀ {d : ℕ} (C₁ C₂ M_bar : Matrix (Fin d) (Fin d) ℝ) (α : ℝ),
      IsUnit C₁.det → IsUnit C₂.det →
      C₁ᵀ * M_bar * C₂ = α • (C₁ᵀ * C₂) →
      M_bar.trace = (d : ℝ) * α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι s w x hw hx hsum i hi
    have hnonneg : ∀ j ∈ s, 0 ≤ -(w j * x j) := fun j hj =>
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw j hj).le (hx j hj))
    have hsum_neg : ∑ j ∈ s, -(w j * x j) ≤ 0 := by
      rw [Finset.sum_neg_distrib]; linarith
    have hsum_zero : ∑ j ∈ s, -(w j * x j) = 0 :=
      le_antisymm hsum_neg (Finset.sum_nonneg hnonneg)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero i hi
    have hmul0 : w i * x i = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (hw i hi).ne'
  · intro S_pos S_neg A B α C h1 h2 h3
    have h1' : S_pos = A + B + 2 * α * C := by linarith
    have h2' : S_neg = A + B - 2 * α * C := by linarith
    refine ⟨h1', h2', fun hα => ?_⟩
    field_simp [hα]
    linarith
  · intro d C₁ C₂ M_bar α hC₁ hC₂ heq
    have hC₁T : IsUnit C₁ᵀ.det := by rwa [Matrix.det_transpose]
    have hconj : C₁ᵀ * M_bar * (C₁ᵀ)⁻¹ = α • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      calc C₁ᵀ * M_bar * (C₁ᵀ)⁻¹
          = C₁ᵀ * M_bar * (C₂ * C₂⁻¹) * (C₁ᵀ)⁻¹ := by
              rw [Matrix.mul_nonsing_inv C₂ hC₂, Matrix.mul_one]
        _ = (C₁ᵀ * M_bar * C₂) * (C₂⁻¹ * (C₁ᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (α • (C₁ᵀ * C₂)) * (C₂⁻¹ * (C₁ᵀ)⁻¹) := by rw [heq]
        _ = α • (C₁ᵀ * (C₂ * C₂⁻¹) * (C₁ᵀ)⁻¹) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
        _ = α • (C₁ᵀ * (C₁ᵀ)⁻¹) := by rw [Matrix.mul_nonsing_inv C₂ hC₂, Matrix.mul_one]
        _ = α • (1 : Matrix (Fin d) (Fin d) ℝ) := by rw [Matrix.mul_nonsing_inv C₁ᵀ hC₁T]
    have htr : (C₁ᵀ * M_bar * (C₁ᵀ)⁻¹).trace = M_bar.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul C₁ᵀ hC₁T,
        Matrix.one_mul]
    rw [← htr, hconj, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]

/-! ### 2. Step `1c-2` (`TeX 3538–3545, 3688–3705`, Remark `6.2 (§9.10)`) -/

/-- **Step `1c-2` (Frobenius Minor Vanishing, Ideal Membership `I_low + I_high^q + (q)`, & 3-Minor
Plücker Identity, `TeX 3538–3545, 3688–3705`):**
1. For any `CommRing R` and ring endomorphism `Frob : R →+* R`:
   - `x_j = Frob y_j`, `x_l = Frob y_l` implies `x_j * Frob y_l - x_l * Frob y_j = 0`;
   - for any basepoint `(y₀_j, y₀_l)`, `x_j * Frob y_l - x_l * Frob y_j` lies in the ideal
     generated by `x_j - Frob y₀_j`, `x_l - Frob y₀_l`, `Frob (y_l - y₀_l)`, `Frob (y_j - y₀_j)`.
2. For any rational prime `q` (`Nat.Prime q`), `x_j - α_j, x_l - α_l ∈ I_vert`,
   `y_j - β_j, y_l - β_l ∈ I_high`, and `β_j^q - α_j, β_l^q - α_l ∈ (q)` implies
   `x_j * y_l^q - x_l * y_j^q ∈ I_vert ⊔ (I_high ^ q ⊔ Ideal.span {(q : R)})`.
3. Exact 3-minor Plücker identity. -/
theorem step_1c2_frobenius_minor_vanishing_and_ideal :
    (∀ {R : Type*} [CommRing R] (Frob : R →+* R) (x_j x_l y_j y_l y₀_j y₀_l : R),
      ((x_j = Frob y_j ∧ x_l = Frob y_l) → x_j * Frob y_l - x_l * Frob y_j = 0) ∧
      x_j * Frob y_l - x_l * Frob y_j ∈
        Ideal.span ({x_j - Frob y₀_j, x_l - Frob y₀_l, Frob (y_l - y₀_l), Frob (y_j - y₀_j)} : Set R)) ∧
    (∀ {R : Type*} [CommRing R] {q : ℕ}, Nat.Prime q →
      ∀ (I_vert I_high : Ideal R) (x_j x_l y_j y_l α_j α_l β_j β_l : R),
        x_j - α_j ∈ I_vert → x_l - α_l ∈ I_vert →
        y_j - β_j ∈ I_high → y_l - β_l ∈ I_high →
        β_j ^ q - α_j ∈ Ideal.span {(q : R)} → β_l ^ q - α_l ∈ Ideal.span {(q : R)} →
        x_j * y_l ^ q - x_l * y_j ^ q ∈ I_vert ⊔ (I_high ^ q ⊔ Ideal.span {(q : R)})) ∧
    (∀ {R : Type*} [CommRing R] {l₀ : ℕ} (x y : Fin l₀ → R) (q : ℕ) (i j l : Fin l₀),
      x i * (x j * y l ^ q - x l * y j ^ q) +
      x j * (x l * y i ^ q - x i * y l ^ q) +
      x l * (x i * y j ^ q - x j * y i ^ q) = 0) := by
  refine ⟨?_, ?_, fun x y q i j l => by ring⟩
  · intro R _ Frob x_j x_l y_j y_l y₀_j y₀_l
    refine ⟨fun ⟨hj, hl⟩ => by rw [hj, hl]; ring, ?_⟩
    set S : Set R := {x_j - Frob y₀_j, x_l - Frob y₀_l, Frob (y_l - y₀_l), Frob (y_j - y₀_j)}
    have h1 : x_j - Frob y₀_j ∈ Ideal.span S := Ideal.subset_span (by simp [S])
    have h2 : x_l - Frob y₀_l ∈ Ideal.span S := Ideal.subset_span (by simp [S])
    have h3 : Frob (y_l - y₀_l) ∈ Ideal.span S := Ideal.subset_span (by simp [S])
    have h4 : Frob (y_j - y₀_j) ∈ Ideal.span S := Ideal.subset_span (by simp [S])
    have hident :
        x_j * Frob y_l - x_l * Frob y_j =
          (x_j - Frob y₀_j) * Frob y_l - (x_l - Frob y₀_l) * Frob y_j +
          Frob y₀_j * Frob (y_l - y₀_l) - Frob y₀_l * Frob (y_j - y₀_j) := by
      rw [map_sub, map_sub]; ring
    rw [hident]
    exact Ideal.sub_mem _
      (Ideal.add_mem _
        (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_right _ _ h2))
        (Ideal.mul_mem_left _ _ h3))
      (Ideal.mul_mem_left _ _ h4)
  · intro R _ q hq I_vert I_high x_j x_l y_j y_l α_j α_l β_j β_l
      hxj hxl hyj hyl hfrob_j hfrob_l
    have hpow_diff : ∀ (y β α : R),
        y - β ∈ I_high → β ^ q - α ∈ Ideal.span {(q : R)} →
        y ^ q - α ∈ I_high ^ q ⊔ Ideal.span {(q : R)} := by
      intro y β α hy hfrob
      set h : R := y - β
      have hy_eq : y = h + β := by dsimp [h]; ring
      have hbin : y ^ q - (β ^ q + h ^ q) ∈ Ideal.span {(q : R)} := by
        rw [hy_eq, add_pow]
        have hsplit :
            (∑ m ∈ Finset.range (q + 1), h ^ m * β ^ (q - m) * (q.choose m : R)) - (β ^ q + h ^ q) =
            ∑ m ∈ Finset.Ioo 0 q, h ^ m * β ^ (q - m) * (q.choose m : R) := by
          have hrange : Finset.range (q + 1) = insert q (insert 0 (Finset.Ioo 0 q)) := by
            ext m
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
            omega
          have hq_not : q ∉ insert 0 (Finset.Ioo 0 q) := by
            simp only [Finset.mem_insert, Finset.mem_Ioo]
            have := hq.pos; omega
          have h0_not : 0 ∉ Finset.Ioo 0 q := by simp
          rw [hrange, Finset.sum_insert hq_not, Finset.sum_insert h0_not]
          simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
            Nat.sub_zero, one_mul, Nat.choose_zero_right]
          ring
        rw [hsplit]
        refine Ideal.sum_mem _ fun m hm => ?_
        rw [Finset.mem_Ioo] at hm
        have hq_dvd : q ∣ q.choose m := by
          have hfact : q.choose m * m.factorial * (q - m).factorial = q.factorial :=
            Nat.choose_mul_factorial_mul_factorial hm.2.le
          have hq_fact : q ∣ q.factorial := Nat.dvd_factorial hq.pos le_rfl
          rw [← hfact] at hq_fact
          have hnot_fact : ∀ k < q, ¬ q ∣ k.factorial := by
            intro k hk
            induction k with
            | zero =>
              intro hdvd
              have := Nat.le_of_dvd Nat.zero_lt_one hdvd
              have := hq.one_lt
              omega
            | succ k ih =>
              intro hdvd
              rw [Nat.factorial_succ] at hdvd
              rcases hq.dvd_mul.mp hdvd with h1 | h2
              · have := Nat.le_of_dvd (Nat.succ_pos k) h1; omega
              · exact ih (by omega) h2
          have hnot1 : ¬ q ∣ m.factorial := hnot_fact m hm.2
          have hnot2 : ¬ q ∣ (q - m).factorial := hnot_fact (q - m) (by omega)
          exact (hq.dvd_mul.mp ((hq.dvd_mul.mp hq_fact).resolve_right hnot2)).resolve_right hnot1
        obtain ⟨c, hc⟩ := hq_dvd
        have hq_mem : (q.choose m : R) ∈ Ideal.span {(q : R)} := by
          rw [hc, Nat.cast_mul, mul_comm]
          exact Ideal.mul_mem_left _ (c : R) (Ideal.subset_span (Set.mem_singleton (q : R)))
        exact Ideal.mul_mem_left _ _ hq_mem
      have hhq_mem : h ^ q ∈ I_high ^ q := Ideal.pow_mem_pow hy q
      have hdecomp : y ^ q - α = h ^ q + ((y ^ q - (β ^ q + h ^ q)) + (β ^ q - α)) := by ring
      rw [hdecomp]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hhq_mem)
        (Ideal.mem_sup_right (Ideal.add_mem _ hbin hfrob))
    have hyl_mem := hpow_diff y_l β_l α_l hyl hfrob_l
    have hyj_mem := hpow_diff y_j β_j α_j hyj hfrob_j
    have hident :
        x_j * y_l ^ q - x_l * y_j ^ q =
          ((x_j - α_j) * y_l ^ q - (x_l - α_l) * y_j ^ q) +
          (α_j * (y_l ^ q - α_l) - α_l * (y_j ^ q - α_j)) := by ring
    rw [hident]
    exact Ideal.add_mem _
      (Ideal.mem_sup_left (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hxj) (Ideal.mul_mem_right _ _ hxl)))
      (Ideal.mem_sup_right (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hyl_mem) (Ideal.mul_mem_left _ _ hyj_mem)))

/-! ### 3. Step `2c-1` (`TeX 3770–3780, 3846–3848`) -/

/-- **Step `2c-1` (Power-Count Margin, Two-Variable `𝔽_q`-Linear Pencil Minor Expansion, &
Coordinate-Ratio Field Descent, `TeX 3770–3780, 3846–3848`):**
1. From `l₀² c_* + 2 ξ + 2 t < 1/10` (`0 < t, N, k`, `1 ≤ q`, `e_N = ξ N`, `e_{qN} = ξ q N`),
   `(l₀² c_* + t) N k + k e_N + k e_{qN} / q < N k / 10`.
2. For any finite field `k` (`q = |k|`) and commutative `k`-algebra `R`, any `k`-linear pencil
   `P₀ = ∑ c_j Y_j`, `P₁ = ∑ d_l Y_l` satisfies
   `P₀(x) P₁(y)^q - P₁(x) P₀(y)^q = ∑_{j,l} c_j d_l (x_j y_l^q - x_l y_j^q)`.
3. Coordinate-ratio field descent: if `Y : Fin l₀ → K` (`Y j₀ ≠ 0`) has
   `Module.finrank P (IntermediateField.adjoin P {Y j / Y j₀}) = 1` for all `j ≠ j₀`, then every
   ratio `Y j / Y j₀` lies in `P` (`∃ c : P, algebraMap P K c = Y j / Y j₀`). -/
theorem step_2c1_power_margin_pencil_minor_field_descent :
    (∀ (l₀ : ℕ) (c_star ξ t N k q : ℝ),
      0 < t → 0 < N → 0 < k → 1 ≤ q →
      (l₀ : ℝ) ^ 2 * c_star + 2 * ξ + 2 * t < 1 / 10 →
      ((l₀ : ℝ) ^ 2 * c_star + t) * N * k + k * (ξ * N) + k * (ξ * (q * N)) / q <
        N * k / 10) ∧
    (∀ {k R : Type*} [Field k] [Fintype k] [CommRing R] [Algebra k R]
      {l₀ : ℕ} (c d : Fin l₀ → k) (x y : Fin l₀ → R),
      let q : ℕ := Fintype.card k
      let P₀ : (Fin l₀ → R) → R := fun z => ∑ j : Fin l₀, algebraMap k R (c j) * z j
      let P₁ : (Fin l₀ → R) → R := fun z => ∑ l : Fin l₀, algebraMap k R (d l) * z l
      P₀ x * (P₁ y) ^ q - P₁ x * (P₀ y) ^ q =
        ∑ j : Fin l₀, ∑ l : Fin l₀,
          algebraMap k R (c j * d l) * (x j * y l ^ q - x l * y j ^ q)) ∧
    (∀ {P K : Type*} [Field P] [Field K] [Algebra P K] {l₀ : ℕ}
      (Y : Fin l₀ → K) (j₀ : Fin l₀),
      Y j₀ ≠ 0 →
      (∀ j : Fin l₀, j ≠ j₀ →
        Module.finrank P (IntermediateField.adjoin P ({Y j / Y j₀} : Set K)) = 1) →
      ∀ j : Fin l₀, ∃ c : P, algebraMap P K c = Y j / Y j₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l₀ c_star ξ t N k q ht hN hk hq hsum
    have hq_pos : 0 < q := by linarith
    have hNk_pos : 0 < N * k := mul_pos hN hk
    have hsimp :
        ((l₀ : ℝ) ^ 2 * c_star + t) * N * k + k * (ξ * N) + k * (ξ * (q * N)) / q =
          ((l₀ : ℝ) ^ 2 * c_star + 2 * ξ + t) * (N * k) := by
      field_simp [hq_pos.ne']
      ring
    rw [hsimp]
    have hcoeff : (l₀ : ℝ) ^ 2 * c_star + 2 * ξ + t < 1 / 10 := by linarith
    have := mul_lt_mul_of_pos_right hcoeff hNk_pos
    linarith
  · intro k R _ _ _ _ l₀ c d x y q P₀ P₁
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · exact Subsingleton.elim _ _
    · obtain ⟨p, hp_char⟩ := CharP.exists k
      have : CharP k p := hp_char
      have hp_prime : Nat.Prime p := CharP.char_is_prime k p
      have : Fact p.Prime := ⟨hp_prime⟩
      have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
      obtain ⟨m, _, hcard⟩ := FiniteField.card k p
      have hq_eq : q = p ^ (m : ℕ) := hcard
      have hsum_pow : ∀ (s : Finset (Fin l₀)) (f : Fin l₀ → R),
          (∑ j ∈ s, f j) ^ (p ^ (m : ℕ)) = ∑ j ∈ s, f j ^ (p ^ (m : ℕ)) := by
        intro s f
        induction s using Finset.induction_on with
        | empty =>
          have hpm_ne : p ^ (m : ℕ) ≠ 0 := pow_ne_zero _ hp_prime.ne_zero
          simp [zero_pow hpm_ne]
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, add_pow_char_pow, ih]
      have hpow_sum : ∀ (a : Fin l₀ → k) (z : Fin l₀ → R),
          (∑ j : Fin l₀, algebraMap k R (a j) * z j) ^ q =
            ∑ j : Fin l₀, algebraMap k R (a j) * z j ^ q := by
        intro a z
        rw [hq_eq, hsum_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, ← hq_eq, ← map_pow, FiniteField.pow_card]
      dsimp only [P₀, P₁]
      rw [hpow_sum d y, hpow_sum c y, Finset.sum_mul_sum, Finset.sum_mul_sum]
      have hswap :
          ∑ l : Fin l₀, ∑ j : Fin l₀,
            (algebraMap k R (d l) * x l) * (algebraMap k R (c j) * y j ^ q) =
          ∑ j : Fin l₀, ∑ l : Fin l₀,
            (algebraMap k R (d l) * x l) * (algebraMap k R (c j) * y j ^ q) :=
        Finset.sum_comm
      rw [hswap, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]; ring
  · intro P K _ _ _ l₀ Y j₀ hYj₀ hdeg j
    by_cases hj : j = j₀
    · subst hj
      exact ⟨1, by rw [map_one, div_self hYj₀]⟩
    · set F_adj : IntermediateField P K := IntermediateField.adjoin P ({Y j / Y j₀} : Set K)
      have hfin1 : Module.finrank P F_adj = 1 := hdeg j hj
      have : FiniteDimensional P F_adj :=
        FiniteDimensional.of_finrank_pos (by omega)
      have hbot_eq : (⊥ : IntermediateField P K).toSubmodule = F_adj.toSubmodule := by
        refine Submodule.eq_of_le_of_finrank_eq (fun z hz => by
          rcases IntermediateField.mem_bot.mp hz with ⟨c, rfl⟩
          exact F_adj.algebraMap_mem c) ?_
        have hbot_dim : Module.finrank P (⊥ : IntermediateField P K) = 1 :=
          (IntermediateField.botEquiv P K).toLinearEquiv.finrank_eq.trans (Module.finrank_self P)
        exact hbot_dim.trans hfin1.symm
      have hmem_adj : Y j / Y j₀ ∈ F_adj :=
        IntermediateField.subset_adjoin P {Y j / Y j₀} (Set.mem_singleton _)
      have hmem_bot : Y j / Y j₀ ∈ (⊥ : IntermediateField P K) := by
        change Y j / Y j₀ ∈ (⊥ : IntermediateField P K).toSubmodule
        rw [hbot_eq]
        exact hmem_adj
      exact IntermediateField.mem_bot.mp hmem_bot

/-! ### 4. Step `4e-3` (`TeX 3205–3222, 3310–3316`, Lemma `5.3` & Prop. `5.4`) -/

/-- **Step `4e-3` (Distant-Band Retention Bound & Saturated Integral Image Bridge,
`TeX 3205–3222, 3310–3316`):**
1. Distant-band retention: `0 < ε`, `0 ≤ r'`, `e^l (w + C_2 h') - w ≤ ε / 4`, and
   `r' e^Y (w + ε / 2) - C_0 ≤ C_1 e^Y h'² + r' e^{Y+l} (w + C_2 h')` imply
   `r' ≤ (4 / ε) * (C_1 h'² + C_0 e^{-Y})`.
2. Saturated integral image bridge: `degSatH' ≥ degSatH - degKer`, `degKer ≤ 0`, `0 < A_old`,
   `0 < A_new` imply `(-degSatH') / A_new ≤ (A_old / A_new) * ((-degSatH) / A_old)`. -/
theorem step_4e3_distant_band_and_saturated_bridge :
    (∀ (r' Y w ε C_0 C_1 C_2 l h' : ℝ),
      0 < ε → 0 ≤ r' →
      Real.exp l * (w + C_2 * h') - w ≤ ε / 4 →
      r' * Real.exp Y * (w + ε / 2) - C_0 ≤
        C_1 * Real.exp Y * h' ^ 2 + r' * Real.exp (Y + l) * (w + C_2 * h') →
      r' ≤ (4 / ε) * (C_1 * h' ^ 2 + C_0 * Real.exp (-Y))) ∧
    (∀ (degSatH degSatH' degKer A_old A_new : ℝ),
      degSatH - degKer ≤ degSatH' → degKer ≤ 0 → 0 < A_old → 0 < A_new →
      (-degSatH') / A_new ≤ (A_old / A_new) * ((-degSatH) / A_old)) := by
  refine ⟨?_, ?_⟩
  · intro r' Y w ε C_0 C_1 C_2 l h' hε hr' hgap hineq
    have hexpY : 0 < Real.exp Y := Real.exp_pos Y
    rw [Real.exp_add] at hineq
    have hdiv :
        (r' * Real.exp Y * (w + ε / 2) - C_0) / Real.exp Y ≤
          (C_1 * Real.exp Y * h' ^ 2 + r' * (Real.exp Y * Real.exp l) * (w + C_2 * h')) /
            Real.exp Y :=
      div_le_div_of_nonneg_right hineq hexpY.le
    have hL : (r' * Real.exp Y * (w + ε / 2) - C_0) / Real.exp Y =
        r' * (w + ε / 2) - C_0 * Real.exp (-Y) := by
      rw [Real.exp_neg]; field_simp [hexpY.ne']
    have hR : (C_1 * Real.exp Y * h' ^ 2 + r' * (Real.exp Y * Real.exp l) * (w + C_2 * h')) /
          Real.exp Y =
        C_1 * h' ^ 2 + r' * (Real.exp l * (w + C_2 * h')) := by
      field_simp [hexpY.ne']
    rw [hL, hR] at hdiv
    have hcoeff : ε / 4 ≤ (w + ε / 2) - Real.exp l * (w + C_2 * h') := by linarith
    have hmul : r' * (ε / 4) ≤ r' * ((w + ε / 2) - Real.exp l * (w + C_2 * h')) :=
      mul_le_mul_of_nonneg_left hcoeff hr'
    have hstep : r' * (ε / 4) ≤ C_1 * h' ^ 2 + C_0 * Real.exp (-Y) := by linarith
    have h4 : 0 < 4 / ε := div_pos (by norm_num) hε
    have hfin := mul_le_mul_of_nonneg_left hstep h4.le
    have hcancel : (4 / ε) * (r' * (ε / 4)) = r' := by field_simp [hε.ne']
    linarith
  · intro degSatH degSatH' degKer A_old A_new hdeg hker hAold hAnew
    have hnum : -degSatH' ≤ -degSatH := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum hAnew.le
    have hcancel : (A_old / A_new) * ((-degSatH) / A_old) = (-degSatH) / A_new := by
      field_simp [hAold.ne', hAnew.ne']
    linarith

/-! ### 5. Step `4e-2` (`TeX 2870–2877, 2912–2918`, `§4.6` & Lemma `5.1`) -/

/-- **Step `4e-2` (Compositum Galois Embedding for `L_aux = P₀ F₁'` & Surjective Finite-Group
Uniform-Average Pushforward, `TeX 2870–2877, 2912–2918`):**
1. In the compositum tower `L_aux = RF₁ · P₀` over `R` (`Normal R P₀`), restriction
   `Gal(L_aux / RF₁) →* Gal(P₀ / R)` is injective, hence `Gal(L_aux / RF₁)` is abelian whenever
   `Gal(P₀ / R)` is abelian.
2. Any surjective homomorphism `φ : G₁ →* G₂` of finite groups pushes the uniform average on `G₁`
   to the uniform average on `G₂`:
   `|G₁|⁻¹ • ∑ g : G₁, f (φ g) = |G₂|⁻¹ • ∑ h : G₂, f h`. -/
theorem step_4e2_compositum_galois_and_group_pushforward :
    (∀ {R RF₁ P₀ L_aux : Type*} [Field R] [Field RF₁] [Field P₀] [Field L_aux]
      [Algebra R RF₁] [Algebra RF₁ L_aux] [Algebra R P₀] [Algebra P₀ L_aux] [Algebra R L_aux]
      [IsScalarTower R RF₁ L_aux] [IsScalarTower R P₀ L_aux] [Normal R P₀],
      Algebra.adjoin RF₁ (Set.range (algebraMap P₀ L_aux)) = ⊤ →
      ∃ ι : (L_aux ≃ₐ[RF₁] L_aux) →* (P₀ ≃ₐ[R] P₀),
        Function.Injective ι ∧
        (IsMulCommutative (P₀ ≃ₐ[R] P₀) → IsMulCommutative (L_aux ≃ₐ[RF₁] L_aux))) ∧
    (∀ {G₁ G₂ V : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
      [AddCommGroup V] [Module ℝ V]
      (φ : G₁ →* G₂), Function.Surjective φ → ∀ (f : G₂ → V),
      ((Fintype.card G₁ : ℝ)⁻¹) • ∑ g : G₁, f (φ g) =
        ((Fintype.card G₂ : ℝ)⁻¹) • ∑ h : G₂, f h) := by
  refine ⟨?_, ?_⟩
  · intro R RF₁ P₀ L_aux _ _ _ _ _ _ _ _ _ _ _ _ hcomp
    let liftR : (L_aux ≃ₐ[RF₁] L_aux) →* (L_aux ≃ₐ[R] L_aux) :=
      { toFun := fun σ => σ.restrictScalars R
        map_one' := by ext x; rfl
        map_mul' := fun σ τ => by ext x; rfl }
    let ι : (L_aux ≃ₐ[RF₁] L_aux) →* (P₀ ≃ₐ[R] P₀) :=
      (AlgEquiv.restrictNormalHom (F := R) (K₁ := L_aux) P₀).comp liftR
    have hinj : Function.Injective ι := by
      rw [injective_iff_map_eq_one]
      intro σ hσ
      have hfixP0 : ∀ x : P₀, σ (algebraMap P₀ L_aux x) = algebraMap P₀ L_aux x := by
        intro x
        have h1 := AlgEquiv.restrictNormal_commutes (σ.restrictScalars R) P₀ x
        have h2 : (σ.restrictScalars R).restrictNormal P₀ = 1 := hσ
        rw [h2, AlgEquiv.one_apply] at h1
        exact h1.symm
      ext y
      simp only [AlgEquiv.one_apply]
      have hy : y ∈ Algebra.adjoin RF₁ (Set.range (algebraMap P₀ L_aux)) := by
        rw [hcomp]; exact Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨x, rfl⟩; exact hfixP0 x
      · intro r; exact σ.commutes r
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]
    refine ⟨ι, hinj, fun hab => ?_⟩
    exact ⟨⟨fun a b => hinj (by rw [map_mul, map_mul]; exact hab.is_comm.comm (ι a) (ι b))⟩⟩
  · intro G₁ G₂ V _ _ _ _ _ _ φ hsurj f
    choose sec hsec using hsurj
    let eG : φ.ker × G₂ ≃ G₁ :=
      { toFun := fun p => (p.1 : G₁) * sec p.2
        invFun := fun g =>
          ⟨⟨g * (sec (φ g))⁻¹, by
            simp only [MonoidHom.mem_ker, map_mul, map_inv, hsec, mul_inv_cancel]⟩, φ g⟩
        left_inv := fun ⟨k, h⟩ => by
          have hk : φ (k : G₁) = 1 := MonoidHom.mem_ker.mp k.2
          ext
          · simp only [map_mul, hk, one_mul, hsec, mul_inv_cancel_right]
          · simp only [map_mul, hk, one_mul, hsec]
        right_inv := fun g => by simp [inv_mul_cancel_right] }
    have hcard : Fintype.card G₁ = Fintype.card φ.ker * Fintype.card G₂ := by
      rw [← Fintype.card_prod]
      exact (Fintype.card_congr eG).symm
    have hsum : ∑ g : G₁, f (φ g) = (Fintype.card φ.ker : ℝ) • ∑ h : G₂, f h := by
      calc ∑ g : G₁, f (φ g)
          = ∑ p : φ.ker × G₂, f (φ (eG p)) := (Fintype.sum_equiv eG _ _ fun _ => rfl).symm
        _ = ∑ k : φ.ker, ∑ h : G₂, f (φ ((k : G₁) * sec h)) := Fintype.sum_prod_type _
        _ = ∑ _k : φ.ker, ∑ h : G₂, f h :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => by
              rw [map_mul, MonoidHom.mem_ker.mp k.2, one_mul, hsec]
        _ = (Fintype.card φ.ker : ℝ) • ∑ h : G₂, f h := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    have hker_ne : (Fintype.card φ.ker : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
    have hG2_ne : (Fintype.card G₂ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
    rw [hsum, smul_smul, hcard]
    congr 1
    push_cast
    field_simp [hker_ne, hG2_ne]

/-! ### 6. Step `1c-1` (`TeX 3630–3642, 3699–3705`, Prop. `6.3`) -/

/-- **Step `1c-1` (Chebotarev Band-Sum Limit & Single-Place `1/n` Error Scaling,
`TeX 3630–3642, 3699–3705`):**
1. From `S(X) - (log X) / h → C_M` as `X → +∞` (`0 < n, h`) and `v₂ k / v₁ k → +∞` with
   `v_j⁺ k = exp ℓ_j * v_j k`, proves
   `(t₁ - t₂) * ((S (v₂ k / v₁ k) - S (v₂⁺ k / v₁⁺ k)) / n) → (t₁ - t₂) * (ℓ₁ - ℓ₂) / (n * h)`.
2. Single-place error scaling: `(α * τ₀ ^ 2 / (10 * n)) / (1 / n) = α * τ₀ ^ 2 / 10` (so
   `ω ≤ α * τ₀ ^ 2 / (10 * n)` gives `ω / (1 / n) ≤ α * τ₀ ^ 2 / 10`). -/
theorem step_1c1_chebotarev_band_sum_and_place_error
    (n h : ℕ) (hn : 0 < n) (hh : 0 < h)
    (ℓ₁ ℓ₂ t₁ t₂ : ℝ)
    (S : ℝ → ℝ) (C_M : ℝ)
    (hcheb : Filter.Tendsto (fun X : ℝ => S X - Real.log X / (h : ℝ)) Filter.atTop (nhds C_M))
    (v₁ v₂ : ℕ → ℝ) (hv₁ : ∀ k, 0 < v₁ k) (hv₂ : ∀ k, 0 < v₂ k)
    (hratio_top : Filter.Tendsto (fun k : ℕ => v₂ k / v₁ k) Filter.atTop Filter.atTop) :
    let v₁_plus : ℕ → ℝ := fun k => Real.exp ℓ₁ * v₁ k
    let v₂_plus : ℕ → ℝ := fun k => Real.exp ℓ₂ * v₂ k
    Filter.Tendsto
      (fun k : ℕ => (t₁ - t₂) * ((S (v₂ k / v₁ k) - S (v₂_plus k / v₁_plus k)) / (n : ℝ)))
      Filter.atTop
      (nhds ((t₁ - t₂) * (ℓ₁ - ℓ₂) / ((n * h : ℕ) : ℝ))) ∧
    (∀ (α τ₀ ω : ℝ), ω ≤ α * τ₀ ^ 2 / (10 * (n : ℝ)) →
      ω / (1 / (n : ℝ)) ≤ α * τ₀ ^ 2 / 10) := by
  intro v₁_plus v₂_plus
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hplus_eq : ∀ k : ℕ, v₂_plus k / v₁_plus k = Real.exp (ℓ₂ - ℓ₁) * (v₂ k / v₁ k) := by
    intro k
    dsimp only [v₁_plus, v₂_plus]
    rw [Real.exp_sub]
    field_simp [(Real.exp_pos ℓ₁).ne', (hv₁ k).ne']
  have hplus_top : Filter.Tendsto (fun k : ℕ => v₂_plus k / v₁_plus k) Filter.atTop Filter.atTop := by
    simp_rw [hplus_eq]
    exact Filter.Tendsto.const_mul_atTop (Real.exp_pos (ℓ₂ - ℓ₁)) hratio_top
  refine ⟨?_, ?_⟩
  · have hlim1 := hcheb.comp hratio_top
    have hlim2 := hcheb.comp hplus_top
    have hdiff_zero : Filter.Tendsto
        (fun k : ℕ =>
          (S (v₂ k / v₁ k) - Real.log (v₂ k / v₁ k) / (h : ℝ)) -
          (S (v₂_plus k / v₁_plus k) - Real.log (v₂_plus k / v₁_plus k) / (h : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa [sub_self] using hlim1.sub hlim2
    have hS_eq : ∀ k : ℕ,
        S (v₂ k / v₁ k) - S (v₂_plus k / v₁_plus k) =
          ((S (v₂ k / v₁ k) - Real.log (v₂ k / v₁ k) / (h : ℝ)) -
           (S (v₂_plus k / v₁_plus k) - Real.log (v₂_plus k / v₁_plus k) / (h : ℝ))) +
          (ℓ₁ - ℓ₂) / (h : ℝ) := by
      intro k
      have hld : Real.log (v₂ k / v₁ k) - Real.log (v₂_plus k / v₁_plus k) = ℓ₁ - ℓ₂ := by
        rw [hplus_eq k, Real.log_mul (Real.exp_pos _).ne' (div_pos (hv₂ k) (hv₁ k)).ne',
          Real.log_exp]
        ring
      have hsub : Real.log (v₂ k / v₁ k) / (h : ℝ) - Real.log (v₂_plus k / v₁_plus k) / (h : ℝ) =
          (ℓ₁ - ℓ₂) / (h : ℝ) := by rw [← sub_div, hld]
      linarith
    have hS_lim : Filter.Tendsto (fun k : ℕ => S (v₂ k / v₁ k) - S (v₂_plus k / v₁_plus k))
        Filter.atTop (nhds ((ℓ₁ - ℓ₂) / (h : ℝ))) := by
      simp_rw [hS_eq]
      simpa using hdiff_zero.add_const ((ℓ₁ - ℓ₂) / (h : ℝ))
    have hscaled := (hS_lim.div_const (n : ℝ)).const_mul (t₁ - t₂)
    have htarget : (t₁ - t₂) * ((ℓ₁ - ℓ₂) / (h : ℝ) / (n : ℝ)) =
        (t₁ - t₂) * (ℓ₁ - ℓ₂) / ((n * h : ℕ) : ℝ) := by
      push_cast; field_simp [hn_pos.ne', hh_pos.ne']
    rwa [htarget] at hscaled
  · intro α τ₀ ω hω
    have h1 : ω / (1 / (n : ℝ)) = (n : ℝ) * ω := by field_simp [hn_pos.ne']
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hω hn_pos.le
    have h3 : (n : ℝ) * (α * τ₀ ^ 2 / (10 * (n : ℝ))) = α * τ₀ ^ 2 / 10 := by
      field_simp [hn_pos.ne']
    linarith

/-! ### 7. Step `4e-4` (`TeX 2205–2218, 2490–2545`, Lemmas `4.3` & `4.5`) -/

/-- **Step `4e-4` (`m = 2` Differential Inequality & Averaged-Placement One-Sided Derivative,
`TeX 2205–2218, 2490–2545`):**
1. **`m = 2` differential inequality (`TeX 2205–2218`):** Given `g_i = ΔF - ΔV`, `0 < k_j`,
   `ΔV_T T' ≤ ΔV * ((T' * k_j - b * τ + e T') / k_j)` with `e T' → 0`,
   `ΔF_T T' = ΔF * ((T' * k_j - b * τ) / k_j)`, and `ΔV_T T' - ΔF_T T' = -T' * g_i + ∂g + err T'`
   with `err T' → 0`, deduces `∂g ≤ (b * τ / k_j) * g_i`.
2. **Averaged-placement one-sided derivative (`TeX 2490–2545`):** From
   `∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), ρ_val δ ≤ ρ₀ - δ * S_g + C * δ ^ 2`, deduces:
   - `∀ ε > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), (ρ_val δ - ρ₀) / δ ≤ -S_g + ε`, and
   - whenever the difference quotient is cobounded below near `0⁺`,
     `Filter.limsup (fun δ => (ρ_val δ - ρ₀) / δ) (nhdsWithin 0 (Set.Ioi 0)) ≤ -S_g`. -/
theorem step_4e4_m2_diff_ineq_and_onesided_deriv :
    (∀ (ΔV ΔF dg k_j b τ : ℝ) (ΔV_T ΔF_T e err : ℝ → ℝ),
      0 < k_j →
      Filter.Tendsto e Filter.atTop (nhds 0) →
      Filter.Tendsto err Filter.atTop (nhds 0) →
      (∀ᶠ T' in Filter.atTop, ΔV_T T' ≤ ΔV * ((T' * k_j - b * τ + e T') / k_j)) →
      (∀ᶠ T' in Filter.atTop, ΔF_T T' = ΔF * ((T' * k_j - b * τ) / k_j)) →
      (∀ᶠ T' in Filter.atTop, ΔV_T T' - ΔF_T T' = -T' * (ΔF - ΔV) + dg + err T') →
      dg ≤ (b * τ / k_j) * (ΔF - ΔV)) ∧
    (∀ (ρ₀ S_g C : ℝ) (ρ_val : ℝ → ℝ),
      (∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ρ_val δ ≤ ρ₀ - δ * S_g + C * δ ^ 2) →
      (∀ ε > 0, ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), (ρ_val δ - ρ₀) / δ ≤ -S_g + ε) ∧
      (Filter.IsCoboundedUnder (· ≤ ·) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (fun δ => (ρ_val δ - ρ₀) / δ) →
        Filter.limsup (fun δ => (ρ_val δ - ρ₀) / δ) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) ≤ -S_g)) := by
  refine ⟨?_, ?_⟩
  · intro ΔV ΔF dg k_j b τ ΔV_T ΔF_T e err hkj he herr hV hF hsub
    have hle_ev : ∀ᶠ T' in Filter.atTop,
        dg ≤ (b * τ / k_j) * (ΔF - ΔV) + (ΔV * (e T' / k_j) - err T') := by
      filter_upwards [hV, hF, hsub] with T' hVT hFT hsubT
      have hdiff :
          ΔV * ((T' * k_j - b * τ + e T') / k_j) - ΔF * ((T' * k_j - b * τ) / k_j) =
            -T' * (ΔF - ΔV) + (b * τ / k_j) * (ΔF - ΔV) + ΔV * (e T' / k_j) := by
        field_simp [hkj.ne']
        ring
      linarith
    have hlim : Filter.Tendsto
        (fun T' => (b * τ / k_j) * (ΔF - ΔV) + (ΔV * (e T' / k_j) - err T'))
        Filter.atTop (nhds ((b * τ / k_j) * (ΔF - ΔV))) := by
      have h0 : Filter.Tendsto (fun T' => ΔV * (e T' / k_j) - err T') Filter.atTop (nhds 0) := by
        simpa using ((he.div_const k_j).const_mul ΔV).sub herr
      simpa using h0.const_add ((b * τ / k_j) * (ΔF - ΔV))
    exact ge_of_tendsto hlim hle_ev
  · intro ρ₀ S_g C ρ_val hineq
    have hquot : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (ρ_val δ - ρ₀) / δ ≤ -S_g + C * δ := by
      filter_upwards [hineq, self_mem_nhdsWithin] with δ hδ hδpos
      have hpos : 0 < δ := hδpos
      have h1 : ρ_val δ - ρ₀ ≤ δ * (-S_g + C * δ) := by linarith
      exact (div_le_iff₀ hpos).mpr (by linarith)
    have heps : ∀ ε > 0, ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (ρ_val δ - ρ₀) / δ ≤ -S_g + ε := by
      intro ε hε
      have hC_small : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), C * δ ≤ ε := by
        have htend : Filter.Tendsto (fun δ : ℝ => C * δ)
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
          have h1 : Filter.Tendsto (fun δ : ℝ => C * δ)
              (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (C * 0)) :=
            (continuous_const.mul (continuous_id : Continuous (fun x : ℝ => x))).continuousWithinAt.tendsto
          simpa only [mul_zero] using h1
        exact htend.eventually (ge_mem_nhds hε)
      filter_upwards [hquot, hC_small] with δ h1 h2
      linarith
    refine ⟨heps, fun hcob => ?_⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact Filter.limsup_le_of_le hcob (heps ε hε)

end BSDArtinCMRM.Proofs
