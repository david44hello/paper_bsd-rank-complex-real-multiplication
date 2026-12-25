-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Proofs.ChoquetSubmodular

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Matrix

/-! ### Sections 4.1 (Weights/Interpolation) and 5.1–5.3 (Lattice Cost, Calibration, & Retention)

Builds on `ChoquetSubmodular.lean` to formalize:
1. **Section 4.1 Charged & Uncharged Choquet Restriction/Weight/Interpolation Bounds (`TeX 1836–1860`):**
   - Charged general bounds (no monotonicity of `c`): `choquetIntegral_mul_indicator_le`,
     `choquetIntegral_mul_weight_le`, `choquetIntegral_mul_weight_le_of_bound`,
     `choquetIntegral_convex_interp_le`, `choquetIntegral_const_convex_le`.
   - Uncharged class-event bounds (`c(A) + c(Aᶜ) = c(univ)`): `choquet_class_event_inter_add_compl`,
     `choquetIntegral_mul_class_indicator_le`, `choquetIntegral_mul_class_weight_le`,
     `choquetIntegral_class_convex_interp_le`.
2. **Section 5.1 (`Eq. (5.1)` `sc:cost`, `TeX 2974–2992`):** lattice submodular cost bounds
   (`sec5_cost_neg_deg_of_supermodular`, `sec5_cost_mask_inter_le`, `sec5_cost_finset_sup_le`,
   `sec5_cost_finset_sup'_le`).
3. **Section 5.2 (Lemma 5.2 `sc:calibration`, `TeX 2995–3108`):** vertical matrix determinant `b n`
   (`TeX 3063–3065`), positive-semidefinite rank-1 matrix `!![ϱ², ϱ; ϱ, 1]` + domination rigidity
   (`TeX 3080–3089`), and active-unit ambient rank ratio (`TeX 2995–3005`, `3104–3108`).
4. **Section 5.3 (Lemma 5.3 `sc:retain`, `TeX 2974–2976`, `3104–3108`, `3135–3157`):** saturated-
   quotient degree subtraction monotonicity on the primal annihilator quotient, linked via duality
   `-deg(dual join) = deg Q` to preservation of every finite upper bound on zero-centred `C_D`.
-/

section ChoquetBounds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Section 4.1 Charged Indicator-Restriction Bound (`TeX 1839`):**
For any submodular cost `c` (NOT required to be monotone!), any `0 ≤ Z ≤ M` (`0 ≤ M`), and any
event `A : Finset α`:
`L(Z · 1_A) ≤ L(Z) + M · c(A)`. -/
theorem choquetIntegral_mul_indicator_le {c : Finset α → ℝ} (hc : IsSubmodularCost c)
    {Z : α → ℝ} {M : ℝ} (hZ0 : ∀ a, 0 ≤ Z a) (hZM : ∀ a, Z a ≤ M) (hM : 0 ≤ M) (A : Finset α) :
    choquetIntegral c (fun a => if a ∈ A then Z a else 0) ≤
      choquetIntegral c Z + M * c A := by
  obtain ⟨π, hπ⟩ := exists_antitone_ordering Z
  have hfun : (fun a => if a ∈ A then Z a else 0) =
      (fun a => ∑ k : Fin (Fintype.card α),
        choquetGap Z π k * (if a ∈ choquetPrefixSet π (k.1 + 1) ∩ A then (1 : ℝ) else 0)) := by
    funext a
    conv_lhs => rw [level_decomp_eq Z π a]
    by_cases ha : a ∈ A
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ => by
        by_cases hk : a ∈ choquetPrefixSet π (k.1 + 1) <;> simp [ha, hk]
    · simp only [ha, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ => by simp [ha]
  rw [hfun]
  have hgap_bound : (∑ k : Fin (Fintype.card α), choquetGap Z π k) * c A ≤ M * c A :=
    mul_le_mul_of_nonneg_right (sum_choquetGap_le hM hZM π) (hc.nonneg A)
  calc
    choquetIntegral c (fun a => ∑ k : Fin (Fintype.card α),
        choquetGap Z π k * (if a ∈ choquetPrefixSet π (k.1 + 1) ∩ A then (1 : ℝ) else 0))
        ≤ ∑ k : Fin (Fintype.card α), choquetIntegral c (fun a =>
            choquetGap Z π k * (if a ∈ choquetPrefixSet π (k.1 + 1) ∩ A then (1 : ℝ) else 0)) :=
          choquetIntegral_finset_sum_le hc Finset.univ _
    _ = ∑ k : Fin (Fintype.card α),
          choquetGap Z π k * c (choquetPrefixSet π (k.1 + 1) ∩ A) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [choquetIntegral_smul hc (gap_nonneg_of_antitone hZ0 hπ k),
            choquetIntegral_indicator hc]
    _ ≤ ∑ k : Fin (Fintype.card α),
          choquetGap Z π k * (c (choquetPrefixSet π (k.1 + 1)) + c A) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
            (gap_nonneg_of_antitone hZ0 hπ k)
          have hsm := hc.submod (choquetPrefixSet π (k.1 + 1)) A
          have hnn := hc.nonneg (choquetPrefixSet π (k.1 + 1) ∪ A)
          linarith
    _ = (∑ k : Fin (Fintype.card α), choquetGap Z π k * c (choquetPrefixSet π (k.1 + 1))) +
        (∑ k : Fin (Fintype.card α), choquetGap Z π k) * c A := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ choquetIntegral c Z + M * c A := by
          rw [← choquetIntegral_eq_levelSum hc Z hπ]
          linarith

/-- **Section 4.1 Charged Pointwise Weight Bound (`TeX 1841–1844`):**
For any submodular cost `c`, `0 ≤ Z ≤ M`, and pointwise weight `0 ≤ w ≤ 1`:
`L(w · Z) ≤ L(Z) + M · L(w)`. -/
theorem choquetIntegral_mul_weight_le {c : Finset α → ℝ} (hc : IsSubmodularCost c)
    {Z w : α → ℝ} {M : ℝ} (hZ0 : ∀ a, 0 ≤ Z a) (hZM : ∀ a, Z a ≤ M) (hM : 0 ≤ M)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∀ a, w a ≤ 1) :
    choquetIntegral c (fun a => w a * Z a) ≤
      choquetIntegral c Z + M * choquetIntegral c w := by
  obtain ⟨πw, hπw⟩ := exists_antitone_ordering w
  have hfun : (fun a => w a * Z a) =
      (fun a => ∑ k : Fin (Fintype.card α),
        choquetGap w πw k * (if a ∈ choquetPrefixSet πw (k.1 + 1) then Z a else 0)) := by
    funext a
    conv_lhs => rw [level_decomp_eq w πw a]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by
      by_cases hk : a ∈ choquetPrefixSet πw (k.1 + 1) <;> simp [hk]
  rw [hfun]
  have hsum_w : (∑ k : Fin (Fintype.card α), choquetGap w πw k) * choquetIntegral c Z ≤
      1 * choquetIntegral c Z :=
    mul_le_mul_of_nonneg_right (sum_choquetGap_le zero_le_one hw1 πw)
      (choquetIntegral_nonneg hc hZ0)
  calc
    choquetIntegral c (fun a => ∑ k : Fin (Fintype.card α),
        choquetGap w πw k * (if a ∈ choquetPrefixSet πw (k.1 + 1) then Z a else 0))
        ≤ ∑ k : Fin (Fintype.card α), choquetIntegral c (fun a =>
            choquetGap w πw k * (if a ∈ choquetPrefixSet πw (k.1 + 1) then Z a else 0)) :=
          choquetIntegral_finset_sum_le hc Finset.univ _
    _ = ∑ k : Fin (Fintype.card α),
          choquetGap w πw k * choquetIntegral c (fun a => if a ∈ choquetPrefixSet πw (k.1 + 1) then Z a else 0) := by
          refine Finset.sum_congr rfl fun k _ =>
            choquetIntegral_smul hc (gap_nonneg_of_antitone hw0 hπw k) _
    _ ≤ ∑ k : Fin (Fintype.card α),
          choquetGap w πw k * (choquetIntegral c Z + M * c (choquetPrefixSet πw (k.1 + 1))) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (choquetIntegral_mul_indicator_le hc hZ0 hZM hM _)
            (gap_nonneg_of_antitone hw0 hπw k)
    _ = (∑ k : Fin (Fintype.card α), choquetGap w πw k) * choquetIntegral c Z +
        M * ∑ k : Fin (Fintype.card α), choquetGap w πw k * c (choquetPrefixSet πw (k.1 + 1)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ choquetIntegral c Z + M * choquetIntegral c w := by
          rw [← choquetIntegral_eq_levelSum hc w hπw]
          linarith

/-- **Uniform-Class-Bound Specialization (`TeX 1837`, `1841–1844`):**
If `c(A) ≤ C₀` for every subset `A`, then `L(w · Z) ≤ L(Z) + M · C₀`. -/
theorem choquetIntegral_mul_weight_le_of_bound {c : Finset α → ℝ} (hc : IsSubmodularCost c)
    {Z w : α → ℝ} {M C₀ : ℝ} (hZ0 : ∀ a, 0 ≤ Z a) (hZM : ∀ a, Z a ≤ M) (hM : 0 ≤ M)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∀ a, w a ≤ 1) (hC₀ : ∀ A : Finset α, c A ≤ C₀) (hC₀_nn : 0 ≤ C₀) :
    choquetIntegral c (fun a => w a * Z a) ≤ choquetIntegral c Z + M * C₀ := by
  have hLw : choquetIntegral c w ≤ C₀ := by
    obtain ⟨πw, hπw⟩ := exists_antitone_ordering w
    rw [choquetIntegral_eq_levelSum hc w hπw]
    calc
      ∑ k : Fin (Fintype.card α), choquetGap w πw k * c (choquetPrefixSet πw (k.1 + 1))
          ≤ ∑ k : Fin (Fintype.card α), choquetGap w πw k * C₀ :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hC₀ _) (gap_nonneg_of_antitone hw0 hπw k)
      _ = (∑ k : Fin (Fintype.card α), choquetGap w πw k) * C₀ := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * C₀ := mul_le_mul_of_nonneg_right (sum_choquetGap_le zero_le_one hw1 πw) hC₀_nn
      _ = C₀ := one_mul C₀
  have hbase := choquetIntegral_mul_weight_le hc hZ0 hZM hM hw0 hw1
  have hmul : M * choquetIntegral c w ≤ M * C₀ := mul_le_mul_of_nonneg_left hLw hM
  linarith

/-- **Section 4.1 Charged Vertex-Interpolation Bound (`TeX 1845–1860`):**
For finite vertices `v ∈ ι`, pointwise weights `0 ≤ w v a ≤ 1`, bounded nonnegative vertex
variables `0 ≤ Z v a ≤ M`, and uniform class cost bound `c(A) ≤ C₀`:
`L(∑_v w_v · Z_v) ≤ ∑_v L(Z_v) + |ι| · M · C₀`. -/
theorem choquetIntegral_convex_interp_le {ι : Type*} [Fintype ι] {c : Finset α → ℝ}
    (hc : IsSubmodularCost c) (w Z : ι → α → ℝ) {M C₀ : ℝ}
    (hZ0 : ∀ v a, 0 ≤ Z v a) (hZM : ∀ v a, Z v a ≤ M) (hM : 0 ≤ M)
    (hw0 : ∀ v a, 0 ≤ w v a) (hw1 : ∀ v a, w v a ≤ 1)
    (hC₀ : ∀ A : Finset α, c A ≤ C₀) (hC₀_nn : 0 ≤ C₀) :
    choquetIntegral c (fun a => ∑ v : ι, w v a * Z v a) ≤
      (∑ v : ι, choquetIntegral c (Z v)) + (Fintype.card ι : ℝ) * M * C₀ := by
  calc
    choquetIntegral c (fun a => ∑ v : ι, w v a * Z v a)
        ≤ ∑ v : ι, choquetIntegral c (fun a => w v a * Z v a) :=
          choquetIntegral_finset_sum_le hc Finset.univ _
    _ ≤ ∑ v : ι, (choquetIntegral c (Z v) + M * C₀) :=
          Finset.sum_le_sum fun v _ =>
            choquetIntegral_mul_weight_le_of_bound hc (hZ0 v) (hZM v) hM (hw0 v) (hw1 v) hC₀ hC₀_nn
    _ = (∑ v : ι, choquetIntegral c (Z v)) + (Fintype.card ι : ℝ) * M * C₀ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- **Constant-Weight Convex Combination Bound:** for constant weights `0 ≤ λ v`,
`L(∑_v λ_v · Z_v) ≤ ∑_v λ_v · L(Z_v)`. -/
theorem choquetIntegral_const_convex_le {ι : Type*} [Fintype ι] {c : Finset α → ℝ}
    (hc : IsSubmodularCost c) (lam : ι → ℝ) (hlam : ∀ v, 0 ≤ lam v) (Z : ι → α → ℝ) :
    choquetIntegral c (fun a => ∑ v : ι, lam v * Z v a) ≤
      ∑ v : ι, lam v * choquetIntegral c (Z v) := by
  calc
    choquetIntegral c (fun a => ∑ v : ι, lam v * Z v a)
        ≤ ∑ v : ι, choquetIntegral c (fun a => lam v * Z v a) :=
          choquetIntegral_finset_sum_le hc Finset.univ _
    _ = ∑ v : ι, lam v * choquetIntegral c (Z v) :=
          Finset.sum_congr rfl fun v _ => choquetIntegral_smul hc (hlam v) (Z v)

/-- **Section 4.1 Class-Event Exact Additivity & Uncharged Restriction (`TeX 1836–1838`, `1843–1844`):**
When a class event `A` satisfies `c(A) + c(Aᶜ) = c(univ)` (complementary class costs add to the
whole cost), submodularity on `(B, A)` and `(B ∪ A, Aᶜ)` yields exact additivity
`c(B ∩ A) + c(B ∩ Aᶜ) = c(B)` and uncharged restriction `c(B ∩ A) ≤ c(B)` for every `B`. -/
theorem choquet_class_event_inter_add_compl {c : Finset α → ℝ} (hc : IsSubmodularCost c)
    {A : Finset α} (hA : c A + c Aᶜ = c Finset.univ) (B : Finset α) :
    c (B ∩ A) + c (B ∩ Aᶜ) = c B ∧ c (B ∩ A) ≤ c B := by
  have h1 := hc.submod B A
  have h2 := hc.submod (B ∪ A) Aᶜ
  have hunion : (B ∪ A) ∪ Aᶜ = Finset.univ := by
    ext x; simp
  have hinter : (B ∪ A) ∩ Aᶜ = B ∩ Aᶜ := by
    ext x; simp [or_and_right]
  rw [hunion, hinter] at h2
  have hle : c (B ∩ A) + c (B ∩ Aᶜ) ≤ c B := by linarith
  have h3 := hc.submod (B ∩ A) (B ∩ Aᶜ)
  have hpart_u : (B ∩ A) ∪ (B ∩ Aᶜ) = B := by
    ext x; simp [← and_or_left]; exact fun _ => Classical.em _
  have hpart_i : (B ∩ A) ∩ (B ∩ Aᶜ) = ∅ := by
    ext x; simp; tauto
  rw [hpart_u, hpart_i, hc.empty_eq] at h3
  have heq : c (B ∩ A) + c (B ∩ Aᶜ) = c B := le_antisymm hle (by linarith)
  exact ⟨heq, by linarith [hc.nonneg (B ∩ Aᶜ)]⟩

/-- **Uncharged Indicator Restriction for Class Events:**
If `c(A) + c(Aᶜ) = c(univ)` and `0 ≤ Z`, then `L(Z · 1_A) ≤ L(Z)`. -/
theorem choquetIntegral_mul_class_indicator_le {c : Finset α → ℝ} (hc : IsSubmodularCost c)
    {Z : α → ℝ} (hZ0 : ∀ a, 0 ≤ Z a) {A : Finset α} (hA : c A + c Aᶜ = c Finset.univ) :
    choquetIntegral c (fun a => if a ∈ A then Z a else 0) ≤ choquetIntegral c Z := by
  obtain ⟨π, hπ⟩ := exists_antitone_ordering Z
  have hfun : (fun a => if a ∈ A then Z a else 0) =
      (fun a => ∑ k : Fin (Fintype.card α),
        choquetGap Z π k * (if a ∈ choquetPrefixSet π (k.1 + 1) ∩ A then (1 : ℝ) else 0)) := by
    funext a
    conv_lhs => rw [level_decomp_eq Z π a]
    by_cases ha : a ∈ A
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ => by
        by_cases hk : a ∈ choquetPrefixSet π (k.1 + 1) <;> simp [ha, hk]
    · simp only [ha, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ => by simp [ha]
  rw [hfun]
  calc
    choquetIntegral c (fun a => ∑ k : Fin (Fintype.card α),
        choquetGap Z π k * (if a ∈ choquetPrefixSet π (k.1 + 1) ∩ A then (1 : ℝ) else 0))
        ≤ ∑ k : Fin (Fintype.card α), choquetIntegral c (fun a =>
            choquetGap Z π k * (if a ∈ choquetPrefixSet π (k.1 + 1) ∩ A then (1 : ℝ) else 0)) :=
          choquetIntegral_finset_sum_le hc Finset.univ _
    _ = ∑ k : Fin (Fintype.card α),
          choquetGap Z π k * c (choquetPrefixSet π (k.1 + 1) ∩ A) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [choquetIntegral_smul hc (gap_nonneg_of_antitone hZ0 hπ k),
            choquetIntegral_indicator hc]
    _ ≤ ∑ k : Fin (Fintype.card α),
          choquetGap Z π k * c (choquetPrefixSet π (k.1 + 1)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (choquet_class_event_inter_add_compl hc hA _).2
            (gap_nonneg_of_antitone hZ0 hπ k)
    _ = choquetIntegral c Z := (choquetIntegral_eq_levelSum hc Z hπ).symm

/-- **Uncharged Class-Weight Bound (`TeX 1843–1844`):**
If `0 ≤ Z`, `0 ≤ w ≤ 1`, and every upper-level set `A_r = {a | r < w a}` is a class event
satisfying `c(A_r) + c(A_rᶜ) = c(univ)`, then `L(w · Z) ≤ L(Z)`. -/
theorem choquetIntegral_mul_class_weight_le {c : Finset α → ℝ} (hc : IsSubmodularCost c)
    {Z w : α → ℝ} (hZ0 : ∀ a, 0 ≤ Z a) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∀ a, w a ≤ 1)
    (hw_class : ∀ r : ℝ,
      let A := Finset.univ.filter fun a : α => r < w a
      c A + c Aᶜ = c Finset.univ) :
    choquetIntegral c (fun a => w a * Z a) ≤ choquetIntegral c Z := by
  obtain ⟨πw, hπw⟩ := exists_antitone_ordering w
  have hfun : (fun a => w a * Z a) =
      (fun a => ∑ k : Fin (Fintype.card α),
        choquetGap w πw k * (if a ∈ choquetPrefixSet πw (k.1 + 1) then Z a else 0)) := by
    funext a
    conv_lhs => rw [level_decomp_eq w πw a]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by
      by_cases hk : a ∈ choquetPrefixSet πw (k.1 + 1) <;> simp [hk]
  have hterm : ∀ k : Fin (Fintype.card α),
      choquetGap w πw k * choquetIntegral c (fun a => if a ∈ choquetPrefixSet πw (k.1 + 1) then Z a else 0) ≤
        choquetGap w πw k * choquetIntegral c Z := by
    intro k
    by_cases hgap0 : choquetGap w πw k = 0
    · simp [hgap0]
    · refine mul_le_mul_of_nonneg_left ?_ (gap_nonneg_of_antitone hw0 hπw k)
      by_cases h : k.1 + 1 < Fintype.card α
      · have hlt : w (πw ⟨k.1 + 1, h⟩) < w (πw k) := by
          have hle : w (πw ⟨k.1 + 1, h⟩) ≤ w (πw k) := hπw (Nat.le_succ k.1)
          have hne : w (πw k) - w (πw ⟨k.1 + 1, h⟩) ≠ 0 := by simpa [choquetGap, h] using hgap0
          exact lt_of_le_of_ne hle (fun heq => hne (by linarith))
        have hprefix : choquetPrefixSet πw (k.1 + 1) =
            Finset.univ.filter fun a : α => w (πw ⟨k.1 + 1, h⟩) < w a := by
          ext a
          simp only [choquetPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ha
            exact lt_of_lt_of_le hlt (by simpa using hπw (Nat.le_of_lt_succ ha))
          · intro ha
            by_contra hge
            have hle : (⟨k.1 + 1, h⟩ : Fin (Fintype.card α)) ≤ πw.symm a := Nat.le_of_not_lt hge
            have hwle : w a ≤ w (πw ⟨k.1 + 1, h⟩) := by simpa using hπw hle
            linarith
        rw [hprefix]
        exact choquetIntegral_mul_class_indicator_le hc hZ0 (hw_class (w (πw ⟨k.1 + 1, h⟩)))
      · have hk_top : k.1 + 1 = Fintype.card α := by omega
        have huniv : choquetPrefixSet πw (k.1 + 1) = Finset.univ := by
          ext a; simp [choquetPrefixSet, hk_top]
        simp [huniv]
  rw [hfun]
  calc
    choquetIntegral c (fun a => ∑ k : Fin (Fintype.card α),
        choquetGap w πw k * (if a ∈ choquetPrefixSet πw (k.1 + 1) then Z a else 0))
        ≤ ∑ k : Fin (Fintype.card α), choquetIntegral c (fun a =>
            choquetGap w πw k * (if a ∈ choquetPrefixSet πw (k.1 + 1) then Z a else 0)) :=
          choquetIntegral_finset_sum_le hc Finset.univ _
    _ = ∑ k : Fin (Fintype.card α),
          choquetGap w πw k * choquetIntegral c (fun a => if a ∈ choquetPrefixSet πw (k.1 + 1) then Z a else 0) := by
          refine Finset.sum_congr rfl fun k _ =>
            choquetIntegral_smul hc (gap_nonneg_of_antitone hw0 hπw k) _
    _ ≤ ∑ k : Fin (Fintype.card α), choquetGap w πw k * choquetIntegral c Z :=
          Finset.sum_le_sum fun k _ => hterm k
    _ = (∑ k : Fin (Fintype.card α), choquetGap w πw k) * choquetIntegral c Z :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * choquetIntegral c Z :=
          mul_le_mul_of_nonneg_right (sum_choquetGap_le zero_le_one hw1 πw)
            (choquetIntegral_nonneg hc hZ0)
    _ = choquetIntegral c Z := one_mul _

/-- **Uncharged Class-Weight Vertex Interpolation:**
When every upper-level set of every vertex weight `w v` (`0 ≤ w v ≤ 1`) is a class event
(`c(A) + c(Aᶜ) = c(univ)`), `L(∑_v w_v · Z_v) ≤ ∑_v L(Z_v)` without additional charge. -/
theorem choquetIntegral_class_convex_interp_le {ι : Type*} [Fintype ι] {c : Finset α → ℝ}
    (hc : IsSubmodularCost c) (w Z : ι → α → ℝ)
    (hZ0 : ∀ v a, 0 ≤ Z v a) (hw0 : ∀ v a, 0 ≤ w v a) (hw1 : ∀ v a, w v a ≤ 1)
    (hw_class : ∀ (v : ι) (r : ℝ),
      let A := Finset.univ.filter fun a : α => r < w v a
      c A + c Aᶜ = c Finset.univ) :
    choquetIntegral c (fun a => ∑ v : ι, w v a * Z v a) ≤ ∑ v : ι, choquetIntegral c (Z v) := by
  calc
    choquetIntegral c (fun a => ∑ v : ι, w v a * Z v a)
        ≤ ∑ v : ι, choquetIntegral c (fun a => w v a * Z v a) :=
          choquetIntegral_finset_sum_le hc Finset.univ _
    _ ≤ ∑ v : ι, choquetIntegral c (Z v) :=
          Finset.sum_le_sum fun v _ =>
            choquetIntegral_mul_class_weight_le hc (hZ0 v) (hw0 v) (hw1 v) (hw_class v)

end ChoquetBounds

/-! ### Part 2: Section 5.1 Lattice Submodular Cost (`Eq. (5.1)` `sc:cost`, `TeX 2974–2992`) -/

/-- **Bridge from Supermodular Nonpositive Degree to `Eq. (5.1)` (`TeX 2986–2991`):**
If `deg : L → ℝ` is nonpositive and supermodular (`deg(X ⊔ Y) + deg(X ⊓ Y) ≥ deg X + deg Y`),
then `f X := -deg X` is nonnegative and submodular (`Eq. (5.1)` / `sc:cost`). -/
theorem sec5_cost_neg_deg_of_supermodular {L : Type*} [Lattice L] (deg : L → ℝ)
    (hnonpos : ∀ X, deg X ≤ 0) (hsup : ∀ X Y, deg X + deg Y ≤ deg (X ⊔ Y) + deg (X ⊓ Y)) :
    (∀ X, 0 ≤ -deg X) ∧ (∀ X Y, (-deg (X ⊔ Y)) + (-deg (X ⊓ Y)) ≤ (-deg X) + (-deg Y)) :=
  ⟨fun X => by linarith [hnonpos X], fun X Y => by linarith [hsup X Y]⟩

/-- **Mask-Intersection Charging Bound (`TeX 2991–2992`):**
Under `Eq. (5.1)`, intersecting with a mask `M` satisfies `f(X ⊓ M) ≤ f(X) + f(M) - f(X ⊔ M)`
and `f(X ⊓ M) ≤ f(X) + f(M)`. -/
theorem sec5_cost_mask_inter_le {L : Type*} [Lattice L] (f : L → ℝ)
    (hf_nn : ∀ X, 0 ≤ f X) (hf_sub : ∀ X Y, f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y) (X M : L) :
    f (X ⊓ M) ≤ f X + f M - f (X ⊔ M) ∧ f (X ⊓ M) ≤ f X + f M :=
  ⟨by linarith [hf_sub X M], by linarith [hf_sub X M, hf_nn (X ⊔ M)]⟩

/-- **Finite-Join Subadditivity on a Bounded-Below Lattice (`Eq. (5.1)`):**
If `f ⊥ = 0`, `0 ≤ f`, and `f(X ⊔ Y) + f(X ⊓ Y) ≤ f(X) + f(Y)`, then
`f(⋁_{i ∈ S} X_i) ≤ ∑_{i ∈ S} f(X_i)` for every finite index set `S`. -/
theorem sec5_cost_finset_sup_le {L ι : Type*} [Lattice L] [OrderBot L] (f : L → ℝ)
    (hf_bot : f ⊥ = 0) (hf_nn : ∀ X, 0 ≤ f X)
    (hf_sub : ∀ X Y, f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y)
    (S : Finset ι) (X : ι → L) :
    f (S.sup X) ≤ ∑ i ∈ S, f (X i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [hf_bot]
  | insert i S hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have hsup : f (X i ⊔ S.sup X) ≤ f (X i) + f (S.sup X) := by
      linarith [hf_sub (X i) (S.sup X), hf_nn (X i ⊓ S.sup X)]
    linarith

/-- **Nonempty Finite-Join Subadditivity on an Arbitrary Lattice (`Eq. (5.1)`):**
Without requiring `⊥`, `f(S.sup' hS X) ≤ ∑_{i ∈ S} f(X_i)` for every nonempty `S`. -/
theorem sec5_cost_finset_sup'_le {L ι : Type*} [Lattice L] (f : L → ℝ)
    (hf_nn : ∀ X, 0 ≤ f X) (hf_sub : ∀ X Y, f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y)
    (S : Finset ι) (hS : S.Nonempty) (X : ι → L) :
    f (S.sup' hS X) ≤ ∑ i ∈ S, f (X i) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i S hi hSne ih =>
    rw [Finset.sup'_cons hSne, Finset.sum_cons]
    have hsup : f (X i ⊔ S.sup' hSne X) ≤ f (X i) + f (S.sup' hSne X) := by
      linarith [hf_sub (X i) (S.sup' hSne X), hf_nn (X i ⊓ S.sup' hSne X)]
    linarith

/-! ### Part 3: Section 5.2 Calibration Matrices, Rank-1 Form, & Ambient Ratio (`TeX 2995–3108`) -/

/-- **Lemma 5.2 Vertical Offset Matrix Determinant (`TeX 3063–3065`):**
For any `n, b : ℝ` and sign `s : ℝ` with `s ^ 2 = 1` (covering both `+1` and `-1`),
the matrix `n [(1, s)^t] + b [(1, 0)^t]` (where `[x] = x x^t`) has determinant `b * n`. -/
theorem lem_calibration_vertical_matrix_det (n b s : ℝ) (hs : s ^ 2 = 1) :
    Matrix.det (n • Matrix.vecMulVec ![1, s] ![1, s] + b • Matrix.vecMulVec ![1, 0] ![1, 0]) =
      b * n := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (b * n) * hs

/-- **Lemma 5.2 Rank-1 Density Matrix (`TeX 3080–3089`):**
The `2 × 2` matrix `Q_ϱ = !![ϱ², ϱ; ϱ, 1]` equals the outer product `![ϱ, 1] ⊗ ![ϱ, 1]`, has
exact null direction `![1, -ϱ]`, and evaluates on `![a, c]` to `(ϱ * a + c) ^ 2 ≥ 0`. -/
theorem lem_calibration_rank1_form (ϱ : ℝ) :
    calibrationRank1Matrix ϱ = Matrix.vecMulVec ![ϱ, 1] ![ϱ, 1] ∧
    (calibrationRank1Matrix ϱ).mulVec ![1, -ϱ] = 0 ∧
    (∀ a c : ℝ, dotProduct ![a, c] ((calibrationRank1Matrix ϱ).mulVec ![a, c]) = (ϱ * a + c) ^ 2) ∧
    (∀ v : Fin 2 → ℝ, 0 ≤ dotProduct v ((calibrationRank1Matrix ϱ).mulVec v)) := by
  have houter : calibrationRank1Matrix ϱ = Matrix.vecMulVec ![ϱ, 1] ![ϱ, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [calibrationRank1Matrix, Matrix.vecMulVec_apply, sq]
  have hnull : (calibrationRank1Matrix ϱ).mulVec ![1, -ϱ] = 0 := by
    ext i
    fin_cases i
    · simp [calibrationRank1Matrix, Matrix.mulVec, dotProduct]; ring
    · simp [calibrationRank1Matrix, Matrix.mulVec, dotProduct]
  have hquad : ∀ a c : ℝ,
      dotProduct ![a, c] ((calibrationRank1Matrix ϱ).mulVec ![a, c]) = (ϱ * a + c) ^ 2 := by
    intro a c
    simp [calibrationRank1Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hpsd : ∀ v : Fin 2 → ℝ, 0 ≤ dotProduct v ((calibrationRank1Matrix ϱ).mulVec v) := by
    intro v
    have hv : v = ![v 0, v 1] := by
      ext i; fin_cases i <;> rfl
    rw [hv, hquad]
    exact sq_nonneg _
  exact ⟨houter, hnull, hquad, hpsd⟩

/-- **Lemma 5.2 Domination Rigidity (`TeX 3080–3089`):**
If a symmetric PSD `2 × 2` matrix `P` is dominated by `Q_ϱ = !![ϱ², ϱ; ϱ, 1]`
(`0 ≤ vᵀ P v ≤ vᵀ Q_ϱ v` for all `v`), then `P` shares the null direction `![1, -ϱ]` and equals
`P 1 1 • Q_ϱ`; in particular, `P 1 1 = 1` forces `P = Q_ϱ` and `![a, c]ᵀ P ![a, c] = (ϱ a + c)²`. -/
theorem lem_calibration_rank1_domination (ϱ : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hPsymm : P 0 1 = P 1 0)
    (hPpsd : ∀ v : Fin 2 → ℝ, 0 ≤ dotProduct v (P.mulVec v))
    (hPdom : ∀ v : Fin 2 → ℝ,
      dotProduct v (P.mulVec v) ≤ dotProduct v ((calibrationRank1Matrix ϱ).mulVec v)) :
    P.mulVec ![1, -ϱ] = 0 ∧
    P = P 1 1 • calibrationRank1Matrix ϱ ∧
    (P 1 1 = 1 → ∀ a c : ℝ, dotProduct ![a, c] (P.mulVec ![a, c]) = (ϱ * a + c) ^ 2) := by
  have h01 : dotProduct ![1, -ϱ] (P.mulVec ![1, -ϱ]) = 0 := by
    have hnn := hPpsd ![1, -ϱ]
    have hle := hPdom ![1, -ϱ]
    rw [(lem_calibration_rank1_form ϱ).2.1, dotProduct_zero] at hle
    exact le_antisymm hle hnn
  have hquadP : ∀ x y : ℝ,
      dotProduct ![x, y] (P.mulVec ![x, y]) =
        P 0 0 * x ^ 2 + 2 * P 1 0 * x * y + P 1 1 * y ^ 2 := by
    intro x y
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hPsymm]
    ring
  have h01_eq : P 0 0 - 2 * P 1 0 * ϱ + P 1 1 * ϱ ^ 2 = 0 := by
    have h := hquadP 1 (-ϱ)
    rw [h01] at h
    linarith
  have hcross : P 1 0 = ϱ * P 1 1 := by
    have hlin : ∀ t : ℝ, 0 ≤ 2 * (P 1 0 - ϱ * P 1 1) * t + P 1 1 * t ^ 2 := by
      intro t
      have hnn := hPpsd ![1, -ϱ + t]
      rw [hquadP] at hnn
      linarith [h01_eq]
    by_contra hne
    set b := P 1 0 - ϱ * P 1 1
    have hb : b ≠ 0 := sub_ne_zero.mpr hne
    have hP11 : 0 ≤ P 1 1 := by
      have hnn := hPpsd ![0, 1]
      rw [hquadP] at hnn
      linarith
    rcases eq_or_lt_of_le hP11 with h11 | h11_pos
    · have hval := hlin (-(1 : ℝ) / (2 * b))
      rw [← h11] at hval
      have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
      have hcalc : 2 * b * (-(1 : ℝ) / (2 * b)) + 0 * (-(1 : ℝ) / (2 * b)) ^ 2 = -1 := by
        field_simp [h2b]
        ring
      linarith
    · have hval := hlin (-b / P 1 1)
      have hmul : 0 ≤ P 1 1 * (2 * b * (-b / P 1 1) + P 1 1 * (-b / P 1 1) ^ 2) :=
        mul_nonneg (le_of_lt h11_pos) hval
      have hcalc : P 1 1 * (2 * b * (-b / P 1 1) + P 1 1 * (-b / P 1 1) ^ 2) = -(b ^ 2) := by
        field_simp [h11_pos.ne']
        ring
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      linarith
  have hP00 : P 0 0 = ϱ ^ 2 * P 1 1 := by
    rw [hcross] at h01_eq
    linarith
  have hPeq : P = P 1 1 • calibrationRank1Matrix ϱ := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [calibrationRank1Matrix, hP00]; ring
    · simp [calibrationRank1Matrix, hPsymm, hcross]; ring
    · simp [calibrationRank1Matrix, hcross]; ring
    · simp [calibrationRank1Matrix]
  refine ⟨?_, hPeq, ?_⟩
  · rw [hPeq, Matrix.smul_mulVec, (lem_calibration_rank1_form ϱ).2.1, smul_zero]
  · intro h1 a c
    rw [hPeq, h1, one_smul]
    exact (lem_calibration_rank1_form ϱ).2.2.1 a c

/-- **Lemma 5.2 Active-Unit Ambient Rank Ratio (`TeX 2995–3005`, `3104–3108`):**
Given the unnormalized cost bound `f_new ≤ n * f_old` and active ambient ranks
`A_new = K_passive * (a * c)` and `A_old = K_passive * ((b + β) * (c + δ))` (all positive), the
normalized costs `C_new = f_new / A_new` and `C_old = f_old / A_old` satisfy
`C_new ≤ (n * (b + β) * (c + δ) / (a * c)) * C_old`. -/
theorem lem_calibration_ambient_ratio
    {f_new f_old n K_passive a c b β δ : ℝ}
    (hf : f_new ≤ n * f_old)
    (hK : 0 < K_passive) (ha : 0 < a) (hc : 0 < c) (hbβ : 0 < b + β) (hcδ : 0 < c + δ) :
    f_new / (K_passive * (a * c)) ≤
      (n * (b + β) * (c + δ) / (a * c)) * (f_old / (K_passive * ((b + β) * (c + δ)))) := by
  have hden_pos : 0 < K_passive * (a * c) := mul_pos hK (mul_pos ha hc)
  have h1 : f_new / (K_passive * (a * c)) ≤ (n * f_old) / (K_passive * (a * c)) :=
    div_le_div_of_nonneg_right hf (le_of_lt hden_pos)
  have h2 : (n * f_old) / (K_passive * (a * c)) =
      (n * (b + β) * (c + δ) / (a * c)) * (f_old / (K_passive * ((b + β) * (c + δ)))) := by
    field_simp [hK.ne', ha.ne', hc.ne', hbβ.ne', hcδ.ne']
  linarith

/-! ### Part 4: Section 5.3 Saturated-Quotient Degree Subtraction & Cost Retention (`TeX 3135–3157`) -/

/-- **Lemma 5.3 Saturated-Quotient Degree Subtraction Monotonicity (`TeX 3135–3157`):**
For primal saturated quotients `Q = S / L` and `Q' = S' / L'` (`deg Q = deg S - deg L`,
`deg Q' = deg S' - deg L'`), `deg S' = deg S` and `deg L' ≥ deg L` imply `deg Q' ≤ deg Q`. -/
theorem lem_retain_saturated_quotient_deg
    {degS degS' degL degL' degQ degQ' : ℝ}
    (hQ : degQ = degS - degL) (hQ' : degQ' = degS' - degL')
    (hS : degS' = degS) (hL : degL ≤ degL') :
    degQ' ≤ degQ := by
  linarith

/-- **Lemma 5.3 Preservation of Finite Upper Bounds on Zero-Centred `C_D` (`TeX 2974–2976`, `3104–3108`, `3135–3157`):**
Under primal-to-dual annihilator duality (`-deg(dual join) = deg Q`, `-deg(dual join') = deg Q'`)
with common positive ambient rank `A > 0` (`C_D = (-degDual) / A`, `C'_D = (-degDual') / A`),
`deg S' = deg S` and `deg L' ≥ deg L` on the primal annihilator quotient ensure that every finite
upper bound `C_D ≤ B` passes to `C'_D ≤ B`. -/
theorem lem_retain_cost_upper_bound
    {degS degS' degL degL' degQ degQ' degDual degDual' A B : ℝ}
    (hQ : degQ = degS - degL) (hQ' : degQ' = degS' - degL')
    (hS : degS' = degS) (hL : degL ≤ degL')
    (hduality : -degDual = degQ) (hduality' : -degDual' = degQ')
    (hA : 0 < A) (hbound : (-degDual) / A ≤ B) :
    (-degDual') / A ≤ B := by
  have hdeg : degQ' ≤ degQ := lem_retain_saturated_quotient_deg hQ hQ' hS hL
  rw [hduality']
  rw [hduality] at hbound
  exact (div_le_div_of_nonneg_right hdeg (le_of_lt hA)).trans hbound

end BSDArtinCMRM.Proofs
