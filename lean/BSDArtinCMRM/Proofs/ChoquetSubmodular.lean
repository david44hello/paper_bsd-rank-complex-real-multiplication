-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CalibrationDefs

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Matrix

/-! ### Sections 4.1 and 5.1–5.3: Choquet Subadditivity, Lattice Cost, Calibration, and Retention

Pure-Mathlib formalization of the finite/algebraic core of:
1. **Section 4.1 (Lemma 4.1 `sc:action`, `TeX 1835–1860`):** finite-step Choquet / Lovász level-set
   cost functional `L(Z)` attached to a nonnegative submodular set function `c : Finset α → ℝ`
   (without assuming monotonicity of `c`):
   - Exact equality with every decreasing ordering `π` and level-set step sum
     `∑ k, choquetGap Z π k * c (choquetPrefixSet π (k + 1))` (`choquetIntegral_eq_of_antitone`,
     `choquetIntegral_eq_levelSum`, `choquetIntegral_indicator`);
   - Subadditivity `L(Z₁ + Z₂) ≤ L(Z₁) + L(Z₂)` (`choquetIntegral_add_le`), positive homogeneity
     (`choquetIntegral_smul`), and monotonicity under an explicit monotone-`c` premise
     (`choquetIntegral_mono`);
   - **Charged general bounds** (no monotonicity of `c`): indicator-restriction
     `L(Z · 1_A) ≤ L(Z) + M · c(A)` (`TeX 1839`, `choquetIntegral_mul_indicator_le`), pointwise
     weight `L(w · Z) ≤ L(Z) + M · L(w)` and uniform-class-bound `L(w · Z) ≤ L(Z) + M · C₀`
     (`TeX 1841–1844`, `choquetIntegral_mul_weight_le`, `choquetIntegral_mul_weight_le_of_bound`),
     and vertex-interpolation `L(∑_v w_v · Z_v) ≤ ∑_v L(Z_v) + |ι| · M · C₀` (`TeX 1845–1860`,
     `choquetIntegral_convex_interp_le`, `choquetIntegral_const_convex_le`);
   - **Uncharged class-event bounds** (`TeX 1836–1838`, `1843–1844`): when `c(A) + c(Aᶜ) = c(univ)`
     for class events `A`, proves exact additivity `c(B ∩ A) + c(B ∩ Aᶜ) = c(B)` and uncharged
     restriction `c(B ∩ A) ≤ c(B)` (`choquet_class_event_inter_add_compl`), yielding uncharged
     `L(Z · 1_A) ≤ L(Z)`, `L(w · Z) ≤ L(Z)`, and `L(∑_v w_v · Z_v) ≤ ∑_v L(Z_v)` whenever every
     upper-level set of each weight is a class event (`choquetIntegral_mul_class_indicator_le`,
     `choquetIntegral_mul_class_weight_le`, `choquetIntegral_class_convex_interp_le`).
   *(Scope note: passage from finite step functions to bounded Borel functions by rank lower
   semicontinuity / Fatou remains outside this finite-step model.)*
2. **Section 5.1 (`Eq. (5.1)` `sc:cost`, `TeX 2974–2992`):** lattice submodular cost bounds
   (`sec5_cost_neg_deg_of_supermodular`, `sec5_cost_mask_inter_le`, `sec5_cost_finset_sup_le`,
   `sec5_cost_finset_sup'_le`).
3. **Section 5.2 (Lemma 5.2 `sc:calibration`, `TeX 2995–3108`):**
   - Vertical offset matrix determinant `det(n [(1, ±1)^t] + b [(1, 0)^t]) = b n`
     (`lem_calibration_vertical_matrix_det`, `TeX 3063–3065`);
   - Positive-semidefinite rank-1 matrix `!![ϱ², ϱ; ϱ, 1]` null direction `(1, -ϱ)`, quadratic
     form `(ϱ a + c)²`, and domination rigidity `0 ≤ P ≤ Q_ϱ ∧ P 1 1 = 1 → P = Q_ϱ`
     (`lem_calibration_rank1_form`, `lem_calibration_rank1_domination`, `TeX 3080–3089`);
   - Active-unit ambient rank ratio inequality
     `C_new ≤ (n (b + β)(c + δ) / (a c)) C_old` (`lem_calibration_ambient_ratio`,
     `TeX 2995–3005`, `3104–3108`).
4. **Section 5.3 (Lemma 5.3 `sc:retain`, `TeX 3135–3157`):**
   - Saturated-quotient degree subtraction monotonicity on the primal annihilator quotient
     (`deg S' = deg S ∧ deg L' ≥ deg L ⇒ deg Q' ≤ deg Q`), linked to the dual join cost
     `C_D = -deg(dual join) / A = deg Q / A` (`TeX 2974–2976`, `3104–3108`, `3135–3157`),
     preserving every finite upper bound on zero-centred `C_D`
     (`lem_retain_saturated_quotient_deg`, `lem_retain_cost_upper_bound`).
-/

/-! ### Part 1: Section 4.1 Submodular Choquet Level-Set Functional (`TeX 1835–1860`) -/

section Choquet

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private lemma choquetPrefixSet_zero {n : ℕ} (π : Fin n ≃ α) :
    choquetPrefixSet π 0 = ∅ := by
  ext a
  simp [choquetPrefixSet]

private lemma choquetPrefixSet_succ {n : ℕ} (π : Fin n ≃ α) (k : Fin n) :
    choquetPrefixSet π (k.1 + 1) = insert (π k) (choquetPrefixSet π k.1) := by
  ext a
  simp only [choquetPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact Or.inr h
    · left
      have hfin : π.symm a = k := Fin.ext h
      simpa using congrArg π hfin
  · rintro (rfl | h)
    · simp
    · exact Nat.lt_succ_of_lt h

omit [DecidableEq α] in
private lemma choquetSum_abel {n : ℕ} (c : Finset α → ℝ) (hc0 : c ∅ = 0)
    (Z : α → ℝ) (π : Fin n ≃ α) :
    choquetSum c Z π = ∑ k : Fin n, choquetGap Z π k * c (choquetPrefixSet π (k.1 + 1)) := by
  unfold choquetSum choquetGap
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  have h0 : ∀ k : Fin n, k.1 = 0 → Z (π k) * c (choquetPrefixSet π k.1) = 0 := by
    intro k hk
    rw [hk, choquetPrefixSet_zero, hc0, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun k : Fin n => 0 < k.1) (fun k _ hk => by
    by_contra hnot
    exact hk (h0 k (Nat.eq_zero_of_not_pos hnot)))]
  symm
  rw [← Finset.sum_filter_of_ne (p := fun k : Fin n => k.1 + 1 < n) (fun k _ hk => by
    by_contra hnot
    exact hk (by simp [hnot]))]
  refine Finset.sum_bij
    (fun k hk => ⟨k.1 + 1, (Finset.mem_filter.mp hk).2⟩)
    (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩)
    (fun _ _ _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    (fun k hk => by
      have hkpos : 0 < k.1 := (Finset.mem_filter.mp hk).2
      refine ⟨⟨k.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega)
    (fun k hk => by
      have hlt : k.1 + 1 < n := (Finset.mem_filter.mp hk).2
      simp [hlt])

omit [DecidableEq α] in
private lemma choquetPrefixSet_swap_ne {n : ℕ} (π : Fin n ≃ α)
    {k₁ k₂ : Fin n} (hadj : k₂.1 = k₁.1 + 1) {m : ℕ} (hm : m ≠ k₁.1 + 1) :
    choquetPrefixSet ((Equiv.swap k₁ k₂).trans π) m = choquetPrefixSet π m := by
  ext a
  simp only [choquetPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Equiv.symm_trans_apply, Equiv.symm_swap]
  set i := π.symm a
  by_cases hi1 : i = k₁
  · rw [hi1, Equiv.swap_apply_left]
    omega
  · by_cases hi2 : i = k₂
    · rw [hi2, Equiv.swap_apply_right]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]

private lemma choquetSum_le_of_adj_swap {n : ℕ} {c : Finset α → ℝ} (hc : IsSubmodularCost c)
    (Z : α → ℝ) (π : Fin n ≃ α) {k₁ k₂ : Fin n} (hadj : k₂.1 = k₁.1 + 1)
    (hle : Z (π k₁) ≤ Z (π k₂)) :
    choquetSum c Z π ≤ choquetSum c Z ((Equiv.swap k₁ k₂).trans π) := by
  set π' : Fin n ≃ α := (Equiv.swap k₁ k₂).trans π
  have hne : k₁ ≠ k₂ := fun h => by have := congrArg Fin.val h; omega
  have hdiff : choquetSum c Z π' - choquetSum c Z π =
      (Z (π k₂) - Z (π k₁)) *
        (c (choquetPrefixSet π (k₁.1 + 1)) + c (choquetPrefixSet π' (k₁.1 + 1)) -
         c (choquetPrefixSet π (k₁.1 + 2)) - c (choquetPrefixSet π k₁.1)) := by
    unfold choquetSum
    rw [← Finset.sum_sub_distrib]
    have hother : ∀ j : Fin n, j ∉ ({k₁, k₂} : Finset (Fin n)) →
        Z (π' j) * (c (choquetPrefixSet π' (j.1 + 1)) - c (choquetPrefixSet π' j.1)) -
        Z (π j) * (c (choquetPrefixSet π (j.1 + 1)) - c (choquetPrefixSet π j.1)) = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj1 : j.1 + 1 ≠ k₁.1 + 1 := fun h => hj.1 (Fin.ext (Nat.succ.inj h))
      have hj2 : j.1 ≠ k₁.1 + 1 := fun h => hj.2 (Fin.ext (h.trans hadj.symm))
      have hπj : π' j = π j := by
        simp [π', Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]
      rw [hπj, choquetPrefixSet_swap_ne π hadj hj1, choquetPrefixSet_swap_ne π hadj hj2, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₂} : Finset (Fin n))) (fun j _ hj => hother j hj)]
    rw [Finset.sum_pair hne]
    have hπ1 : π' k₁ = π k₂ := by simp [π']
    have hπ2 : π' k₂ = π k₁ := by simp [π']
    have hP0 : choquetPrefixSet π' k₁.1 = choquetPrefixSet π k₁.1 :=
      choquetPrefixSet_swap_ne π hadj (by omega)
    have hP2 : choquetPrefixSet π' (k₂.1 + 1) = choquetPrefixSet π (k₂.1 + 1) :=
      choquetPrefixSet_swap_ne π hadj (by omega)
    rw [hπ1, hπ2, hP0, hP2, hadj]
    ring
  have hsubmod : 0 ≤ c (choquetPrefixSet π (k₁.1 + 1)) + c (choquetPrefixSet π' (k₁.1 + 1)) -
      c (choquetPrefixSet π (k₁.1 + 2)) - c (choquetPrefixSet π k₁.1) := by
    set S := choquetPrefixSet π k₁.1
    have hA : choquetPrefixSet π (k₁.1 + 1) = insert (π k₁) S := choquetPrefixSet_succ π k₁
    have hB : choquetPrefixSet π' (k₁.1 + 1) = insert (π k₂) S := by
      have hP0 : choquetPrefixSet π' k₁.1 = S := choquetPrefixSet_swap_ne π hadj (by omega)
      have hπ1 : π' k₁ = π k₂ := by simp [π']
      rw [choquetPrefixSet_succ π' k₁, hπ1, hP0]
    have hU : choquetPrefixSet π (k₁.1 + 2) =
        choquetPrefixSet π (k₁.1 + 1) ∪ choquetPrefixSet π' (k₁.1 + 1) := by
      have h2 : choquetPrefixSet π (k₁.1 + 2) = insert (π k₂) (choquetPrefixSet π (k₁.1 + 1)) := by
        rw [show k₁.1 + 2 = k₂.1 + 1 by omega, choquetPrefixSet_succ π k₂, hadj]
      rw [h2, hA, hB]
      ext a
      simp [or_comm]
    have hI : S = choquetPrefixSet π (k₁.1 + 1) ∩ choquetPrefixSet π' (k₁.1 + 1) := by
      rw [hA, hB]
      ext a
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · intro ha; exact ⟨Or.inr ha, Or.inr ha⟩
      · rintro ⟨rfl | ha, h2 | ha'⟩
        · exact (hne (π.injective h2)).elim
        · exact ha'
        · exact ha
        · exact ha
    have hsm := hc.submod (choquetPrefixSet π (k₁.1 + 1)) (choquetPrefixSet π' (k₁.1 + 1))
    rw [← hU, ← hI] at hsm
    linarith
  have hnonneg : 0 ≤ choquetSum c Z π' - choquetSum c Z π := by
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr hle) hsubmod
  linarith

private noncomputable def invCount {n : ℕ} (Z : α → ℝ) (π : Fin n ≃ α) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ Z (π p.1) < Z (π p.2)).card

omit [Fintype α] [DecidableEq α] in
private lemma antitone_of_invCount_zero {n : ℕ} (Z : α → ℝ) (π : Fin n ≃ α)
    (h0 : invCount Z π = 0) : Antitone (Z ∘ π) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    push Not at hgt
    have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 < p.2 ∧ Z (π p.1) < Z (π p.2)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hgt⟩
    have hpos : 0 < invCount Z π := Finset.card_pos.mpr ⟨(i, j), hmem⟩
    omega

omit [Fintype α] [DecidableEq α] in
private lemma exists_adj_inv_of_invCount_pos {n : ℕ} (Z : α → ℝ) (π : Fin n ≃ α)
    (hpos : 0 < invCount Z π) :
    ∃ (k₁ k₂ : Fin n), k₂.1 = k₁.1 + 1 ∧ Z (π k₁) < Z (π k₂) := by
  by_contra hno
  push Not at hno
  have hanti : Antitone (Z ∘ π) := by
    intro i j hij
    have hstep : ∀ d : ℕ, ∀ h : i.1 + d < n, Z (π ⟨i.1 + d, h⟩) ≤ Z (π i) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro h
        have hprev : i.1 + d < n := by omega
        exact (hno ⟨i.1 + d, hprev⟩ ⟨i.1 + d + 1, h⟩ rfl).trans (ih hprev)
    have hEq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin n) = j := by
      ext; dsimp; have : i.1 ≤ j.1 := hij; omega
    simpa [hEq] using hstep (j.1 - i.1) (by have : i.1 ≤ j.1 := hij; omega)
  obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp hpos
  have ⟨hlt, hZ⟩ := (Finset.mem_filter.mp hij).2
  exact not_le_of_gt hZ (hanti (le_of_lt hlt))

omit [Fintype α] [DecidableEq α] in
private lemma invCount_swap_lt {n : ℕ} (Z : α → ℝ) (π : Fin n ≃ α)
    {k₁ k₂ : Fin n} (hadj : k₂.1 = k₁.1 + 1) (hlt : Z (π k₁) < Z (π k₂)) :
    invCount Z ((Equiv.swap k₁ k₂).trans π) < invCount Z π := by
  set π' : Fin n ≃ α := (Equiv.swap k₁ k₂).trans π
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2 ∧ Z (π p.1) < Z (π p.2))
  let S' := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2 ∧ Z (π' p.1) < Z (π' p.2))
  let σ : Fin n × Fin n → Fin n × Fin n := fun p => (Equiv.swap k₁ k₂ p.1, Equiv.swap k₁ k₂ p.2)
  have hmap : ∀ p ∈ S', σ p ∈ S.erase (k₁, k₂) := by
    intro ⟨i, j⟩ hp
    have ⟨hij, hZ⟩ := (Finset.mem_filter.mp hp).2
    have hnot12 : ¬(i = k₁ ∧ j = k₂) := by
      rintro ⟨rfl, rfl⟩
      simp only [π', Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hZ
      linarith
    have hlt_img : Equiv.swap k₁ k₂ i < Equiv.swap k₁ k₂ j := by
      change (Equiv.swap k₁ k₂ i).1 < (Equiv.swap k₁ k₂ j).1
      have hij_val : i.1 < j.1 := hij
      by_cases hi1 : i = k₁
      · have hj2 : j ≠ k₂ := fun hj => hnot12 ⟨hi1, hj⟩
        have hj1 : j ≠ k₁ := by rw [← hi1]; exact ne_of_gt hij
        rw [hi1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
        have : j.1 ≠ k₂.1 := fun h => hj2 (Fin.ext h)
        have : k₁.1 < j.1 := by rw [← hi1]; exact hij_val
        omega
      · by_cases hi2 : i = k₂
        · have hj1 : j ≠ k₁ := fun h => by
            have h1 : j.1 = k₁.1 := congrArg Fin.val h
            have h2 : i.1 = k₂.1 := congrArg Fin.val hi2
            omega
          have hj2 : j ≠ k₂ := by rw [← hi2]; exact ne_of_gt hij
          rw [hi2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
          have : k₂.1 < j.1 := by rw [← hi2]; exact hij_val
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          by_cases hj1 : j = k₁
          · rw [hj1, Equiv.swap_apply_left]
            have : i.1 < k₁.1 := by rw [← hj1]; exact hij_val
            omega
          · by_cases hj2 : j = k₂
            · rw [hj2, Equiv.swap_apply_right]
              have : i.1 ≠ k₁.1 := fun h => hi1 (Fin.ext h)
              have : i.1 < k₂.1 := by rw [← hj2]; exact hij_val
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]; exact hij_val
    have hne_pair : σ (i, j) ≠ (k₁, k₂) := by
      intro hEq
      have h1 : Equiv.swap k₁ k₂ i = k₁ := congrArg Prod.fst hEq
      have h2 : Equiv.swap k₁ k₂ j = k₂ := congrArg Prod.snd hEq
      have hi : i = k₂ := by simpa using congrArg (Equiv.swap k₁ k₂) h1
      have hj : j = k₁ := by simpa using congrArg (Equiv.swap k₁ k₂) h2
      have : i.1 < j.1 := hij
      rw [hi, hj] at this
      omega
    exact Finset.mem_erase.mpr ⟨hne_pair, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_img, hZ⟩⟩
  have hinj : Set.InjOn σ (S' : Set (Fin n × Fin n)) := fun p₁ _ p₂ _ hEq => by
    have h1 : Equiv.swap k₁ k₂ p₁.1 = Equiv.swap k₁ k₂ p₂.1 := congrArg Prod.fst hEq
    have h2 : Equiv.swap k₁ k₂ p₁.2 = Equiv.swap k₁ k₂ p₂.2 := congrArg Prod.snd hEq
    exact Prod.ext ((Equiv.swap k₁ k₂).injective h1) ((Equiv.swap k₁ k₂).injective h2)
  have hle : S'.card ≤ (S.erase (k₁, k₂)).card := Finset.card_le_card_of_injOn σ hmap hinj
  have hmem : (k₁, k₂) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k₁.1 < k₂.1 by omega, hlt⟩
  have hlt_card : (S.erase (k₁, k₂)).card < S.card := Finset.card_erase_lt_of_mem hmem
  exact lt_of_le_of_lt hle hlt_card

private lemma exists_antitone_ge {n : ℕ} {c : Finset α → ℝ} (hc : IsSubmodularCost c)
    (Z : α → ℝ) (π : Fin n ≃ α) :
    ∃ π' : Fin n ≃ α, Antitone (Z ∘ π') ∧ choquetSum c Z π ≤ choquetSum c Z π' := by
  suffices h : ∀ m : ℕ, ∀ π : Fin n ≃ α, invCount Z π ≤ m →
      ∃ π' : Fin n ≃ α, Antitone (Z ∘ π') ∧ choquetSum c Z π ≤ choquetSum c Z π' from
    h (invCount Z π) π le_rfl
  intro m
  induction m with
  | zero =>
    intro π hle
    exact ⟨π, antitone_of_invCount_zero Z π (Nat.eq_zero_of_le_zero hle), le_rfl⟩
  | succ m ih =>
    intro π hle
    by_cases h0 : invCount Z π = 0
    · exact ⟨π, antitone_of_invCount_zero Z π h0, le_rfl⟩
    · obtain ⟨k₁, k₂, hadj, hlt⟩ := exists_adj_inv_of_invCount_pos Z π (Nat.pos_of_ne_zero h0)
      have hstep := choquetSum_le_of_adj_swap hc Z π hadj (le_of_lt hlt)
      have hdec := invCount_swap_lt Z π hadj hlt
      obtain ⟨π', hanti, hle'⟩ := ih ((Equiv.swap k₁ k₂).trans π) (by omega)
      exact ⟨π', hanti, hstep.trans hle'⟩

private lemma card_fin_filter_le {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun i : Fin n => i.1 ≤ k.1).card = k.1 + 1 := by
  trans (Finset.range (k.1 + 1)).card
  · refine Finset.card_bij (fun i _ => i.1)
      (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩,
        rfl⟩)
  · exact Finset.card_range (k.1 + 1)

private lemma card_fin_filter_lt {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun i : Fin n => i.1 < k.1).card = k.1 := by
  trans (Finset.range k.1).card
  · refine Finset.card_bij (fun i _ => i.1)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  · exact Finset.card_range k.1

omit [DecidableEq α] in
private lemma antitone_values_eq {n : ℕ} (Z : α → ℝ) {π₁ π₂ : Fin n ≃ α}
    (h₁ : Antitone (Z ∘ π₁)) (h₂ : Antitone (Z ∘ π₂)) (k : Fin n) :
    Z (π₁ k) = Z (π₂ k) := by
  have hcard_gt : ∀ r : ℝ,
      (Finset.univ.filter fun i : Fin n => r < Z (π₁ i)).card =
      (Finset.univ.filter fun i : Fin n => r < Z (π₂ i)).card := by
    intro r
    have heq1 : (Finset.univ.filter fun i : Fin n => r < Z (π₁ i)).card =
        (Finset.univ.filter fun a : α => r < Z a).card :=
      Finset.card_bij (fun i _ => π₁ i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => π₁.injective h)
        (fun a ha => ⟨π₁.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp ha).2⟩, by simp⟩)
    have heq2 : (Finset.univ.filter fun i : Fin n => r < Z (π₂ i)).card =
        (Finset.univ.filter fun a : α => r < Z a).card :=
      Finset.card_bij (fun i _ => π₂ i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => π₂.injective h)
        (fun a ha => ⟨π₂.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp ha).2⟩, by simp⟩)
    rw [heq1, heq2]
  have hlt_iff : ∀ (π : Fin n ≃ α), Antitone (Z ∘ π) → ∀ (r : ℝ),
      r < Z (π k) ↔ k.1 < (Finset.univ.filter fun i : Fin n => r < Z (π i)).card := by
    intro π hπ r
    set S := Finset.univ.filter fun i : Fin n => r < Z (π i)
    constructor
    · intro hr
      have hsub : (Finset.univ.filter fun i : Fin n => i.1 ≤ k.1) ⊆ S := by
        intro i hi
        have hik : i ≤ k := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hr (hπ hik)⟩
      have hcard_le : (Finset.univ.filter fun i : Fin n => i.1 ≤ k.1).card ≤ S.card :=
        Finset.card_le_card hsub
      rw [card_fin_filter_le k] at hcard_le
      omega
    · intro hklt
      by_contra hle
      push Not at hle
      have hsub : S ⊆ Finset.univ.filter fun i : Fin n => i.1 < k.1 := by
        intro i hi
        have hr : r < Z (π i) := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hki : k ≤ i := Nat.le_of_not_lt hge
        exact not_lt_of_ge (le_trans (hπ hki) hle) hr
      have hcard_le : S.card ≤ (Finset.univ.filter fun i : Fin n => i.1 < k.1).card :=
        Finset.card_le_card hsub
      rw [card_fin_filter_lt k] at hcard_le
      omega
  have hiff : ∀ r : ℝ, r < Z (π₁ k) ↔ r < Z (π₂ k) := fun r => by
    rw [hlt_iff π₁ h₁ r, hcard_gt r, ← hlt_iff π₂ h₂ r]
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    exact lt_irrefl _ ((hiff (Z (π₂ k))).mp hgt)
  · by_contra hgt
    push Not at hgt
    exact lt_irrefl _ ((hiff (Z (π₁ k))).mpr hgt)

omit [DecidableEq α] in
private lemma choquetSum_eq_of_antitone {n : ℕ} {c : Finset α → ℝ} (hc0 : c ∅ = 0)
    (Z : α → ℝ) {π₁ π₂ : Fin n ≃ α} (h₁ : Antitone (Z ∘ π₁)) (h₂ : Antitone (Z ∘ π₂)) :
    choquetSum c Z π₁ = choquetSum c Z π₂ := by
  rw [choquetSum_abel c hc0 Z π₁, choquetSum_abel c hc0 Z π₂]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hgap : choquetGap Z π₁ k = choquetGap Z π₂ k := by
    unfold choquetGap
    rw [antitone_values_eq Z h₁ h₂ k]
    by_cases h : k.1 + 1 < n
    · simp only [h, ↓reduceDIte, antitone_values_eq Z h₁ h₂ ⟨k.1 + 1, h⟩]
    · simp [h]
  rw [hgap]
  by_cases hgap0 : choquetGap Z π₂ k = 0
  · simp [hgap0]
  · congr 2
    by_cases h : k.1 + 1 < n
    · have hlt : Z (π₂ ⟨k.1 + 1, h⟩) < Z (π₂ k) := by
        have hle : Z (π₂ ⟨k.1 + 1, h⟩) ≤ Z (π₂ k) := h₂ (Nat.le_succ k.1)
        have hne : Z (π₂ k) - Z (π₂ ⟨k.1 + 1, h⟩) ≠ 0 := by
          simpa [choquetGap, h] using hgap0
        exact lt_of_le_of_ne hle (fun heq => hne (by linarith))
      have hset : ∀ (π : Fin n ≃ α), Antitone (Z ∘ π) →
          choquetPrefixSet π (k.1 + 1) =
            Finset.univ.filter (fun a : α => Z (π₂ ⟨k.1 + 1, h⟩) < Z a) := by
        intro π hπ
        have hval1 : Z (π k) = Z (π₂ k) := antitone_values_eq Z hπ h₂ k
        have hval2 : Z (π ⟨k.1 + 1, h⟩) = Z (π₂ ⟨k.1 + 1, h⟩) :=
          antitone_values_eq Z hπ h₂ ⟨k.1 + 1, h⟩
        ext a
        simp only [choquetPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ha
          have hle : π.symm a ≤ k := Nat.le_of_lt_succ ha
          have := hπ hle
          simpa [hval1] using lt_of_lt_of_le hlt (by simpa [hval1] using this)
        · intro ha
          by_contra hge
          have hle : (⟨k.1 + 1, h⟩ : Fin n) ≤ π.symm a := Nat.le_of_not_lt hge
          have hZ : Z a ≤ Z (π₂ ⟨k.1 + 1, h⟩) := by
            simpa [hval2] using hπ hle
          linarith
      rw [hset π₁ h₁, hset π₂ h₂]
    · have hk_top : k.1 + 1 = n := by omega
      ext a
      simp only [choquetPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and, hk_top]
      exact ⟨fun _ => (π₂.symm a).2, fun _ => (π₁.symm a).2⟩

/-- **Exact Evaluation on Every Decreasing Ordering:**
For any submodular cost `c` and ANY decreasing ordering `π : Fin |α| ≃ α` of `Z`, the Choquet
integral `choquetIntegral c Z` equals `choquetSum c Z π`. -/
theorem choquetIntegral_eq_of_antitone {c : Finset α → ℝ} (hc : IsSubmodularCost c)
    (Z : α → ℝ) {π : Fin (Fintype.card α) ≃ α} (hπ : Antitone (Z ∘ π)) :
    choquetIntegral c Z = choquetSum c Z π := by
  classical
  unfold choquetIntegral
  dsimp only
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun σ _ => ?_
    obtain ⟨σ', hσ', hle⟩ := exists_antitone_ge hc Z σ
    rwa [choquetSum_eq_of_antitone hc.empty_eq Z hσ' hπ] at hle
  · exact Finset.le_sup' (fun σ : Fin (Fintype.card α) ≃ α => choquetSum c Z σ) (Finset.mem_univ π)

/-- **Level-Set Step-Sum Identity (`TeX 1838`):**
On any decreasing ordering `π` of `Z`,
`choquetIntegral c Z = ∑ k, choquetGap Z π k * c (choquetPrefixSet π (k + 1))`. -/
theorem choquetIntegral_eq_levelSum {c : Finset α → ℝ} (hc : IsSubmodularCost c)
    (Z : α → ℝ) {π : Fin (Fintype.card α) ≃ α} (hπ : Antitone (Z ∘ π)) :
    choquetIntegral c Z =
      ∑ k : Fin (Fintype.card α), choquetGap Z π k * c (choquetPrefixSet π (k.1 + 1)) := by
  rw [choquetIntegral_eq_of_antitone hc Z hπ, choquetSum_abel c hc.empty_eq Z π]

/-- Existence of a decreasing ordering `π : Fin |α| ≃ α` for any real function `Z : α → ℝ`. -/
lemma exists_antitone_ordering (Z : α → ℝ) :
    ∃ π : Fin (Fintype.card α) ≃ α, Antitone (Z ∘ π) := by
  obtain ⟨e⟩ := Fintype.truncEquivFin α
  have hc0 : IsSubmodularCost (fun _ : Finset α => (0 : ℝ)) :=
    ⟨rfl, fun _ => le_rfl, fun _ _ => by norm_num⟩
  obtain ⟨π', hanti, _⟩ := exists_antitone_ge hc0 Z e.symm
  exact ⟨π', hanti⟩

/-- **Exact Indicator Value:** `L(1_A) = c(A)` for every submodular cost `c` and subset `A`. -/
theorem choquetIntegral_indicator {c : Finset α → ℝ} (hc : IsSubmodularCost c) (A : Finset α) :
    choquetIntegral c (fun a => if a ∈ A then (1 : ℝ) else 0) = c A := by
  let Z : α → ℝ := fun a => if a ∈ A then (1 : ℝ) else 0
  obtain ⟨π, hπ⟩ := exists_antitone_ordering Z
  rw [choquetIntegral_eq_of_antitone hc Z hπ]
  unfold choquetSum
  have hmem_iff : ∀ k : Fin (Fintype.card α), π k ∈ A ↔ k.1 < A.card := by
    intro k
    have hcard_eq : (Finset.univ.filter fun i : Fin (Fintype.card α) => π i ∈ A).card = A.card :=
      Finset.card_bij (fun i _ => π i)
        (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => π.injective h)
        (fun a ha => ⟨π.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩, by simp⟩)
    rw [← hcard_eq]
    set S := Finset.univ.filter fun i : Fin (Fintype.card α) => π i ∈ A
    constructor
    · intro hk
      have hsub : (Finset.univ.filter fun i : Fin (Fintype.card α) => i.1 ≤ k.1) ⊆ S := by
        intro i hi
        have hik : i ≤ k := (Finset.mem_filter.mp hi).2
        have h1 : (1 : ℝ) ≤ Z (π i) := by simpa [Z, hk] using hπ hik
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        simp only [Z, hnot, ↓reduceIte] at h1
        linarith
      have hle := Finset.card_le_card hsub
      rw [card_fin_filter_le k] at hle
      omega
    · intro hklt
      by_contra hnot
      have hsub : S ⊆ Finset.univ.filter fun i : Fin (Fintype.card α) => i.1 < k.1 := by
        intro i hi
        have hiA : π i ∈ A := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hki : k ≤ i := Nat.le_of_not_lt hge
        have hle := hπ hki
        simp only [Function.comp_apply, Z, hiA, hnot, ↓reduceIte] at hle
        linarith
      have hle := Finset.card_le_card hsub
      rw [card_fin_filter_lt k] at hle
      omega
  have hprefix_A : choquetPrefixSet π A.card = A := by
    ext a
    simp only [choquetPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using (hmem_iff (π.symm a)).symm
  have hsum_eq : (∑ k : Fin (Fintype.card α),
      Z (π k) * (c (choquetPrefixSet π (k.1 + 1)) - c (choquetPrefixSet π k.1))) =
      ∑ m ∈ Finset.range A.card, (c (choquetPrefixSet π (m + 1)) - c (choquetPrefixSet π m)) := by
    rw [← Finset.sum_filter_of_ne (p := fun k : Fin (Fintype.card α) => k.1 < A.card)
      (fun k _ hk => by
        by_contra hnot
        have hnotA : π k ∉ A := mt (hmem_iff k).mp hnot
        exact hk (by simp [Z, hnotA]))]
    refine Finset.sum_bij (fun k _ => k.1)
      (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => by
        have hmA : m < A.card := Finset.mem_range.mp hm
        have hAle : A.card ≤ Fintype.card α := Finset.card_le_univ A
        exact ⟨⟨m, lt_of_lt_of_le hmA hAle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmA⟩, rfl⟩)
      (fun k hk => by
        have hkA : π k ∈ A := (hmem_iff k).mpr (Finset.mem_filter.mp hk).2
        simp [Z, hkA])
  rw [hsum_eq, Finset.sum_range_sub (fun m => c (choquetPrefixSet π m)),
    hprefix_A, choquetPrefixSet_zero, hc.empty_eq, sub_zero]

/-- **Section 4.1 Subadditivity (`TeX 1840–1842`):**
`choquetIntegral c (Z₁ + Z₂) ≤ choquetIntegral c Z₁ + choquetIntegral c Z₂`. -/
theorem choquetIntegral_add_le {c : Finset α → ℝ} (Z₁ Z₂ : α → ℝ) :
    choquetIntegral c (fun a => Z₁ a + Z₂ a) ≤ choquetIntegral c Z₁ + choquetIntegral c Z₂ := by
  classical
  unfold choquetIntegral
  dsimp only
  refine Finset.sup'_le _ _ fun π _ => ?_
  have hsplit : choquetSum c (fun a => Z₁ a + Z₂ a) π =
      choquetSum c Z₁ π + choquetSum c Z₂ π := by
    simp only [choquetSum, add_mul, Finset.sum_add_distrib]
  rw [hsplit]
  exact add_le_add
    (Finset.le_sup' (fun σ : Fin (Fintype.card α) ≃ α => choquetSum c Z₁ σ) (Finset.mem_univ π))
    (Finset.le_sup' (fun σ : Fin (Fintype.card α) ≃ α => choquetSum c Z₂ σ) (Finset.mem_univ π))

/-- **Section 4.1 Positive Homogeneity:** `L(t · Z) = t · L(Z)` for `0 ≤ t`. -/
theorem choquetIntegral_smul {c : Finset α → ℝ} (hc : IsSubmodularCost c)
    {t : ℝ} (ht : 0 ≤ t) (Z : α → ℝ) :
    choquetIntegral c (fun a => t * Z a) = t * choquetIntegral c Z := by
  obtain ⟨π, hπ⟩ := exists_antitone_ordering Z
  have htπ : Antitone ((fun a => t * Z a) ∘ π) := fun i j hij =>
    mul_le_mul_of_nonneg_left (hπ hij) ht
  rw [choquetIntegral_eq_of_antitone hc (fun a => t * Z a) htπ,
    choquetIntegral_eq_of_antitone hc Z hπ]
  simp only [choquetSum, mul_assoc, ← Finset.mul_sum]

/-- **Zero Function Value:** `L(0) = 0`. -/
theorem choquetIntegral_zero {c : Finset α → ℝ} (hc : IsSubmodularCost c) :
    choquetIntegral c (fun _ => 0) = 0 := by
  obtain ⟨π, hπ⟩ := exists_antitone_ordering (fun _ : α => (0 : ℝ))
  rw [choquetIntegral_eq_of_antitone hc _ hπ]
  simp [choquetSum]

/-- **Nonnegativity for Nonnegative Variables:** `0 ≤ Z → 0 ≤ L(Z)`. -/
theorem choquetIntegral_nonneg {c : Finset α → ℝ} (hc : IsSubmodularCost c)
    {Z : α → ℝ} (hZ : ∀ a, 0 ≤ Z a) : 0 ≤ choquetIntegral c Z := by
  obtain ⟨π, hπ⟩ := exists_antitone_ordering Z
  rw [choquetIntegral_eq_levelSum hc Z hπ]
  refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (hc.nonneg _)
  unfold choquetGap
  by_cases h : k.1 + 1 < Fintype.card α
  · simp only [h, ↓reduceDIte, sub_nonneg]
    exact hπ (Nat.le_succ k.1)
  · simp [h, hZ (π k)]

/-- **Finite-Sum Subadditivity:** `L(∑_{i ∈ S} Z_i) ≤ ∑_{i ∈ S} L(Z_i)`. -/
theorem choquetIntegral_finset_sum_le {ι : Type*} {c : Finset α → ℝ} (hc : IsSubmodularCost c)
    (S : Finset ι) (Z : ι → α → ℝ) :
    choquetIntegral c (fun a => ∑ i ∈ S, Z i a) ≤ ∑ i ∈ S, choquetIntegral c (Z i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [choquetIntegral_zero hc]
  | insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hadd := choquetIntegral_add_le (c := c) (Z i) (fun a => ∑ j ∈ S, Z j a)
    linarith

/-- **Monotonicity (under explicit monotone-`c` premise):**
if `A ⊆ B → c A ≤ c B` and `Z₁ ≤ Z₂`, then `L(Z₁) ≤ L(Z₂)`. -/
theorem choquetIntegral_mono {c : Finset α → ℝ}
    (hc_mono : ∀ A B : Finset α, A ⊆ B → c A ≤ c B)
    {Z₁ Z₂ : α → ℝ} (hZ : ∀ a, Z₁ a ≤ Z₂ a) :
    choquetIntegral c Z₁ ≤ choquetIntegral c Z₂ := by
  classical
  unfold choquetIntegral
  dsimp only
  refine Finset.sup'_le _ _ fun π _ => ?_
  have hle : choquetSum c Z₁ π ≤ choquetSum c Z₂ π := by
    unfold choquetSum
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hZ (π k)) ?_
    rw [sub_nonneg, choquetPrefixSet_succ]
    exact hc_mono _ _ (Finset.subset_insert _ _)
  exact hle.trans
    (Finset.le_sup' (fun σ : Fin (Fintype.card α) ≃ α => choquetSum c Z₂ σ) (Finset.mem_univ π))

omit [DecidableEq α] in
lemma gap_nonneg_of_antitone {Z : α → ℝ} (hZ : ∀ a, 0 ≤ Z a)
    {π : Fin (Fintype.card α) ≃ α} (hπ : Antitone (Z ∘ π)) (k : Fin (Fintype.card α)) :
    0 ≤ choquetGap Z π k := by
  unfold choquetGap
  by_cases h : k.1 + 1 < Fintype.card α
  · simp only [h, ↓reduceDIte, sub_nonneg]
    exact hπ (Nat.le_succ k.1)
  · simp [h, hZ (π k)]

omit [DecidableEq α] in
lemma sum_choquetGap_le {Z : α → ℝ} {M : ℝ} (hM_nonneg : 0 ≤ M) (hZM : ∀ a, Z a ≤ M)
    (π : Fin (Fintype.card α) ≃ α) :
    ∑ k : Fin (Fintype.card α), choquetGap Z π k ≤ M := by
  let n := Fintype.card α
  let val : ℕ → ℝ := fun m => if h : m < n then Z (π ⟨m, h⟩) else 0
  have hsum : ∑ k : Fin n, choquetGap Z π k = ∑ m ∈ Finset.range n, (val m - val (m + 1)) := by
    refine Finset.sum_bij (fun k _ => k.1)
      (fun k _ => Finset.mem_range.mpr k.2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
      (fun k _ => by
        simp only [choquetGap, val, k.2, ↓reduceDIte, Fin.eta]; rfl)
  rw [hsum, Finset.sum_range_sub' val n]
  simp only [val, lt_self_iff_false, ↓reduceDIte, sub_zero]
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
    exact hZM (π ⟨0, hn⟩)
  · simp [hn, hM_nonneg]

lemma level_decomp_eq (Z : α → ℝ) (π : Fin (Fintype.card α) ≃ α) (a : α) :
    Z a = ∑ k : Fin (Fintype.card α), if a ∈ choquetPrefixSet π (k.1 + 1) then choquetGap Z π k else 0 := by
  let n := Fintype.card α
  set j := π.symm a
  let val : ℕ → ℝ := fun m => if h : m < n then Z (π ⟨m, h⟩) else 0
  have hmem : ∀ k : Fin n, a ∈ choquetPrefixSet π (k.1 + 1) ↔ j.1 ≤ k.1 := fun k => by
    simp only [choquetPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and, j]
    exact Nat.lt_succ_iff
  have hsum : (∑ k : Fin n, if a ∈ choquetPrefixSet π (k.1 + 1) then choquetGap Z π k else 0) =
      ∑ m ∈ Finset.range (n - j.1), (val (j.1 + m) - val (j.1 + (m + 1))) := by
    rw [← Finset.sum_filter_of_ne (p := fun k : Fin n => j.1 ≤ k.1) (fun k _ hk => by
      by_contra hnot
      exact hk (by simp [hmem k, hnot]))]
    refine Finset.sum_bij (fun k _ => k.1 - j.1)
      (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
      (fun k₁ hk₁ k₂ hk₂ h => by
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega))
      (fun m hm => by
        have hm' := Finset.mem_range.mp hm
        refine ⟨⟨j.1 + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        dsimp; omega)
      (fun k hk => by
        have hjk : j.1 ≤ k.1 := (Finset.mem_filter.mp hk).2
        have heq : j.1 + (k.1 - j.1) = k.1 := Nat.add_sub_of_le hjk
        have heq1 : j.1 + (k.1 - j.1 + 1) = k.1 + 1 := by omega
        simp only [hmem k, hjk, ↓reduceIte, choquetGap, val, heq, heq1, k.2, ↓reduceDIte, Fin.eta]
        rfl)
  rw [hsum, Finset.sum_range_sub' (fun m => val (j.1 + m)) (n - j.1)]
  have htop : j.1 + (n - j.1) = n := Nat.add_sub_of_le (le_of_lt j.2)
  have hjlt : j.1 < n := j.2
  simp only [add_zero, htop, val, hjlt, lt_self_iff_false, ↓reduceDIte, sub_zero, Fin.eta, j,
    Equiv.apply_symm_apply]

end Choquet

end BSDArtinCMRM.Proofs
