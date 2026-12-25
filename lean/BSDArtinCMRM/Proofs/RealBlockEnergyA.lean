-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.BlockEnergyDefs

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Matrix ComplexConjugate

/-! ### Section 4.3 Convolution Algebra, Elementary Real Idempotent, & Lemma 3.3(iii) Step (`RealBlockEnergyA.lean`)

Proves (equation numbers verified against frozen `paper_v131/.latexmk/manuscript.aux`):
- Scaled-subgroup convolution algebra and star involution (`groupStar_involutive`,
  `groupStar_conv`, `groupConv_assoc`, `scaledExt_star`, `scaledExt_conv`).
- Section 4.3 elementary real idempotent `e = e* = e * e`, mean-zero double translates, and exact
  correlation identity `|K|⁻¹ ∑_k e(k) e(k c) = e(c)` (`sec4_elem_real_idempotent`,
  `sec4_elem_real_idempotent_of_factor`, retaining `TeX 2021–2022` nonconjugacy `γ ≠ γ⁻¹` and
  choosing `d ∈ {1, 2}` after pullback).
- Lemma 3.3(iii) finite-group conjugation-averaged trace step (`TeX 1035–1038`; the analytic
  weighted prime-sum claim at `TeX 1024–1029` remains outside this algebraic step) and its
  `⟨Φ⟩`-orbit-cycle decomposition (`lem_prime_sums_haar_double_avg`,
  `lem_prime_sums_orbit_cycle_sum`).
- Finite orbit-sum step toward `Eq. (4.1)` (`sc:central-energy`, `TeX 2036–2040`,
  `sec4_elem_real_proj_conj_avg`; `Eq. (4.1)` itself `B(e) = d r / 2` at `TeX 2033–2035`, the
  weighted prime estimate, compact-group identification, and energy limit remain separate).
-/

private lemma subgroup_index_ne_zero {K : Type*} [Group K] [Fintype K] (J : Subgroup K) :
    J.index ≠ 0 := by
  have : Fintype J := Fintype.ofFinite J
  have hmul : J.index * Fintype.card J = Fintype.card K := by
    simpa [Nat.card_eq_fintype_card] using J.index_mul_card
  intro h0
  rw [h0, zero_mul] at hmul
  exact Fintype.card_pos.ne' hmul.symm

private lemma sum_dite_subgroup {K α : Type*} [Group K] [Fintype K] [AddCommMonoid α]
    (J : Subgroup K) [Fintype J] [DecidablePred (· ∈ J)] (g : J → α) :
    (∑ y : K, if hy : y ∈ J then g ⟨y, hy⟩ else 0) = ∑ y : J, g y := by
  calc
    (∑ y : K, if hy : y ∈ J then g ⟨y, hy⟩ else 0)
        = ∑ y ∈ Finset.univ.filter (· ∈ J), if hy : y ∈ J then g ⟨y, hy⟩ else 0 := by
          refine (Finset.sum_filter_of_ne fun y _ hy => ?_).symm
          by_contra hnot
          exact hy (by simp [hnot])
    _ = ∑ y : J, g y := by
          refine (Finset.sum_bij (fun (y : J) _ => (y : K))
            (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
            (fun y _ => by simp [y.2])).symm

lemma groupStar_involutive {K : Type*} [Group K] (f : K → ℝ) :
    groupStar (groupStar f) = f := by
  ext x
  simp [groupStar]

lemma groupStar_conv {K : Type*} [Group K] [Fintype K] (f g : K → ℝ) :
    groupStar (groupConv f g) = groupConv (groupStar g) (groupStar f) := by
  ext x
  unfold groupStar groupConv
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun y => ?_
  simp [mul_assoc, mul_comm]

lemma groupConv_assoc {K : Type*} [Group K] [Fintype K] (f g h : K → ℝ) :
    groupConv (groupConv f g) h = groupConv f (groupConv g h) := by
  ext x
  unfold groupConv
  have hlhs :
      ((Fintype.card K : ℝ)⁻¹) * ∑ z : K, (((Fintype.card K : ℝ)⁻¹) * ∑ y : K, f y * g (y⁻¹ * z)) * h (z⁻¹ * x) =
      ((Fintype.card K : ℝ)⁻¹) * ((Fintype.card K : ℝ)⁻¹) *
        ∑ z : K, ∑ y : K, f y * g (y⁻¹ * z) * h (z⁻¹ * x) := by
    have h1 : ∀ z : K, (((Fintype.card K : ℝ)⁻¹) * ∑ y : K, f y * g (y⁻¹ * z)) * h (z⁻¹ * x) =
        ((Fintype.card K : ℝ)⁻¹) * ∑ y : K, f y * g (y⁻¹ * z) * h (z⁻¹ * x) := by
      intro z
      rw [mul_assoc, Finset.sum_mul]
    simp_rw [h1, ← Finset.mul_sum, mul_assoc]
  have hrhs :
      ((Fintype.card K : ℝ)⁻¹) * ∑ y : K, f y * (((Fintype.card K : ℝ)⁻¹) * ∑ w : K, g w * h (w⁻¹ * (y⁻¹ * x))) =
      ((Fintype.card K : ℝ)⁻¹) * ((Fintype.card K : ℝ)⁻¹) *
        ∑ y : K, ∑ w : K, f y * g w * h (w⁻¹ * (y⁻¹ * x)) := by
    have h1 : ∀ y : K, f y * (((Fintype.card K : ℝ)⁻¹) * ∑ w : K, g w * h (w⁻¹ * (y⁻¹ * x))) =
        ((Fintype.card K : ℝ)⁻¹) * ∑ w : K, f y * g w * h (w⁻¹ * (y⁻¹ * x)) := by
      intro y
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => by ring
    simp_rw [h1, ← Finset.mul_sum, mul_assoc]
  rw [hlhs, hrhs]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun z => ?_
  simp [mul_assoc]

lemma scaledExt_star {K : Type*} [Group K] [Fintype K] (J : Subgroup K) (f : J → ℝ) :
    groupStar (scaledExt J f) = scaledExt J (groupStar f) := by
  classical
  ext x
  simp only [groupStar, scaledExt]
  by_cases hx : x ∈ J
  · have hx' : x⁻¹ ∈ J := J.inv_mem hx
    simp only [hx, hx', ↓reduceDIte]
    rfl
  · have hx' : x⁻¹ ∉ J := fun h => hx (by simpa using J.inv_mem h)
    simp only [hx, hx', ↓reduceDIte]

lemma scaledExt_conv {K : Type*} [Group K] [Fintype K] (J : Subgroup K) [Fintype J]
    (f g : J → ℝ) :
    groupConv (scaledExt J f) (scaledExt J g) = scaledExt J (groupConv f g) := by
  classical
  ext x
  simp only [groupConv, scaledExt]
  have hcard : (Fintype.card K : ℝ) = (J.index : ℝ) * (Fintype.card J : ℝ) := by
    have hnat : J.index * Fintype.card J = Fintype.card K := by
      simpa [Nat.card_eq_fintype_card] using J.index_mul_card
    exact_mod_cast hnat.symm
  have hidx_ne : (J.index : ℝ) ≠ 0 := by exact_mod_cast subgroup_index_ne_zero J
  have hJ_ne : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos (α := J) |>.ne'
  by_cases hx : x ∈ J
  · simp only [hx, ↓reduceDIte]
    have hsum : (∑ y : K,
        (if hy : y ∈ J then (J.index : ℝ) * f ⟨y, hy⟩ else 0) *
        (if hyx : y⁻¹ * x ∈ J then (J.index : ℝ) * g ⟨y⁻¹ * x, hyx⟩ else 0)) =
        (J.index : ℝ) * (J.index : ℝ) * ∑ y : J, f y * g (y⁻¹ * ⟨x, hx⟩) := by
      rw [Finset.mul_sum]
      calc
        (∑ y : K,
            (if hy : y ∈ J then (J.index : ℝ) * f ⟨y, hy⟩ else 0) *
            (if hyx : y⁻¹ * x ∈ J then (J.index : ℝ) * g ⟨y⁻¹ * x, hyx⟩ else 0))
            = ∑ y : K, if hy : y ∈ J then
                ((J.index : ℝ) * f ⟨y, hy⟩) * ((J.index : ℝ) * g (⟨y, hy⟩⁻¹ * ⟨x, hx⟩)) else 0 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hy : y ∈ J
              · have hyx : y⁻¹ * x ∈ J := J.mul_mem (J.inv_mem hy) hx
                simp only [hy, hyx, ↓reduceDIte]
                rfl
              · simp only [hy, ↓reduceDIte, zero_mul]
        _ = ∑ y : J, ((J.index : ℝ) * f y) * ((J.index : ℝ) * g (y⁻¹ * ⟨x, hx⟩)) :=
              sum_dite_subgroup J (fun y : J => ((J.index : ℝ) * f y) * ((J.index : ℝ) * g (y⁻¹ * ⟨x, hx⟩)))
        _ = ∑ y : J, (J.index : ℝ) * (J.index : ℝ) * (f y * g (y⁻¹ * ⟨x, hx⟩)) := by
              refine Finset.sum_congr rfl fun y _ => by ring
    rw [hsum, hcard]
    field_simp [hidx_ne, hJ_ne]
  · simp only [hx, ↓reduceDIte]
    have hzero : ∀ y : K,
        (if hy : y ∈ J then (J.index : ℝ) * f ⟨y, hy⟩ else 0) *
        (if hyx : y⁻¹ * x ∈ J then (J.index : ℝ) * g ⟨y⁻¹ * x, hyx⟩ else 0) = 0 := by
      intro y
      by_cases hy : y ∈ J
      · have hyx : y⁻¹ * x ∉ J := fun h => hx (by simpa using J.mul_mem hy h)
        simp only [hy, hyx, ↓reduceDIte, mul_zero]
      · simp only [hy, ↓reduceDIte, zero_mul]
    simp [hzero]

private lemma norm_charUnits_eq_one_rbe {J : Type*} [Group J] [Fintype J]
    (ψ : J →* ℂˣ) (k : J) : ‖(ψ k : ℂ)‖ = 1 := by
  have hpow : (ψ k : ℂ) ^ Fintype.card J = 1 := by
    have h1 : (ψ k) ^ Fintype.card J = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    have h2 := congrArg (fun u : ℂˣ => (u : ℂ)) h1
    simpa [Units.val_pow_eq_pow_val] using h2
  have hn : ‖(ψ k : ℂ)‖ ^ Fintype.card J = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hn

private lemma star_charUnits_eq_inv {J : Type*} [Group J] [Fintype J]
    (ψ : J →* ℂˣ) (k : J) : star (ψ k : ℂ) = (ψ k⁻¹ : ℂ) := by
  have hnorm : ‖(ψ k : ℂ)‖ = 1 := norm_charUnits_eq_one_rbe ψ k
  have hmul : (ψ k : ℂ) * star (ψ k : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hnorm]
    norm_num
  have hinv : (ψ k⁻¹ : ℂ) = (ψ k : ℂ)⁻¹ := by
    simp [map_inv]
  rw [hinv]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma two_re_charUnits {J : Type*} [Group J] [Fintype J]
    (ψ : J →* ℂˣ) (k : J) :
    ((2 * (ψ k : ℂ).re : ℝ) : ℂ) = (ψ k : ℂ) + (ψ⁻¹ k : ℂ) := by
  have h := Complex.add_conj (ψ k : ℂ)
  have hst : (starRingEnd ℂ) (ψ k : ℂ) = (ψ⁻¹ k : ℂ) := by
    rw [← Complex.star_def, star_charUnits_eq_inv, MonoidHom.inv_apply, map_inv]
  calc
    ((2 * (ψ k : ℂ).re : ℝ) : ℂ) = (ψ k : ℂ) + (starRingEnd ℂ) (ψ k : ℂ) := h.symm
    _ = (ψ k : ℂ) + (ψ⁻¹ k : ℂ) := by rw [hst]

private lemma sum_charUnits_eq_zero {J : Type*} [Group J] [Fintype J]
    {ψ : J →* ℂˣ} (hψ : ψ ≠ 1) : ∑ k : J, (ψ k : ℂ) = 0 := by
  have hex : ∃ a : J, (ψ a : ℂ) ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hψ
    ext k
    exact hall k
  obtain ⟨a, ha⟩ := hex
  have hshift : (ψ a : ℂ) * ∑ k : J, (ψ k : ℂ) = ∑ k : J, (ψ k : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun k => ?_
    simp [map_mul]
  have hsub : ((ψ a : ℂ) - 1) * ∑ k : J, (ψ k : ℂ) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha)

private lemma conv_charUnits_complex {J : Type*} [Group J] [Fintype J]
    (ψ₁ ψ₂ : J →* ℂˣ) (x : J) :
    letI := Classical.decEq (J →* ℂˣ)
    ((Fintype.card J : ℂ)⁻¹) * ∑ y : J, (ψ₁ y : ℂ) * (ψ₂ (y⁻¹ * x) : ℂ) =
      if ψ₁ = ψ₂ then (ψ₁ x : ℂ) else 0 := by
  classical
  have hfactor : ∑ y : J, (ψ₁ y : ℂ) * (ψ₂ (y⁻¹ * x) : ℂ) =
      (∑ y : J, ((ψ₁ * ψ₂⁻¹) y : ℂ)) * (ψ₂ x : ℂ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val,
      map_mul, map_inv]
    ring
  rw [hfactor]
  by_cases hEq : ψ₁ = ψ₂
  · subst hEq
    have hcard : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos (α := J) |>.ne'
    have hone : ∀ y : J, ((ψ₁ * ψ₁⁻¹) y : ℂ) = 1 := fun y => by simp
    simp only [↓reduceIte, hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  · simp only [hEq, ↓reduceIte]
    have hne : ψ₁ * ψ₂⁻¹ ≠ 1 := by
      intro h1
      apply hEq
      ext y
      have hy : (ψ₁ y) * (ψ₂ y)⁻¹ = 1 := by
        simpa [MonoidHom.mul_apply, MonoidHom.inv_apply] using congrArg (fun f => f y) h1
      exact congrArg Units.val (eq_of_mul_inv_eq_one hy)
    rw [sum_charUnits_eq_zero hne, zero_mul, mul_zero]

private lemma real_char_eq_re {J : Type*} [Group J] [Fintype J]
    {χ : J →* ℂˣ} (hreal : χ = χ⁻¹) (k : J) :
    ((χ k : ℂ).re : ℂ) = (χ k : ℂ) := by
  have h2 := two_re_charUnits χ k
  have hinv : (χ⁻¹ k : ℂ) = (χ k : ℂ) := by rw [← hreal]
  rw [hinv] at h2
  push_cast at h2
  linear_combination h2 / 2

private lemma idempotent_of_inv_closed_char_finset {J : Type*} [Group J] [Fintype J]
    (S : Finset (J →* ℂˣ)) (hinv : ∀ ψ ∈ S, ψ⁻¹ ∈ S) (h1 : (1 : J →* ℂˣ) ∉ S)
    (f : J → ℝ) (hf : ∀ k : J, (f k : ℂ) = ∑ ψ ∈ S, (ψ k : ℂ)) :
    groupStar f = f ∧ groupConv f f = f ∧ (∑ k : J, f k = 0) := by
  classical
  have hstar : groupStar f = f := by
    ext k
    apply Complex.ofReal_injective
    rw [groupStar, hf k⁻¹, hf k]
    refine Finset.sum_bij (fun ψ _ => ψ⁻¹) (fun ψ hψ => hinv ψ hψ)
      (fun _ _ _ _ h => inv_injective h)
      (fun ψ hψ => ⟨ψ⁻¹, hinv ψ hψ, inv_inv ψ⟩)
      (fun ψ _ => ?_)
    simp [map_inv]
  have hconv : groupConv f f = f := by
    ext x
    apply Complex.ofReal_injective
    unfold groupConv
    push_cast
    simp_rw [hf]
    have hswap : (∑ y : J, (∑ ψ₁ ∈ S, (ψ₁ y : ℂ)) * (∑ ψ₂ ∈ S, (ψ₂ (y⁻¹ * x) : ℂ))) =
        ∑ ψ₁ ∈ S, ∑ ψ₂ ∈ S, ∑ y : J, (ψ₁ y : ℂ) * (ψ₂ (y⁻¹ * x) : ℂ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ψ₁ _ => ?_
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    calc
      ∑ ψ₁ ∈ S, ((Fintype.card J : ℂ)⁻¹) * ∑ ψ₂ ∈ S, ∑ y : J, (ψ₁ y : ℂ) * (ψ₂ (y⁻¹ * x) : ℂ)
          = ∑ ψ₁ ∈ S, ∑ ψ₂ ∈ S, ((Fintype.card J : ℂ)⁻¹) *
              ∑ y : J, (ψ₁ y : ℂ) * (ψ₂ (y⁻¹ * x) : ℂ) := by
            refine Finset.sum_congr rfl fun ψ₁ _ => by rw [Finset.mul_sum]
      _ = ∑ ψ₁ ∈ S, ∑ ψ₂ ∈ S, if ψ₁ = ψ₂ then (ψ₁ x : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun ψ₁ _ => Finset.sum_congr rfl fun ψ₂ _ =>
              conv_charUnits_complex ψ₁ ψ₂ x
      _ = ∑ ψ₁ ∈ S, (ψ₁ x : ℂ) := by
            refine Finset.sum_congr rfl fun ψ₁ hψ₁ => ?_
            simp [hψ₁]
  have hmean : ∑ k : J, f k = 0 := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hf]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ψ hψ => ?_
    exact sum_charUnits_eq_zero (fun h => h1 (h ▸ hψ))
  exact ⟨hstar, hconv, hmean⟩

/-- **Section 4.3 Elementary Real Idempotent (`TeX 2008–2033`, step toward `Eq. (4.1)`):**
For a finite group `K`, subgroup `J ≤ K` of index `n = [K : J]`, and characters `γ, χ : J →* ℂˣ`
such that `γ · χ` and `γ · χ⁻¹` are nonreal and non-conjugate (`γ ≠ γ⁻¹`, i.e., `γ² ≠ 1`,
`TeX 2021–2022`), setting `d = 1` if `χ = χ⁻¹` (real `χ`) and `d = 2` otherwise (nonreal `χ`),
the elementary real projection `e(k) = 2 d n · 1_J(k) · Re(γ(k)) · Re(χ(k))` is a self-adjoint
idempotent (`e = e* = e * e`), every double translate of `e` has mean zero, and `e` satisfies the
exact correlation identity `|K|⁻¹ ∑_k e(k) e(k c) = e(c)`. -/
theorem sec4_elem_real_idempotent {K : Type*} [Group K] [Fintype K]
    (J : Subgroup K) (γ χ : J →* ℂˣ)
    (hγχ_nonreal : γ * χ ≠ (γ * χ)⁻¹)
    (hγχinv_nonreal : γ * χ⁻¹ ≠ (γ * χ⁻¹)⁻¹)
    (hγ_nonreal : γ ≠ γ⁻¹) :
    letI := Classical.decEq (J →* ℂˣ)
    let d : ℕ := if χ = χ⁻¹ then 1 else 2
    let e : K → ℝ := elemRealProj J γ χ d
    groupStar e = e ∧
    groupConv e e = e ∧
    (∀ a b : K, ∑ k : K, e (a * k * b) = 0) ∧
    (∀ c : K, ((Fintype.card K : ℝ)⁻¹) * ∑ k : K, e k * e (k * c) = e c) := by
  classical
  have : Fintype J := Fintype.ofFinite J
  set d : ℕ := if χ = χ⁻¹ then 1 else 2
  set f : J → ℝ := fun k => 2 * (d : ℝ) * (γ k : ℂ).re * (χ k : ℂ).re
  set e : K → ℝ := scaledExt J f
  have hne_one_of_ne_inv : ∀ ψ : J →* ℂˣ, ψ ≠ ψ⁻¹ → (1 : J →* ℂˣ) ≠ ψ ∧ (1 : J →* ℂˣ) ≠ ψ⁻¹ := by
    intro ψ hψ
    refine ⟨fun h => hψ (by ext k; simp [← h]), fun h => hψ ?_⟩
    have h' : ψ = 1 := by
      ext k
      have hk := congrArg (fun g => g k) h
      simp only [MonoidHom.one_apply, MonoidHom.inv_apply] at hk
      have hk' : (ψ k : ℂˣ) = 1 := by simpa using congrArg Inv.inv hk.symm
      exact congrArg Units.val hk'
    ext k
    simp [h']
  have hf_props : groupStar f = f ∧ groupConv f f = f ∧ (∑ k : J, f k = 0) := by
    by_cases hreal : χ = χ⁻¹
    · have hd : d = 1 := by
        change (if χ = χ⁻¹ then 1 else 2) = 1
        exact ite_eq_left_iff.mpr fun h => (h hreal).elim
      let θ : J →* ℂˣ := γ * χ
      let S : Finset (J →* ℂˣ) := {θ, θ⁻¹}
      have hθ_ne : θ ≠ θ⁻¹ := hγχ_nonreal
      have hinv : ∀ ψ ∈ S, ψ⁻¹ ∈ S := by
        intro ψ hψ
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hψ ⊢
        rcases hψ with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (inv_inv θ)
      have h1 : (1 : J →* ℂˣ) ∉ S := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact hne_one_of_ne_inv θ hθ_ne
      have hf_eq : ∀ k : J, (f k : ℂ) = ∑ ψ ∈ S, (ψ k : ℂ) := by
        intro k
        rw [Finset.sum_pair hθ_ne]
        have hre_χ : ((χ k : ℂ).re : ℂ) = (χ k : ℂ) := real_char_eq_re hreal k
        have h2γ := two_re_charUnits γ k
        have hχinv : (χ⁻¹ k : ℂ) = (χ k : ℂ) := by rw [← hreal]
        simp only [f, hd, Nat.cast_one, mul_one, θ, MonoidHom.mul_apply, MonoidHom.inv_apply,
          Units.val_mul, Units.val_inv_eq_inv_val]
        calc
          ((2 * (γ k : ℂ).re * (χ k : ℂ).re : ℝ) : ℂ)
              = ((2 * (γ k : ℂ).re : ℝ) : ℂ) * ((χ k : ℂ).re : ℂ) := by push_cast; ring
          _ = ((γ k : ℂ) + (γ⁻¹ k : ℂ)) * (χ k : ℂ) := by rw [h2γ, hre_χ]
          _ = (γ k : ℂ) * (χ k : ℂ) + (γ⁻¹ k : ℂ) * (χ⁻¹ k : ℂ) := by rw [hχinv]; ring
          _ = (γ k : ℂ) * (χ k : ℂ) + ((γ k : ℂ) * (χ k : ℂ))⁻¹ := by
                simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, mul_inv]
      exact idempotent_of_inv_closed_char_finset S hinv h1 f hf_eq
    · have hd : d = 2 := by
        change (if χ = χ⁻¹ then 1 else 2) = 2
        exact ite_eq_right_iff.mpr fun h => (hreal h).elim
      let θ₁ : J →* ℂˣ := γ * χ
      let θ₂ : J →* ℂˣ := γ * χ⁻¹
      let S : Finset (J →* ℂˣ) := {θ₁, θ₁⁻¹, θ₂, θ₂⁻¹}
      have h12 : θ₁ ≠ θ₂ := fun h => hreal (mul_left_cancel h)
      have h11 : θ₁ ≠ θ₁⁻¹ := hγχ_nonreal
      have h22 : θ₂ ≠ θ₂⁻¹ := hγχinv_nonreal
      have h12inv : θ₁ ≠ θ₂⁻¹ := by
        intro h
        apply hγ_nonreal
        ext k
        have hk : (γ k : ℂˣ) * χ k = (γ k)⁻¹ * χ k := by
          have hk0 := congrArg (fun g => g k) h
          simp only [θ₁, θ₂, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv, inv_inv] at hk0
          exact hk0
        exact congrArg Units.val (mul_right_cancel hk)
      have h1inv2 : θ₁⁻¹ ≠ θ₂ := by
        intro h
        apply h12inv
        ext k
        have hk := congrArg (fun g => g k) h
        simp only [MonoidHom.inv_apply] at hk
        have hk' := congrArg Inv.inv hk
        simpa [inv_inv] using congrArg Units.val hk'
      have h1inv2inv : θ₁⁻¹ ≠ θ₂⁻¹ := fun h => h12 (inv_injective h)
      have hinv : ∀ ψ ∈ S, ψ⁻¹ ∈ S := by
        intro ψ hψ
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hψ ⊢
        rcases hψ with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (inv_inv θ₁)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl (inv_inv θ₂)))
      have h1 : (1 : J →* ℂˣ) ∉ S := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
        have ⟨ha, hb⟩ := hne_one_of_ne_inv θ₁ h11
        have ⟨hc, hd'⟩ := hne_one_of_ne_inv θ₂ h22
        exact ⟨ha, hb, hc, hd'⟩
      have hf_eq : ∀ k : J, (f k : ℂ) = ∑ ψ ∈ S, (ψ k : ℂ) := by
        intro k
        have hsumS : ∑ ψ ∈ S, (ψ k : ℂ) =
            (θ₁ k : ℂ) + (θ₁⁻¹ k : ℂ) + (θ₂ k : ℂ) + (θ₂⁻¹ k : ℂ) := by
          simp only [S]
          rw [Finset.sum_insert (by simp [h11, h12, h12inv])]
          rw [Finset.sum_insert (by simp [h1inv2, h1inv2inv])]
          rw [Finset.sum_pair h22]
          ring
        rw [hsumS]
        have h2γ := two_re_charUnits γ k
        have h2χ := two_re_charUnits χ k
        simp only [f, hd, Nat.cast_ofNat, θ₁, θ₂, MonoidHom.mul_apply, MonoidHom.inv_apply,
          Units.val_mul, Units.val_inv_eq_inv_val]
        calc
          ((2 * 2 * (γ k : ℂ).re * (χ k : ℂ).re : ℝ) : ℂ)
              = ((2 * (γ k : ℂ).re : ℝ) : ℂ) * ((2 * (χ k : ℂ).re : ℝ) : ℂ) := by
                push_cast; ring
          _ = ((γ k : ℂ) + (γ⁻¹ k : ℂ)) * ((χ k : ℂ) + (χ⁻¹ k : ℂ)) := by rw [h2γ, h2χ]
          _ = (γ k : ℂ) * (χ k : ℂ) + ((γ k : ℂ) * (χ k : ℂ))⁻¹ +
              (γ k : ℂ) * (χ k : ℂ)⁻¹ + ((γ k : ℂ) * (χ k : ℂ)⁻¹)⁻¹ := by
                simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
                ring
      exact idempotent_of_inv_closed_char_finset S hinv h1 f hf_eq
  have he_star : groupStar e = e := by
    rw [scaledExt_star, hf_props.1]
  have he_conv : groupConv e e = e := by
    rw [scaledExt_conv, hf_props.2.1]
  have he_mean : ∑ k : K, e k = 0 := by
    have hsum : ∑ k : K, e k = (J.index : ℝ) * ∑ k : J, f k := by
      rw [Finset.mul_sum]
      exact sum_dite_subgroup J (fun k : J => (J.index : ℝ) * f k)
    rw [hsum, hf_props.2.2, mul_zero]
  have he_trans_mean : ∀ a b : K, ∑ k : K, e (a * k * b) = 0 := by
    intro a b
    let eqv : K ≃ K := (Equiv.mulLeft a).trans (Equiv.mulRight b)
    have hreidx : ∑ k : K, e (a * k * b) = ∑ k : K, e k :=
      Fintype.sum_equiv eqv _ _ fun k => by simp [eqv]
    rw [hreidx, he_mean]
  have he_corr : ∀ c : K, ((Fintype.card K : ℝ)⁻¹) * ∑ k : K, e k * e (k * c) = e c := by
    intro c
    have hEq := congrFun he_conv c
    rw [← hEq]
    unfold groupConv
    congr 1
    refine Fintype.sum_equiv (Equiv.inv K) _ _ fun k => ?_
    have hk : e k = e k⁻¹ := (congrFun he_star k).symm
    simp [hk]
  exact ⟨he_star, he_conv, he_trans_mean, he_corr⟩

/-- Corollary of `sec4_elem_real_idempotent` for a factored character `χ₀ ∘ π` (`π : J →* H`)
restricting trivially on an element `t ∈ ker π` where `γ(t)` is nonreal (`TeX 2015–2023`):
nonconjugacy (`γ ≠ γ⁻¹`) and nonreality of `γ · (χ₀ ∘ π)` and `γ · (χ₀ ∘ π)⁻¹` follow
automatically from `γ(t) ≠ γ(t)⁻¹`. -/
theorem sec4_elem_real_idempotent_of_factor {K H : Type*} [Group K] [Fintype K] [Group H]
    (J : Subgroup K) (π : J →* H) (γ : J →* ℂˣ) (χ₀ : H →* ℂˣ)
    (t : J) (ht_ker : π t = 1) (ht_nonreal : γ t ≠ (γ t)⁻¹) :
    letI := Classical.decEq (J →* ℂˣ)
    let χ : J →* ℂˣ := χ₀.comp π
    let d : ℕ := if χ = χ⁻¹ then 1 else 2
    let e : K → ℝ := elemRealProj J γ χ d
    groupStar e = e ∧
    groupConv e e = e ∧
    (∀ a b : K, ∑ k : K, e (a * k * b) = 0) ∧
    (∀ c : K, ((Fintype.card K : ℝ)⁻¹) * ∑ k : K, e k * e (k * c) = e c) := by
  let χ : J →* ℂˣ := χ₀.comp π
  have hχt : χ t = 1 := by simp [χ, ht_ker]
  have hγ_nonreal : γ ≠ γ⁻¹ := fun h => ht_nonreal (by simpa using congrArg (fun f => f t) h)
  have hγχ_nonreal : γ * χ ≠ (γ * χ)⁻¹ := by
    intro h
    apply ht_nonreal
    have h1 := congrArg (fun f => f t) h
    simpa [hχt] using h1
  have hγχinv_nonreal : γ * χ⁻¹ ≠ (γ * χ⁻¹)⁻¹ := by
    intro h
    apply ht_nonreal
    have h1 := congrArg (fun f => f t) h
    simpa [hχt] using h1
  exact sec4_elem_real_idempotent J γ χ hγχ_nonreal hγχinv_nonreal hγ_nonreal


private lemma card_orbit_eq_cosetOrbitLen {K : Type*} [Group K] [Fintype K]
    (J : Subgroup K) (Φ : K) (q : K ⧸ J) [Fintype (MulAction.orbit (Subgroup.zpowers Φ) q)] :
    Fintype.card (MulAction.orbit (Subgroup.zpowers Φ) q) = cosetOrbitLen J Φ q := by
  set m := cosetOrbitLen J Φ q
  have hm_pos : 0 < m := cosetOrbitLen_pos J Φ q
  let e : Fin m ≃ MulAction.orbit (Subgroup.zpowers Φ) q :=
    Equiv.ofBijective
      (fun r => ⟨(Φ ^ (r : ℕ)) • q,
        ⟨⟨Φ ^ (r : ℕ), Subgroup.npow_mem_zpowers Φ r⟩, rfl⟩⟩)
      ⟨by
        intro r₁ r₂ hEq
        have hq : (Φ ^ (r₁ : ℕ)) • q = (Φ ^ (r₂ : ℕ)) • q := congrArg Subtype.val hEq
        ext
        rcases le_total (r₁ : ℕ) (r₂ : ℕ) with hle | hle
        · have hdiff : (Φ ^ ((r₂ : ℕ) - (r₁ : ℕ))) • q = q := by
            have hmul : (Φ ^ (r₁ : ℕ)) • ((Φ ^ ((r₂ : ℕ) - (r₁ : ℕ))) • q) = (Φ ^ (r₁ : ℕ)) • q := by
              rw [smul_smul, ← pow_add, Nat.add_sub_of_le hle, hq]
            exact MulAction.injective (Φ ^ (r₁ : ℕ)) hmul
          have hdvd : m ∣ ((r₂ : ℕ) - (r₁ : ℕ)) :=
            (pow_smul_eq_self_iff_orbitLen_dvd J Φ q _).mp hdiff
          have hlt : (r₂ : ℕ) - (r₁ : ℕ) < m := lt_of_le_of_lt (Nat.sub_le _ _) r₂.2
          have hzero : (r₂ : ℕ) - (r₁ : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          omega
        · have hdiff : (Φ ^ ((r₁ : ℕ) - (r₂ : ℕ))) • q = q := by
            have hmul : (Φ ^ (r₂ : ℕ)) • ((Φ ^ ((r₁ : ℕ) - (r₂ : ℕ))) • q) = (Φ ^ (r₂ : ℕ)) • q := by
              rw [smul_smul, ← pow_add, Nat.add_sub_of_le hle, hq.symm]
            exact MulAction.injective (Φ ^ (r₂ : ℕ)) hmul
          have hdvd : m ∣ ((r₁ : ℕ) - (r₂ : ℕ)) :=
            (pow_smul_eq_self_iff_orbitLen_dvd J Φ q _).mp hdiff
          have hlt : (r₁ : ℕ) - (r₂ : ℕ) < m := lt_of_le_of_lt (Nat.sub_le _ _) r₁.2
          have hzero : (r₁ : ℕ) - (r₂ : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          omega,
      by
        rintro ⟨x, ⟨⟨g, hg⟩, rfl⟩⟩
        rw [Subgroup.mem_zpowers_iff] at hg
        obtain ⟨z, rfl⟩ := hg
        have hN : Φ ^ Fintype.card K = 1 := pow_card_eq_one
        have hN_pos : (0 : ℤ) < (Fintype.card K : ℤ) := by exact_mod_cast Fintype.card_pos
        let k : ℕ := (z % (Fintype.card K : ℤ)).toNat
        have hk_nonneg : 0 ≤ z % (Fintype.card K : ℤ) := Int.emod_nonneg z hN_pos.ne'
        have hz_eq : Φ ^ z = Φ ^ k := by
          have hdiv : z = (Fintype.card K : ℤ) * (z / (Fintype.card K : ℤ)) +
              (z % (Fintype.card K : ℤ)) := (Int.mul_ediv_add_emod z _).symm
          conv_lhs => rw [hdiv]
          rw [zpow_add, zpow_mul, zpow_natCast, hN, one_zpow, one_mul,
            ← Int.toNat_of_nonneg hk_nonneg, zpow_natCast]
        refine ⟨⟨k % m, Nat.mod_lt k hm_pos⟩, Subtype.ext ?_⟩
        change (Φ ^ (k % m)) • q = (Φ ^ z) • q
        rw [hz_eq]
        have hdiv : k = k % m + m * (k / m) := by linarith [Nat.div_add_mod k m]
        conv_rhs => rw [hdiv]
        rw [pow_add, pow_mul, mul_smul]
        have hm_fix : (Φ ^ m) • q = q :=
          (pow_smul_eq_self_iff_orbitLen_dvd J Φ q m).mpr dvd_rfl
        have hpow_fix : ∀ t : ℕ, ((Φ ^ m) ^ t) • q = q := by
          intro t
          induction t with
          | zero => simp
          | succ t iht => rw [pow_succ', mul_smul, iht, hm_fix]
        rw [hpow_fix]⟩
  rw [← Fintype.card_fin m]
  exact (Fintype.card_congr e).symm


private lemma sum_right_subgroup_inv {K α : Type*} [Group K] [Fintype K] [AddCommMonoid α]
    (J : Subgroup K) [Fintype J] [Fintype (K ⧸ J)] (F : K → α)
    (hF_inv : ∀ (l : K) (h₀ : J), F (l * (h₀ : K)) = F l) :
    ∑ l : K, F l = Fintype.card J • ∑ q : K ⧸ J, F q.out := by
  let eqv : (K ⧸ J) × J ≃ K :=
    { toFun := fun p => p.1.out * (p.2 : K)
      invFun := fun l =>
        ⟨(l : K ⧸ J), ⟨((l : K ⧸ J).out)⁻¹ * l,
          QuotientGroup.eq.mp (QuotientGroup.out_eq' (l : K ⧸ J))⟩⟩
      left_inv := fun ⟨q, h₀⟩ => by
        have hq : ((q.out * (h₀ : K) : K) : K ⧸ J) = q := by
          rw [← QuotientGroup.out_eq' q]
          exact QuotientGroup.eq.mpr (by simp [J.inv_mem h₀.2])
        ext
        · exact hq
        · simp [hq]
      right_inv := fun l => by simp }
  rw [← Fintype.sum_equiv eqv (fun p => F (eqv p)) F (fun _ => rfl)]
  simp only [eqv, Equiv.coe_fn_mk]
  rw [Fintype.sum_prod_type]
  have hconst : ∀ q : K ⧸ J, ∑ h₀ : J, F (q.out * (h₀ : K)) = Fintype.card J • F q.out := by
    intro q
    simp_rw [hF_inv]
    rw [Finset.sum_const, Finset.card_univ]
  simp_rw [hconst, ← Finset.smul_sum]

private lemma sum_conj_coset_orbits {K α : Type*} [Group K] [Fintype K] [AddCommMonoid α]
    (J : Subgroup K) [Fintype (K ⧸ J)] (Φ : K) (j : ℕ) (φ : J → α)
    (hφ_conj : ∀ (h₀ x : J), φ (h₀⁻¹ * x * h₀) = φ x)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K ⧸ J)))] :
    letI := Classical.decPred (· ∈ J)
    (∑ q : K ⧸ J,
      if h : (q.out)⁻¹ * Φ ^ j * q.out ∈ J then φ ⟨(q.out)⁻¹ * Φ ^ j * q.out, h⟩ else 0) =
    ∑ ω : Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K ⧸ J)),
      let q₀ : K ⧸ J := Quotient.out ω
      let fω : ℕ := cosetOrbitLen J Φ q₀
      if fω ∣ j then fω • φ (cosetReturnFrob J Φ q₀ ^ (j / fω)) else 0 := by
  classical
  let F : K ⧸ J → α := fun q =>
    if h : (q.out)⁻¹ * Φ ^ j * q.out ∈ J then φ ⟨(q.out)⁻¹ * Φ ^ j * q.out, h⟩ else 0
  let orbRel := MulAction.orbitRel (Subgroup.zpowers Φ) (K ⧸ J)
  let proj : K ⧸ J → Quotient orbRel := Quotient.mk orbRel
  have hF_eval : ∀ q : K ⧸ J,
      F q = if cosetOrbitLen J Φ q ∣ j then
        φ (cosetReturnFrob J Φ q ^ (j / cosetOrbitLen J Φ q)) else 0 := by
    intro q
    simp only [F]
    have hiff : (q.out)⁻¹ * Φ ^ j * q.out ∈ J ↔ cosetOrbitLen J Φ q ∣ j := by
      rw [← smul_coset_eq_self_iff, QuotientGroup.out_eq', pow_smul_eq_self_iff_orbitLen_dvd]
    by_cases hdvd : cosetOrbitLen J Φ q ∣ j
    · have hmem : (q.out)⁻¹ * Φ ^ j * q.out ∈ J := hiff.mpr hdvd
      simp only [hmem, hdvd, ↓reduceDIte, ↓reduceIte]
      have hpow : (⟨(q.out)⁻¹ * Φ ^ j * q.out, hmem⟩ : J) =
          cosetReturnFrob J Φ q ^ (j / cosetOrbitLen J Φ q) := by
        apply Subtype.ext
        have hmul : cosetOrbitLen J Φ q * (j / cosetOrbitLen J Φ q) = j :=
          Nat.mul_div_cancel' hdvd
        have hconj_pow : ∀ (a x : K) (n : ℕ), (a⁻¹ * x * a) ^ n = a⁻¹ * x ^ n * a := by
          intro a x n
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, ih, pow_succ]; group
        simp only [Subgroup.coe_pow, cosetReturnFrob]
        rw [hconj_pow, ← pow_mul, hmul]
      rw [hpow]
    · have hnot : (q.out)⁻¹ * Φ ^ j * q.out ∉ J := mt hiff.mp hdvd
      simp [hnot, hdvd]
  have hF_const : ∀ q₁ q₂ : K ⧸ J, proj q₁ = proj q₂ → F q₁ = F q₂ := by
    intro q₁ q₂ hEq
    obtain ⟨⟨g, hg⟩, hsmul⟩ := Quotient.exact hEq
    rw [Subgroup.mem_zpowers_iff] at hg
    obtain ⟨z, rfl⟩ := hg
    have hcos : ((Φ ^ z * q₂.out : K) : K ⧸ J) = (q₁.out : K ⧸ J) := by
      calc
        ((Φ ^ z * q₂.out : K) : K ⧸ J) = (Φ ^ z) • ((q₂.out : K) : K ⧸ J) := rfl
        _ = (Φ ^ z) • q₂ := by rw [QuotientGroup.out_eq']
        _ = q₁ := hsmul
        _ = (q₁.out : K ⧸ J) := (QuotientGroup.out_eq' q₁).symm
    have hmem : (q₁.out)⁻¹ * (Φ ^ z * q₂.out) ∈ J := by
      simpa [mul_assoc] using J.inv_mem (QuotientGroup.eq.mp hcos)
    let h₀ : J := ⟨(q₁.out)⁻¹ * (Φ ^ z * q₂.out), hmem⟩
    have hl_eq : Φ ^ z * q₂.out = q₁.out * (h₀ : K) := by simp [h₀]
    have hcomm : (Φ ^ z)⁻¹ * Φ ^ j * Φ ^ z = Φ ^ j := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; omega
    have hconj : (q₂.out)⁻¹ * Φ ^ j * q₂.out =
        (h₀ : K)⁻¹ * ((q₁.out)⁻¹ * Φ ^ j * q₁.out) * (h₀ : K) := by
      calc
        (q₂.out)⁻¹ * Φ ^ j * q₂.out
            = (q₂.out)⁻¹ * ((Φ ^ z)⁻¹ * Φ ^ j * Φ ^ z) * q₂.out := by rw [hcomm]
        _ = (Φ ^ z * q₂.out)⁻¹ * Φ ^ j * (Φ ^ z * q₂.out) := by group
        _ = (q₁.out * (h₀ : K))⁻¹ * Φ ^ j * (q₁.out * (h₀ : K)) := by rw [hl_eq]
        _ = (h₀ : K)⁻¹ * ((q₁.out)⁻¹ * Φ ^ j * q₁.out) * (h₀ : K) := by group
    simp only [F]
    rw [hconj]
    by_cases hx : (q₁.out)⁻¹ * Φ ^ j * q₁.out ∈ J
    · have hx' : (h₀ : K)⁻¹ * ((q₁.out)⁻¹ * Φ ^ j * q₁.out) * (h₀ : K) ∈ J :=
        J.mul_mem (J.mul_mem (J.inv_mem h₀.2) hx) h₀.2
      simp only [hx, hx', ↓reduceDIte]
      exact (hφ_conj h₀ ⟨(q₁.out)⁻¹ * Φ ^ j * q₁.out, hx⟩).symm
    · have hx' : (h₀ : K)⁻¹ * ((q₁.out)⁻¹ * Φ ^ j * q₁.out) * (h₀ : K) ∉ J :=
        fun h => hx (by simpa [mul_assoc] using J.mul_mem (J.mul_mem h₀.2 h) (J.inv_mem h₀.2))
      simp [hx, hx']
  change ∑ q : K ⧸ J, F q = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  set q₀ : K ⧸ J := Quotient.out ω
  have hfib_eq : ∀ q ∈ Finset.univ.filter (fun q => proj q = ω), F q = F q₀ := fun q hq =>
    hF_const q q₀ ((Finset.mem_filter.mp hq).2.trans (Quotient.out_eq ω).symm)
  rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const]
  have hcard_fib : (Finset.univ.filter (fun q => proj q = ω)).card = cosetOrbitLen J Φ q₀ := by
    have : Fintype (MulAction.orbit (Subgroup.zpowers Φ) q₀) := Fintype.ofFinite _
    rw [← card_orbit_eq_cosetOrbitLen J Φ q₀, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨q, hq⟩ => ⟨q, Quotient.exact (hq.trans (Quotient.out_eq ω).symm)⟩
        invFun := fun ⟨q, hq⟩ => ⟨q, (Quotient.sound hq).trans (Quotient.out_eq ω)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard_fib, hF_eval q₀]
  by_cases hdvd : cosetOrbitLen J Φ q₀ ∣ j <;> simp [hdvd]

/-- **Lemma 3.3(iii) Finite-Group Double-Average Coset Step (`TeX 1035–1038`):**
For a finite group `K`, subgroup `J ≤ K` of index `n = [K : J]`, character `χ : J →* ℂˣ`, and
unitary matrix representation `ρ : J →* Matrix (Fin m) (Fin m) ℂ`, averaging
`tr(U(k)ᴴ U(k l⁻¹ g l))` over `(k, l) ∈ K × K` yields `n⁻²` times the sum over cosets `l J ∈ K ⧸ J`
with `l⁻¹ g l ∈ J` of `χ(l⁻¹ g l) · tr(ρ(l⁻¹ g l))`. -/
theorem lem_prime_sums_haar_double_avg {K : Type*} [Group K] [Fintype K] {m : ℕ}
    (J : Subgroup K) [Fintype (K ⧸ J)] (χ : J →* ℂˣ) (ρ : J →* Matrix (Fin m) (Fin m) ℂ)
    (hρ_unitary : ∀ k : J, (ρ k)ᴴ * ρ k = 1) (g : K) :
    letI := Classical.decPred (· ∈ J)
    ((Fintype.card K : ℂ)⁻¹) * ((Fintype.card K : ℂ)⁻¹) *
        ∑ k : K, ∑ l : K,
          Matrix.trace ((subgroupMatrixExt J χ ρ k)ᴴ *
            subgroupMatrixExt J χ ρ (k * (l⁻¹ * g * l))) =
      ((J.index : ℂ) ^ 2)⁻¹ *
        ∑ q : K ⧸ J,
          if h : (q.out)⁻¹ * g * q.out ∈ J then
            (χ ⟨(q.out)⁻¹ * g * q.out, h⟩ : ℂ) *
              Matrix.trace (ρ ⟨(q.out)⁻¹ * g * q.out, h⟩)
          else 0 := by
  classical
  have : Fintype J := Fintype.ofFinite J
  have hcard : (Fintype.card K : ℂ) = (J.index : ℂ) * (Fintype.card J : ℂ) := by
    have hnat : J.index * Fintype.card J = Fintype.card K := by
      simpa [Nat.card_eq_fintype_card] using J.index_mul_card
    exact_mod_cast hnat.symm
  have hidx_ne : (J.index : ℂ) ≠ 0 := by exact_mod_cast subgroup_index_ne_zero J
  have hJ_ne : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos (α := J) |>.ne'
  rw [Finset.sum_comm]
  let φ : J → ℂ := fun x => (χ x : ℂ) * Matrix.trace (ρ x)
  have hφ_conj : ∀ h₀ x : J, φ (h₀⁻¹ * x * h₀) = φ x := by
    intro h₀ x
    simp only [φ, map_mul, Units.val_mul]
    have hχ : (χ h₀⁻¹ : ℂ) * (χ x : ℂ) * (χ h₀ : ℂ) = (χ x : ℂ) := by
      rw [mul_right_comm, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        one_mul]
    have htr : Matrix.trace (ρ h₀⁻¹ * ρ x * ρ h₀) = Matrix.trace (ρ x) := by
      rw [Matrix.trace_mul_cycle, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [hχ, htr]
  let F : K → ℂ := fun l => if h : l⁻¹ * g * l ∈ J then φ ⟨l⁻¹ * g * l, h⟩ else 0
  have hinner : ∀ l : K,
      ∑ k : K, Matrix.trace ((subgroupMatrixExt J χ ρ k)ᴴ *
          subgroupMatrixExt J χ ρ (k * (l⁻¹ * g * l))) =
      (Fintype.card J : ℂ) * F l := by
    intro l
    simp only [F]
    set x : K := l⁻¹ * g * l
    by_cases hx : x ∈ J
    · simp only [hx, ↓reduceDIte]
      have hterm : ∀ k : K,
          Matrix.trace ((subgroupMatrixExt J χ ρ k)ᴴ * subgroupMatrixExt J χ ρ (k * x)) =
          if _ : k ∈ J then φ ⟨x, hx⟩ else 0 := by
        intro k
        by_cases hk : k ∈ J
        · have hkx : k * x ∈ J := J.mul_mem hk hx
          simp only [subgroupMatrixExt, hk, hkx, ↓reduceDIte, φ,
            Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul]
          have hsub : (⟨k * x, hkx⟩ : J) = ⟨k, hk⟩ * ⟨x, hx⟩ := rfl
          rw [hsub, map_mul, map_mul,
            show (ρ ⟨k, hk⟩)ᴴ * (ρ ⟨k, hk⟩ * ρ ⟨x, hx⟩) = ρ ⟨x, hx⟩ by
              rw [← mul_assoc, hρ_unitary ⟨k, hk⟩, one_mul]]
          have hχ_mul : (χ ⟨k, hk⟩ * χ ⟨x, hx⟩ : ℂˣ) * star (χ ⟨k, hk⟩ : ℂ) =
              (χ ⟨x, hx⟩ : ℂ) := by
            rw [Units.val_mul, mul_right_comm, star_charUnits_eq_inv]; simp [map_inv]
          rw [← mul_assoc, hχ_mul]
        · simp [subgroupMatrixExt, hk]
      simp_rw [hterm]
      rw [sum_dite_subgroup J (fun _ : J => φ ⟨x, hx⟩), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    · simp only [hx, ↓reduceDIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ J
      · have hkx : k * x ∉ J := fun h => hx (by simpa using J.mul_mem (J.inv_mem hk) h)
        simp [subgroupMatrixExt, hk, hkx]
      · simp [subgroupMatrixExt, hk]
  have hF_inv : ∀ (l : K) (h₀ : J), F (l * (h₀ : K)) = F l := by
    intro l h₀
    simp only [F]
    have hconj : (l * (h₀ : K))⁻¹ * g * (l * (h₀ : K)) = (h₀ : K)⁻¹ * (l⁻¹ * g * l) * (h₀ : K) := by
      group
    rw [hconj]
    by_cases hx : l⁻¹ * g * l ∈ J
    · have hx' : (h₀ : K)⁻¹ * (l⁻¹ * g * l) * (h₀ : K) ∈ J :=
        J.mul_mem (J.mul_mem (J.inv_mem h₀.2) hx) h₀.2
      simp only [hx, hx', ↓reduceDIte]
      exact hφ_conj h₀ ⟨l⁻¹ * g * l, hx⟩
    · have hx' : (h₀ : K)⁻¹ * (l⁻¹ * g * l) * (h₀ : K) ∉ J := fun h =>
        hx (by simpa [mul_assoc] using J.mul_mem (J.mul_mem h₀.2 h) (J.inv_mem h₀.2))
      simp [hx, hx']
  simp_rw [hinner, ← Finset.mul_sum]
  rw [sum_right_subgroup_inv J F hF_inv, nsmul_eq_mul, hcard]
  change ((J.index : ℂ) * (Fintype.card J : ℂ))⁻¹ * ((J.index : ℂ) * (Fintype.card J : ℂ))⁻¹ *
      ((Fintype.card J : ℂ) * ((Fintype.card J : ℂ) * ∑ q : K ⧸ J, F q.out)) =
    ((J.index : ℂ) ^ 2)⁻¹ * ∑ q : K ⧸ J, F q.out
  field_simp [hidx_ne, hJ_ne]

/-- **Lemma 3.3(iii) Orbit-Cycle Trace Step (`TeX 1035–1038`):**
Partitioning `K ⧸ J` into `⟨Φ⟩`-orbits `ω` (places `w ∣ p` of residue degree `f_ω = |ω|` and return
Frobenius `σ_ω = l₀⁻¹ Φ^{f_ω} l₀ ∈ J`), the finite Haar double average equals
`n⁻² ∑_{ω, f_ω ∣ j} f_ω · χ(σ_ω)^{j/f_ω} · tr(ρ(σ_ω^{j/f_ω}))`. -/
theorem lem_prime_sums_orbit_cycle_sum {K : Type*} [Group K] [Fintype K] {m : ℕ}
    (J : Subgroup K) (χ : J →* ℂˣ) (ρ : J →* Matrix (Fin m) (Fin m) ℂ)
    (hρ_unitary : ∀ k : J, (ρ k)ᴴ * ρ k = 1) (Φ : K) (j : ℕ)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K ⧸ J)))] :
    ((Fintype.card K : ℂ)⁻¹) * ((Fintype.card K : ℂ)⁻¹) *
        ∑ k : K, ∑ l : K,
          Matrix.trace ((subgroupMatrixExt J χ ρ k)ᴴ *
            subgroupMatrixExt J χ ρ (k * (l⁻¹ * Φ ^ j * l))) =
      ((J.index : ℂ) ^ 2)⁻¹ *
        ∑ ω : Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K ⧸ J)),
          let q₀ : K ⧸ J := Quotient.out ω
          let fω : ℕ := cosetOrbitLen J Φ q₀
          if fω ∣ j then
            (fω : ℂ) * (χ (cosetReturnFrob J Φ q₀ ^ (j / fω)) : ℂ) *
              Matrix.trace (ρ (cosetReturnFrob J Φ q₀ ^ (j / fω)))
          else 0 := by
  classical
  have : Fintype (K ⧸ J) := Fintype.ofFinite _
  rw [lem_prime_sums_haar_double_avg J χ ρ hρ_unitary (Φ ^ j)]
  congr 1
  let φ : J → ℂ := fun x => (χ x : ℂ) * Matrix.trace (ρ x)
  have hφ_conj : ∀ h₀ x : J, φ (h₀⁻¹ * x * h₀) = φ x := by
    intro h₀ x
    simp only [φ, map_mul, Units.val_mul]
    have hχ : (χ h₀⁻¹ : ℂ) * (χ x : ℂ) * (χ h₀ : ℂ) = (χ x : ℂ) := by
      rw [mul_right_comm, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        one_mul]
    have htr : Matrix.trace (ρ h₀⁻¹ * ρ x * ρ h₀) = Matrix.trace (ρ x) := by
      rw [Matrix.trace_mul_cycle, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [hχ, htr]
  rw [sum_conj_coset_orbits J Φ j φ hφ_conj]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hdvd : cosetOrbitLen J Φ (Quotient.out ω) ∣ j
  · simp [φ, hdvd, nsmul_eq_mul, mul_assoc]
  · simp [hdvd]

/-- **Section 4.3 Conjugation Average of the Elementary Real Idempotent (step toward `Eq. (4.1)`, `TeX 2036–2040`):**
Averaging `e(l⁻¹ Φ^j l)` over `l ∈ K` yields the exact orbit-cycle real sum
`∑_{ω, f_ω ∣ j} f_ω · d · (2 Re γ(σ_ω^{j/f_ω})) · Re(χ(σ_ω^{j/f_ω}))` needed at `TeX 2036–2040`
as the algebraic step toward `Eq. (4.1)` (`B(e) = d r / 2`, `TeX 2033–2035`; the weighted prime
estimate, compact-group identification, and energy limit remain separate). -/
theorem sec4_elem_real_proj_conj_avg {K : Type*} [Group K] [Fintype K]
    (J : Subgroup K) (γ χ : J →* ℂˣ) (d : ℕ) (Φ : K) (j : ℕ)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K ⧸ J)))] :
    ((Fintype.card K : ℝ)⁻¹) * ∑ l : K, elemRealProj J γ χ d (l⁻¹ * Φ ^ j * l) =
      ∑ ω : Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K ⧸ J)),
        let q₀ : K ⧸ J := Quotient.out ω
        let fω : ℕ := cosetOrbitLen J Φ q₀
        if fω ∣ j then
          (fω : ℝ) * (d : ℝ) * (2 * (γ (cosetReturnFrob J Φ q₀ ^ (j / fω)) : ℂ).re) *
            (χ (cosetReturnFrob J Φ q₀ ^ (j / fω)) : ℂ).re
        else 0 := by
  classical
  have : Fintype J := Fintype.ofFinite J
  have : Fintype (K ⧸ J) := Fintype.ofFinite _
  let φ : J → ℝ := fun x => 2 * (d : ℝ) * (γ x : ℂ).re * (χ x : ℂ).re
  have hφ_conj : ∀ h₀ x : J, φ (h₀⁻¹ * x * h₀) = φ x := by
    intro h₀ x
    have hchar : ∀ ψ : J →* ℂˣ, (ψ (h₀⁻¹ * x * h₀) : ℂ) = (ψ x : ℂ) := fun ψ => by
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, mul_right_comm, ← Units.val_mul,
        ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mul]
    simp only [φ, hchar γ, hchar χ]
  let F : K → ℝ := fun l => if h : l⁻¹ * Φ ^ j * l ∈ J then φ ⟨l⁻¹ * Φ ^ j * l, h⟩ else 0
  have hF_inv : ∀ (l : K) (h₀ : J), F (l * (h₀ : K)) = F l := by
    intro l h₀
    simp only [F]
    have hconj : (l * (h₀ : K))⁻¹ * Φ ^ j * (l * (h₀ : K)) =
        (h₀ : K)⁻¹ * (l⁻¹ * Φ ^ j * l) * (h₀ : K) := by group
    rw [hconj]
    by_cases hx : l⁻¹ * Φ ^ j * l ∈ J
    · have hx' : (h₀ : K)⁻¹ * (l⁻¹ * Φ ^ j * l) * (h₀ : K) ∈ J :=
        J.mul_mem (J.mul_mem (J.inv_mem h₀.2) hx) h₀.2
      simp only [hx, hx', ↓reduceDIte]
      exact hφ_conj h₀ ⟨l⁻¹ * Φ ^ j * l, hx⟩
    · have hx' : (h₀ : K)⁻¹ * (l⁻¹ * Φ ^ j * l) * (h₀ : K) ∉ J := fun h =>
        hx (by simpa [mul_assoc] using J.mul_mem (J.mul_mem h₀.2 h) (J.inv_mem h₀.2))
      simp [hx, hx']
  have hfactor : ∑ l : K, elemRealProj J γ χ d (l⁻¹ * Φ ^ j * l) = (J.index : ℝ) * ∑ l : K, F l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [elemRealProj, scaledExt, F, φ]
    split_ifs <;> ring
  have hcard : (Fintype.card K : ℝ) = (J.index : ℝ) * (Fintype.card J : ℝ) := by
    have hnat : J.index * Fintype.card J = Fintype.card K := by
      simpa [Nat.card_eq_fintype_card] using J.index_mul_card
    exact_mod_cast hnat.symm
  have hidx_ne : (J.index : ℝ) ≠ 0 := by exact_mod_cast subgroup_index_ne_zero J
  have hJ_ne : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos (α := J) |>.ne'
  have hlhs : ((Fintype.card K : ℝ)⁻¹) * ∑ l : K, elemRealProj J γ χ d (l⁻¹ * Φ ^ j * l) =
      ∑ q : K ⧸ J, F q.out := by
    rw [hfactor, sum_right_subgroup_inv J F hF_inv, nsmul_eq_mul, hcard]
    field_simp [hidx_ne, hJ_ne]
  rw [hlhs]
  change (∑ q : K ⧸ J, if h : (q.out)⁻¹ * Φ ^ j * q.out ∈ J then φ ⟨(q.out)⁻¹ * Φ ^ j * q.out, h⟩ else 0) = _
  rw [sum_conj_coset_orbits J Φ j φ hφ_conj]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hdvd : cosetOrbitLen J Φ (Quotient.out ω) ∣ j
  · simp only [hdvd, ↓reduceIte, nsmul_eq_mul, φ]
    ring
  · simp [hdvd]

end BSDArtinCMRM.Proofs
