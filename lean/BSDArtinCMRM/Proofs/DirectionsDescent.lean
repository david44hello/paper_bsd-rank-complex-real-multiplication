-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators ComplexConjugate

/-- **Lemma 4.5 (Averaged Expectation)** (`sc:probe-lemma`): conjugacy-averaged unitary
covariance identity. -/
theorem lem_probe_averaged_expectation_proof
    {S ι : Type*} [Ring S] [StarRing S] [Algebra ℝ S] [StarModule ℝ S]
    [Fintype ι] [Nonempty ι] (u : ι → S) (α : ℝ) (hα : α ^ 2 ≤ 1)
    (hunit : ∀ i, u i * star (u i) = 1)
    (havg : ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, u i = α • (1 : S))
    (x₁ x₂ : S) :
    ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, (x₁ + x₂ * u i) * star (x₁ + x₂ * u i) =
      (x₁ + α • x₂) * star (x₁ + α • x₂) +
      (Real.sqrt (1 - α ^ 2) • x₂) * star (Real.sqrt (1 - α ^ 2) • x₂) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg_star : ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, star (u i) = α • (1 : S) := by
    have h := congrArg star havg
    simpa [star_smul, star_sum, star_one] using h
  have hexpand : ∀ i : ι,
      (x₁ + x₂ * u i) * star (x₁ + x₂ * u i) =
        x₁ * star x₁ + x₁ * star (u i) * star x₂ + x₂ * u i * star x₁ + x₂ * star x₂ := by
    intro i
    simp only [star_add, star_mul, mul_add, add_mul]
    have hu : x₂ * u i * (star (u i) * star x₂) = x₂ * star x₂ := by
      calc x₂ * u i * (star (u i) * star x₂)
          = x₂ * (u i * star (u i)) * star x₂ := by simp [mul_assoc]
        _ = x₂ * 1 * star x₂ := by rw [hunit i]
        _ = x₂ * star x₂ := by simp
    rw [hu]
    simp only [mul_assoc]
    abel
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [smul_add]
  have h1 : ((Fintype.card ι : ℝ)⁻¹) • ∑ _i : ι, (x₁ * star x₁) = x₁ * star x₁ := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  have h4 : ((Fintype.card ι : ℝ)⁻¹) • ∑ _i : ι, (x₂ * star x₂) = x₂ * star x₂ := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  have h2 : ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, (x₁ * star (u i) * star x₂) =
      α • (x₁ * star x₂) := by
    calc ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, (x₁ * star (u i) * star x₂)
        = ((Fintype.card ι : ℝ)⁻¹) • (x₁ * (∑ i : ι, star (u i)) * star x₂) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = x₁ * (((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, star (u i)) * star x₂ := by
          simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      _ = x₁ * (α • (1 : S)) * star x₂ := by rw [havg_star]
      _ = α • (x₁ * star x₂) := by
          simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have h3 : ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, (x₂ * u i * star x₁) =
      α • (x₂ * star x₁) := by
    calc ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, (x₂ * u i * star x₁)
        = ((Fintype.card ι : ℝ)⁻¹) • (x₂ * (∑ i : ι, u i) * star x₁) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = x₂ * (((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, u i) * star x₁ := by
          simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      _ = x₂ * (α • (1 : S)) * star x₁ := by rw [havg]
      _ = α • (x₂ * star x₁) := by
          simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [h1, h2, h3, h4]
  have hsq : Real.sqrt (1 - α ^ 2) * Real.sqrt (1 - α ^ 2) = 1 - α ^ 2 :=
    Real.mul_self_sqrt (by linarith)
  simp only [star_add, star_smul, star_trivial, mul_add, add_mul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul, hsq]
  have hcoef : (α * α) • (x₂ * star x₂) + (1 - α ^ 2) • (x₂ * star x₂) = x₂ * star x₂ := by
    rw [← add_smul]
    have : α * α + (1 - α ^ 2) = 1 := by ring
    rw [this, one_smul]
  conv_lhs => rw [← hcoef]
  abel

/-- **Section 4.5** (`sc:count`, Direction count, eigenspace splitting, and Gram identity (4.6)). -/
theorem sec4_direction_count_and_gram_proof
    {ι : Type*} [Fintype ι] (dimW b τe : ι → ℝ) (d r : ℝ)
    (hdim : ∀ s, 4 * b s ≤ dimW s) (hτ : ∀ s, 0 ≤ τe s)
    (hsum : ∑ s, b s * τe s = (d / 2) * r)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (L_i L_j I_op : W →ₗ[ℝ] W)
    (hLi : L_i ∘ₗ L_i = -LinearMap.id) (hLj : L_j ∘ₗ L_j = -LinearMap.id)
    (hI : I_op ∘ₗ I_op = -LinearMap.id)
    (hLiI : L_i ∘ₗ I_op = I_op ∘ₗ L_i)
    (hLjI : L_j ∘ₗ I_op = I_op ∘ₗ L_j)
    (hLjLi : L_j ∘ₗ L_i = -(L_i ∘ₗ L_j))
    {H : Type*} [Group H] (χ : H →* ℂˣ) (hunit : ∀ a, ‖(χ a : ℂ)‖ = 1)
    {m : ℕ} (a b_elem : H) (i j : Fin m) :
    2 * d * r ≤ ∑ s, dimW s * τe s ∧
    2 * Module.finrank ℝ (LinearMap.ker (-(L_i ∘ₗ I_op) - LinearMap.id)) =
      Module.finrank ℝ W ∧
    (((if i = j then (1 : ℂ) else 0) *
        ((χ a : ℂ)⁻¹ * star ((χ b_elem : ℂ)⁻¹))).re =
      if i = j then (χ (a⁻¹ * b_elem) : ℂ).re else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (i): compressed-trace dimension count
    have h1 : 2 * d * r = ∑ s, (4 * b s) * τe s := by
      calc 2 * d * r = 4 * ((d / 2) * r) := by ring
        _ = 4 * ∑ s, b s * τe s := by rw [hsum]
        _ = ∑ s, 4 * (b s * τe s) := by rw [Finset.mul_sum]
        _ = ∑ s, (4 * b s) * τe s := by congr 1; ext s; ring
    rw [h1]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hdim s) (hτ s)
  · -- Part (ii): ±1 eigenspace decomposition of T = -(L_i ∘ I_op) exchanged by L_j
    let T : W →ₗ[ℝ] W := -(L_i ∘ₗ I_op)
    have hT_sq : ∀ w : W, T (T w) = w := by
      intro w
      have hcomp : T ∘ₗ T = LinearMap.id := by
        calc T ∘ₗ T
            = (L_i ∘ₗ I_op) ∘ₗ (L_i ∘ₗ I_op) := by
              simp [T, LinearMap.comp_neg]
          _ = L_i ∘ₗ (I_op ∘ₗ L_i) ∘ₗ I_op := by simp [LinearMap.comp_assoc]
          _ = L_i ∘ₗ (L_i ∘ₗ I_op) ∘ₗ I_op := by rw [← hLiI]
          _ = (L_i ∘ₗ L_i) ∘ₗ (I_op ∘ₗ I_op) := by simp [LinearMap.comp_assoc]
          _ = (-LinearMap.id) ∘ₗ (-LinearMap.id) := by rw [hLi, hI]
          _ = LinearMap.id := by simp [LinearMap.comp_neg]
      exact LinearMap.congr_fun hcomp w
    have hLjT : ∀ w : W, L_j (T w) = -T (L_j w) := by
      intro w
      have hcomp : L_j ∘ₗ T = -(T ∘ₗ L_j) := by
        calc L_j ∘ₗ T
            = -(L_j ∘ₗ (L_i ∘ₗ I_op)) := by simp [T, LinearMap.comp_neg]
          _ = -((L_j ∘ₗ L_i) ∘ₗ I_op) := by simp [LinearMap.comp_assoc]
          _ = -((-(L_i ∘ₗ L_j)) ∘ₗ I_op) := by rw [hLjLi]
          _ = L_i ∘ₗ (L_j ∘ₗ I_op) := by simp [LinearMap.neg_comp, LinearMap.comp_assoc]
          _ = L_i ∘ₗ (I_op ∘ₗ L_j) := by rw [hLjI]
          _ = -(T ∘ₗ L_j) := by simp [T, LinearMap.neg_comp, LinearMap.comp_assoc]
      exact LinearMap.congr_fun hcomp w
    have hLj_sq : ∀ w : W, L_j (L_j w) = -w := fun w => LinearMap.congr_fun hLj w
    let Ep : Submodule ℝ W := LinearMap.ker (T - LinearMap.id)
    let Em : Submodule ℝ W := LinearMap.ker (T + LinearMap.id)
    have hcompl : IsCompl Ep Em := by
      rw [isCompl_iff]
      constructor
      · rw [disjoint_iff, Submodule.eq_bot_iff]
        intro w hw
        have hp : T w = w := sub_eq_zero.mp hw.1
        have hm : T w = -w := eq_neg_of_add_eq_zero_left hw.2
        have h2 : (2 : ℝ) • w = 0 := by
          have : w + w = 0 := by
            calc w + w = T w + w := by rw [hp]
              _ = -w + w := by rw [hm]
              _ = 0 := neg_add_cancel w
          simpa [two_smul] using this
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      · rw [codisjoint_iff, eq_top_iff]
        intro w _
        let wp : W := (2 : ℝ)⁻¹ • (w + T w)
        let wm : W := (2 : ℝ)⁻¹ • (w - T w)
        have hwp : wp ∈ Ep := by
          show (T - LinearMap.id : W →ₗ[ℝ] W) wp = 0
          simp only [wp, map_smul, map_add, LinearMap.sub_apply, LinearMap.id_apply, hT_sq]
          have : T w - w + (w - T w) = 0 := by abel
          rw [this, smul_zero]
        have hwm : wm ∈ Em := by
          show (T + LinearMap.id : W →ₗ[ℝ] W) wm = 0
          simp only [wm, map_smul, map_sub, LinearMap.add_apply, LinearMap.id_apply, hT_sq]
          have : T w + w - (w + T w) = 0 := by abel
          rw [this, smul_zero]
        have hsumw : wp + wm = w := by
          simp only [wp, wm, ← smul_add]
          have : (w + T w) + (w - T w) = (2 : ℝ) • w := by
            rw [two_smul]; abel
          rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
        rw [← hsumw]
        exact Submodule.add_mem_sup hwp hwm
    have heq_dim : Module.finrank ℝ Ep = Module.finrank ℝ Em := by
      refine LinearEquiv.finrank_eq
        { toFun := fun ⟨w, hw⟩ => ⟨L_j w, by
            have hTw : T w = w := sub_eq_zero.mp hw
            show (T + LinearMap.id : W →ₗ[ℝ] W) (L_j w) = 0
            simp only [LinearMap.add_apply, LinearMap.id_apply]
            have h2 : T (L_j w) = -L_j w := by
              have h := hLjT w
              rw [hTw] at h
              exact neg_eq_iff_eq_neg.mp h.symm
            rw [h2, neg_add_cancel]⟩
          invFun := fun ⟨w, hw⟩ => ⟨-L_j w, by
            have hTw : T w = -w := eq_neg_of_add_eq_zero_left hw
            show (T - LinearMap.id : W →ₗ[ℝ] W) (-L_j w) = 0
            simp only [LinearMap.sub_apply, LinearMap.id_apply, map_neg]
            have h1 : L_j (T w) = -L_j w := by rw [hTw, map_neg]
            have h2 : -T (L_j w) = -L_j w := by rw [← hLjT, h1]
            have h3 : T (L_j w) = L_j w := neg_injective h2
            rw [h3]; abel⟩
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp
          left_inv := fun ⟨w, _⟩ => by ext; simp [hLj_sq]
          right_inv := fun ⟨w, _⟩ => by ext; simp [hLj_sq] }
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    change 2 * Module.finrank ℝ Ep = Module.finrank ℝ W
    omega
  · -- Part (iii): Hermitian Gram scalar identity (4.6) using unit norm `hunit`
    by_cases hij : i = j
    · subst hij
      have hstar_inv : star ((χ b_elem : ℂ)⁻¹) = (χ b_elem : ℂ) := by
        have hmul : (χ b_elem : ℂ) * star (χ b_elem : ℂ) = 1 := by
          rw [show star (χ b_elem : ℂ) = starRingEnd ℂ (χ b_elem : ℂ) from rfl, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, hunit b_elem]
          norm_num
        have hstar : star (χ b_elem : ℂ) = (χ b_elem : ℂ)⁻¹ := by
          have hne : (χ b_elem : ℂ) ≠ 0 := Units.ne_zero _
          exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hmul)
        rw [star_inv₀, hstar, inv_inv]
      simp only [↓reduceIte, one_mul, hstar_inv, map_mul, map_inv, Units.val_mul,
        Units.val_inv_eq_inv_val]
    · simp [hij]

/-- **Proposition 5.4 (Stage-Multiplier Exponential Bound)** (`sc:width`, Eq. (5.2)). -/
theorem prop_width_cost_telescoping_proof
    (g d : ℕ) (hg : 1 ≤ g) (hd : g ≤ d)
    (A' B' : Fin g → ℝ)
    (hA0 : ∀ i, 0 ≤ A' i) (hB0 : ∀ i, 0 ≤ B' i)
    (hA : ∀ i, A' i ≤ (1 + 1 / (2 * (d : ℝ))) ^ d)
    (hB : ∀ i, B' i ≤ (1 + 2 / (d : ℝ)) ^ (2 * g * d))
    {T : Type*} [Fintype T] (C₀ : T → ℝ) (hC₀ : ∀ t, 0 ≤ C₀ t)
    (C_final η_ret ρ_plus : ℝ)
    (hC_final : C_final ≤ (∏ i : Fin g, A' i * B' i) * (∑ t : T, C₀ t) + η_ret * ρ_plus) :
    (∏ i : Fin g, A' i * B' i) ≤ Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) ∧
    C_final ≤ Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T, C₀ t) + η_ret * ρ_plus := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hg)) hd)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hterm : ∀ i : Fin g, A' i * B' i ≤ Real.exp (1 / 2 + 4 * (g : ℝ)) := by
    intro i
    have hA_exp : A' i ≤ Real.exp (1 / 2) := by
      have h1 : 1 + 1 / (2 * (d : ℝ)) ≤ Real.exp (1 / (2 * (d : ℝ))) := by
        linarith [Real.add_one_le_exp (1 / (2 * (d : ℝ)))]
      have h2 : 0 ≤ 1 + 1 / (2 * (d : ℝ)) := by positivity
      calc A' i ≤ (1 + 1 / (2 * (d : ℝ))) ^ d := hA i
        _ ≤ (Real.exp (1 / (2 * (d : ℝ)))) ^ d := pow_le_pow_left₀ h2 h1 d
        _ = Real.exp ((d : ℝ) * (1 / (2 * (d : ℝ)))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (1 / 2) := by congr 1; field_simp [hd_ne]
    have hB_exp : B' i ≤ Real.exp (4 * (g : ℝ)) := by
      have h1 : 1 + 2 / (d : ℝ) ≤ Real.exp (2 / (d : ℝ)) := by
        linarith [Real.add_one_le_exp (2 / (d : ℝ))]
      have h2 : 0 ≤ 1 + 2 / (d : ℝ) := by positivity
      calc B' i ≤ (1 + 2 / (d : ℝ)) ^ (2 * g * d) := hB i
        _ ≤ (Real.exp (2 / (d : ℝ))) ^ (2 * g * d) := pow_le_pow_left₀ h2 h1 (2 * g * d)
        _ = Real.exp (((2 * g * d : ℕ) : ℝ) * (2 / (d : ℝ))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (4 * (g : ℝ)) := by
          congr 1; push_cast; field_simp [hd_ne]; ring
    calc A' i * B' i ≤ Real.exp (1 / 2) * Real.exp (4 * (g : ℝ)) :=
          mul_le_mul hA_exp hB_exp (hB0 i) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (1 / 2 + 4 * (g : ℝ)) := (Real.exp_add _ _).symm
  have hprod_aux : ∀ (s : Finset (Fin g)),
      ∏ i ∈ s, A' i * B' i ≤ ∏ _i ∈ s, Real.exp (1 / 2 + 4 * (g : ℝ)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have h0 : 0 ≤ ∏ i ∈ s, A' i * B' i :=
        Finset.prod_nonneg fun i _ => mul_nonneg (hA0 i) (hB0 i)
      exact mul_le_mul (hterm a) ih h0 (le_of_lt (Real.exp_pos _))
  have hprod : ∏ i : Fin g, A' i * B' i ≤ Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) := by
    calc ∏ i : Fin g, A' i * B' i
        ≤ ∏ _i : Fin g, Real.exp (1 / 2 + 4 * (g : ℝ)) := hprod_aux Finset.univ
      _ = (Real.exp (1 / 2 + 4 * (g : ℝ))) ^ g := by simp
      _ = Real.exp ((g : ℝ) * (1 / 2 + 4 * (g : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) := by congr 1; ring
  have hsum_nonneg : 0 ≤ ∑ t : T, C₀ t := Finset.sum_nonneg fun t _ => hC₀ t
  refine ⟨hprod, ?_⟩
  linarith [mul_le_mul_of_nonneg_right hprod hsum_nonneg]

/-- **Proposition 6.4 (Asymptotic Degree-One Substep & Weighted Kernel Triviality)**
(`prop:rm-lower-bound`, TeX L3832 & Eq. (6.6)). -/
theorem prop_lower_bound_field_and_relation_proof
    (d : ℕ) (hd1 : 1 ≤ d)
    (π_P π_Pa : ℝ → ℝ) (C : ℝ)
    (hπ_top : Filter.Tendsto π_P Filter.atTop Filter.atTop)
    (hratio : Filter.Tendsto (fun x => π_Pa x / π_P x) Filter.atTop (nhds 1))
    (hineq : ∀ᶠ x in Filter.atTop, (98 / 100 : ℝ) * (d : ℝ) * π_P x ≤ π_Pa x + C)
    {r : ℕ} (c : Fin r → ℝ) (M : ℝ) (hc : ∀ i, M < (c i) ^ 2)
    (w : Fin r → ℝ)
    (hrel : ∑ i : Fin r, (c i) ^ 2 * (w i) ^ 2 ≤ M * ∑ i : Fin r, (w i) ^ 2) :
    d = 1 ∧ w = 0 := by
  constructor
  · have hC_zero : Filter.Tendsto (fun x => C / π_P x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hπ_top
    have hrhs : Filter.Tendsto (fun x => π_Pa x / π_P x + C / π_P x) Filter.atTop (nhds 1) := by
      simpa using hratio.add hC_zero
    have hpos : ∀ᶠ x in Filter.atTop, 0 < π_P x :=
      hπ_top.eventually (Filter.eventually_gt_atTop 0)
    have hle_ev : ∀ᶠ x in Filter.atTop,
        (98 / 100 : ℝ) * (d : ℝ) ≤ π_Pa x / π_P x + C / π_P x := by
      filter_upwards [hineq, hpos] with x hix hpx
      have hdiv := div_le_div_of_nonneg_right hix (le_of_lt hpx)
      have hlhs : (98 / 100 : ℝ) * (d : ℝ) * π_P x / π_P x = (98 / 100 : ℝ) * (d : ℝ) := by
        field_simp [ne_of_gt hpx]
      rw [hlhs, add_div] at hdiv
      exact hdiv
    have hd_bound : (98 / 100 : ℝ) * (d : ℝ) ≤ 1 :=
      ge_of_tendsto hrhs hle_ev
    by_contra hne
    have hd2_nat : 2 ≤ d := by omega
    have hd2_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2_nat
    linarith
  · have hdiff_le : ∑ i : Fin r, ((c i) ^ 2 - M) * (w i) ^ 2 ≤ 0 := by
      calc ∑ i : Fin r, ((c i) ^ 2 - M) * (w i) ^ 2
          = (∑ i : Fin r, (c i) ^ 2 * (w i) ^ 2) - M * ∑ i : Fin r, (w i) ^ 2 := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            congr 1; ext i; ring
        _ ≤ 0 := sub_nonpos.mpr hrel
    have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin r)),
        0 ≤ ((c i) ^ 2 - M) * (w i) ^ 2 := fun i _ =>
      mul_nonneg (le_of_lt (sub_pos.mpr (hc i))) (sq_nonneg (w i))
    have hdiff_eq : ∑ i : Fin r, ((c i) ^ 2 - M) * (w i) ^ 2 = 0 :=
      le_antisymm hdiff_le (Finset.sum_nonneg hterm_nonneg)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff_eq
    ext i
    have hi := hzero i (Finset.mem_univ i)
    have hpos : (c i) ^ 2 - M ≠ 0 := ne_of_gt (sub_pos.mpr (hc i))
    have hsq : (w i) ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left hpos
    exact sq_eq_zero_iff.mp hsq

end BSDArtinCMRM
