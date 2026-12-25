-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.Blocks345Defs
public import BSDArtinCMRM.Proofs.AlgebraicReductionsB
public import BSDArtinCMRM.Proofs.AnalyticContinuationCore
public import BSDArtinCMRM.Proofs.OrderOneGrowth

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM Filter Topology

/-! ### Block 3 Full Closure (`VirtualQuotientAndStrip.lean`, `TeX 947–971`)

Proves Phragmén–Lindelöf strip bounds, virtual-quotient global order `≤ 1`, and `L`-function completion:
1. **`phragmen_lindelof_vertical_strip_cosine`:**
   Uses Mathlib's `PhragmenLindelof.vertical_strip` with a zero-free cosine-power multiplier
   `cos (α * (u - (a + b)/2)) ^ k` (`α = π / (2 * (b - a))`) to **PROVE** (never assume!) the
   interior strip bound `‖C u‖ ≤ M' * exp (A' * |u.im|)` and genuine `HasOrderAtMostOneOn C`
   on `{u | a ≤ u.re ≤ b}` from arbitrary finite-order growth in `a < u.re < b` and boundary
   exponential-linear bounds on `u.re = a` and `u.re = b`.
2. **`prop31_global_order_at_most_one` (`TeX 961`):**
   Splits `Set.univ` into the exact three paper regions `u.re ≥ 3/2`, `u.re ≤ -1/2`, and
   `-1/2 ≤ u.re ≤ 3/2` (compatible with Stirling's `x log x` gamma-factor growth on `u.re ≥ 3/2`
   via `hasOrderAtMostOneOn_of_xlogx`!), deducing global `HasOrderAtMostOneOn C Set.univ`.
3. **`prop31_virtual_quotient_entire_order_one` (`TeX 947–961`):**
   Wires `AnalyticContinuationCore.prop_rm_completion_removable_extension` +
   `prop31_global_order_at_most_one` on the virtual quotient `B(u) = L_S(u) / ζ_S(u)^e`,
   `C(u) = Λ_M(u) / Λ_F(u)^e` (handling BOTH `e = 0` and general `e ≥ 1` with explicit
   cancellation off `Re u = 1/2` before removable critical-line filling!), producing the filled-in
   entire order-`≤ 1` completion `C_ext` with all zeros on `Re u = 1/2` and global FE.
4. **`lFun_entire_and_nonzero_germ_of_completed` (Lemma 3.2(i), `TeX 967–971`):**
   From any filled-in entire completed `L`-function `Λ` (`∀ s, s.re ≠ 1 → Λ s ≠ 0`) with
   `Λ s = A_cond^{s/2} * Γ_ℂ(s)^n * L s` on `Re s > 0`, constructs `L_ext` using Mathlib's
   `Complex.Gammaℂ` and `Complex.differentiable_Gammaℂ_inv`, proving:
   - `AnalyticOnNhd ℂ L_ext Set.univ` (entire!),
   - `analyticOrderAt L_ext 1 ≠ ⊤` (non-zero germ at `s = 1`!),
   - `analyticOrderAt L_ext 1 = analyticOrderAt Λ 1` and `analyticOrderNatAt L_ext 1 = analyticOrderNatAt Λ 1`,
   ready to plug directly into `SelfAdjointRMSystem` / `PotentiallyCMSystem`!
-/

/-! ### Part 1: Phragmén–Lindelöf Vertical-Strip Cosine-Multiplier Theorem (`TeX 961`) -/

private lemma finite_order_le_double_exp_on_strip
    {a b ρ K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℂ, a ≤ u.re → u.re ≤ b →
      K * (1 + ‖u‖) ^ ρ ≤ B * Real.exp (c * |u.im|) := by
  set M : ℝ := max |a| |b|
  have hM : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  set n : ℕ := Nat.ceil (max 0 ρ)
  have hρ_le : ρ ≤ (n : ℝ) := (le_max_right 0 ρ).trans (Nat.le_ceil _)
  set d : ℝ := c / ((n : ℝ) + 1)
  have hd : 0 < d := div_pos hc (by positivity)
  set L : ℝ := max (1 + M) (1 / d)
  have hL : 0 ≤ L := le_trans (by linarith) (le_max_left _ _)
  refine ⟨K * L ^ n, mul_nonneg hK (pow_nonneg hL n), fun u hua hub => ?_⟩
  have hre : |u.re| ≤ M := by
    rw [abs_le]
    constructor
    · calc -M ≤ -|a| := neg_le_neg (le_max_left _ _)
        _ ≤ a := neg_abs_le a
        _ ≤ u.re := hua
    · calc u.re ≤ b := hub
        _ ≤ |b| := le_abs_self b
        _ ≤ M := le_max_right _ _
  have hnorm : ‖u‖ ≤ M + |u.im| := by
    have h1 : ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
    linarith
  have ht1 : (1 : ℝ) ≤ 1 + ‖u‖ := by linarith [norm_nonneg u]
  have hrpow_le : (1 + ‖u‖) ^ ρ ≤ (1 + M + |u.im|) ^ n := by
    calc (1 + ‖u‖) ^ ρ ≤ (1 + ‖u‖) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hρ_le
      _ = (1 + ‖u‖) ^ n := Real.rpow_natCast (1 + ‖u‖) n
      _ ≤ (1 + M + |u.im|) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
  have hlin : 1 + M + |u.im| ≤ L * (1 + d * |u.im|) := by
    have h1 : 1 + M ≤ L := le_max_left _ _
    have h2 : |u.im| ≤ L * (d * |u.im|) := by
      have hinv : 1 / d ≤ L := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hinv (mul_nonneg hd.le (abs_nonneg u.im))
      have heq : (1 / d) * (d * |u.im|) = |u.im| := by field_simp [hd.ne']
      linarith
    linarith
  have hexp_pow : (1 + d * |u.im|) ^ n ≤ Real.exp (c * |u.im|) := by
    have hstep : 1 + d * |u.im| ≤ Real.exp (d * |u.im|) := by
      linarith [Real.add_one_le_exp (d * |u.im|)]
    calc (1 + d * |u.im|) ^ n
        ≤ (Real.exp (d * |u.im|)) ^ n := pow_le_pow_left₀ (by positivity) hstep n
      _ = Real.exp ((n : ℝ) * (d * |u.im|)) := (Real.exp_nat_mul (d * |u.im|) n).symm
      _ ≤ Real.exp (c * |u.im|) := by
          apply Real.exp_le_exp.mpr
          rw [← mul_assoc]
          have hnd : (n : ℝ) * d ≤ c := by
            dsimp only [d]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          exact mul_le_mul_of_nonneg_right hnd (abs_nonneg u.im)
  have hpow_tot : (1 + M + |u.im|) ^ n ≤ L ^ n * Real.exp (c * |u.im|) := by
    calc (1 + M + |u.im|) ^ n
        ≤ (L * (1 + d * |u.im|)) ^ n := pow_le_pow_left₀ (by linarith [abs_nonneg u.im]) hlin n
      _ = L ^ n * (1 + d * |u.im|) ^ n := mul_pow L (1 + d * |u.im|) n
      _ ≤ L ^ n * Real.exp (c * |u.im|) := mul_le_mul_of_nonneg_left hexp_pow (pow_nonneg hL n)
  calc K * (1 + ‖u‖) ^ ρ
      ≤ K * (1 + M + |u.im|) ^ n := mul_le_mul_of_nonneg_left hrpow_le hK
    _ ≤ K * (L ^ n * Real.exp (c * |u.im|)) := mul_le_mul_of_nonneg_left hpow_tot hK
    _ = (K * L ^ n) * Real.exp (c * |u.im|) := by ring

private lemma cos_shifted_strip_bounds
    {a b : ℝ} (hab : a < b) (u : ℂ) (hua : a ≤ u.re) (hub : u.re ≤ b) :
    let α : ℝ := Real.pi / (2 * (b - a))
    let m : ℝ := (a + b) / 2
    let z : ℂ := (α : ℂ) * (u - (m : ℂ))
    0 < α ∧
    0 < Real.cos (Real.pi / 4) ∧
    Real.cos (Real.pi / 4) ≤ ‖Complex.cos z‖ ∧
    Real.cos (Real.pi / 4) * (Real.exp (α * |u.im|) / 2) ≤ ‖Complex.cos z‖ ∧
    ‖Complex.cos z‖ ≤ Real.exp (α * |u.im|) := by
  intro α m z
  have hba : 0 < b - a := sub_pos.mpr hab
  have hα : 0 < α := div_pos Real.pi_pos (by linarith)
  have hδ_eq : α * ((b - a) / 2) = Real.pi / 4 := by
    dsimp only [α]; field_simp [hba.ne']; ring
  have hδ0 : 0 ≤ Real.pi / 4 := by linarith [Real.pi_pos]
  have hδlt : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hz_eq : z = ((α * (u.re - m) : ℝ) : ℂ) + ((α * u.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z]
  have hx : |α * (u.re - m)| ≤ Real.pi / 4 := by
    rw [abs_mul, abs_of_pos hα, ← hδ_eq]
    apply mul_le_mul_of_nonneg_left _ hα.le
    rw [abs_le]; dsimp only [m]; constructor <;> linarith
  have hb := complex_cos_strip_bounds hδ0 hδlt hx (y := α * u.im)
  rw [← hz_eq] at hb
  have habs_im : |α * u.im| = α * |u.im| := by rw [abs_mul, abs_of_pos hα]
  have hcosh_ge1 : (1 : ℝ) ≤ Real.cosh (α * u.im) := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (α * u.im), Real.cosh_pos (α * u.im),
      sq_nonneg (Real.sinh (α * u.im))]
  have hcosh_ge_exp : Real.exp (α * |u.im|) / 2 ≤ Real.cosh (α * u.im) := by
    rw [Real.cosh_eq, ← habs_im]
    rcases le_total 0 (α * u.im) with hnn | hnp
    · rw [abs_of_nonneg hnn]; linarith [Real.exp_pos (-(α * u.im))]
    · rw [abs_of_nonpos hnp]; linarith [Real.exp_pos (α * u.im)]
  refine ⟨hα, hb.1, ?_, ?_, ?_⟩
  · calc Real.cos (Real.pi / 4) = Real.cos (Real.pi / 4) * 1 := (mul_one _).symm
      _ ≤ Real.cos (Real.pi / 4) * Real.cosh (α * u.im) :=
          mul_le_mul_of_nonneg_left hcosh_ge1 hb.1.le
      _ ≤ ‖Complex.cos z‖ := hb.2.1
  · exact (mul_le_mul_of_nonneg_left hcosh_ge_exp hb.1.le).trans hb.2.1
  · rw [← habs_im]; exact hb.2.2.1.trans hb.2.2.2

/-- **Phragmén–Lindelöf Vertical-Strip Cosine-Multiplier Theorem (`TeX 961`):**
From arbitrary finite-order growth in `a < u.re < b` and exponential-linear boundary bounds on
`u.re = a` and `u.re = b`, **PROVES** via `PhragmenLindelof.vertical_strip` BOTH the interior
strip bound `‖C u‖ ≤ M' * exp (A' * |u.im|)` AND `HasOrderAtMostOneOn C {u | a ≤ u.re ≤ b}`. -/
theorem phragmen_lindelof_vertical_strip_cosine
    (C : ℂ → ℂ) {a b ρ K M A : ℝ} (hab : a < b) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hdiff : DiffContOnCl ℂ C (Complex.re ⁻¹' Set.Ioo a b))
    (hfinite : ∀ u : ℂ, a < u.re → u.re < b → ‖C u‖ ≤ Real.exp (K * (1 + ‖u‖) ^ ρ))
    (hbd_a : ∀ u : ℂ, u.re = a → ‖C u‖ ≤ M * Real.exp (A * |u.im|))
    (hbd_b : ∀ u : ℂ, u.re = b → ‖C u‖ ≤ M * Real.exp (A * |u.im|)) :
    (∃ M' A' : ℝ, 0 ≤ M' ∧ 0 ≤ A' ∧
      ∀ u : ℂ, a ≤ u.re → u.re ≤ b → ‖C u‖ ≤ M' * Real.exp (A' * |u.im|)) ∧
    HasOrderAtMostOneOn C {u : ℂ | a ≤ u.re ∧ u.re ≤ b} := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set α : ℝ := Real.pi / (2 * (b - a))
  have hα : 0 < α := div_pos Real.pi_pos (by linarith)
  set m : ℝ := (a + b) / 2
  set k : ℕ := Nat.ceil (A / α)
  have hAk : A ≤ (k : ℝ) * α := (div_le_iff₀ hα).mp (Nat.le_ceil (A / α))
  let h : ℂ → ℂ := fun u => (Complex.cos ((α : ℂ) * (u - (m : ℂ)))) ^ k
  let g : ℂ → ℂ := fun u => C u / h u
  have hcl_sub : closure (Complex.re ⁻¹' Set.Ioo a b) ⊆ Complex.re ⁻¹' Set.Icc a b :=
    closure_minimal (fun _ hu => Set.Ioo_subset_Icc_self hu)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hh_ne : ∀ u : ℂ, a ≤ u.re → u.re ≤ b → h u ≠ 0 := fun u hua hub => by
    have hb := cos_shifted_strip_bounds hab u hua hub
    exact pow_ne_zero k (norm_pos_iff.mp (lt_of_lt_of_le hb.2.1 hb.2.2.1))
  have hh_diff : Differentiable ℂ h := by fun_prop
  have hg_diff : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo a b) :=
    ⟨fun u hu => (hdiff.differentiableOn u hu).div (hh_diff u).differentiableWithinAt
        (hh_ne u hu.1.le hu.2.le),
     fun u hu =>
       have hmem := hcl_sub hu
       (hdiff.continuousOn u hu).div (hh_diff.continuous.continuousOn u hu)
         (hh_ne u hmem.1 hmem.2)⟩
  have hc_lt : α < Real.pi / (b - a) := by
    dsimp only [α]; rw [div_lt_div_iff₀ (by linarith) hba]; nlinarith [Real.pi_pos]
  obtain ⟨B, _, hB_le⟩ := finite_order_le_double_exp_on_strip (a := a) (b := b) (ρ := ρ) hK hα
  have hcos_pos : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hg_O : g =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo a b)]
      fun u => Real.exp (B * Real.exp (α * |u.im|)) := by
    refine Asymptotics.IsBigO.of_bound ((Real.cos (Real.pi / 4))⁻¹ ^ k) ?_
    filter_upwards [Filter.mem_inf_of_right (mem_principal_self (Complex.re ⁻¹' Set.Ioo a b))] with u hu
    have hb := cos_shifted_strip_bounds hab u hu.1.le hu.2.le
    have hh_low : (Real.cos (Real.pi / 4)) ^ k ≤ ‖h u‖ := by
      dsimp only [h]; rw [norm_pow]; exact pow_le_pow_left₀ hcos_pos.le hb.2.2.1 k
    have hh_pos : 0 < ‖h u‖ := lt_of_lt_of_le (pow_pos hcos_pos k) hh_low
    have hnorm_g : ‖g u‖ ≤ (Real.cos (Real.pi / 4))⁻¹ ^ k * ‖C u‖ := by
      dsimp only [g]; rw [norm_div, div_eq_inv_mul, inv_pow]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ hh_pos (pow_pos hcos_pos k)).mpr hh_low) (norm_nonneg _)
    have hC_le : ‖C u‖ ≤ Real.exp (B * Real.exp (α * |u.im|)) :=
      (hfinite u hu.1 hu.2).trans (Real.exp_le_exp.mpr (hB_le u hu.1.le hu.2.le))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hnorm_g.trans (mul_le_mul_of_nonneg_left hC_le (by positivity))
  set M' : ℝ := M / (Real.cos (Real.pi / 4) / 2) ^ k
  have hM'_nn : 0 ≤ M' := div_nonneg hM (pow_nonneg (by linarith) k)
  have hbd_g : ∀ u : ℂ, (a ≤ u.re ∧ u.re ≤ b) → ‖C u‖ ≤ M * Real.exp (A * |u.im|) → ‖g u‖ ≤ M' := by
    intro u ⟨hua, hub⟩ hCu
    have hb := cos_shifted_strip_bounds hab u hua hub
    have hbase_pos : 0 < Real.cos (Real.pi / 4) / 2 := by linarith
    have hh_low : (Real.cos (Real.pi / 4) / 2) ^ k * Real.exp (((k : ℝ) * α) * |u.im|) ≤ ‖h u‖ := by
      dsimp only [h]; rw [norm_pow]
      have h1 : (Real.cos (Real.pi / 4) / 2) * Real.exp (α * |u.im|) ≤
          ‖Complex.cos ((α : ℂ) * (u - (m : ℂ)))‖ := by linarith [hb.2.2.2.1]
      calc (Real.cos (Real.pi / 4) / 2) ^ k * Real.exp (((k : ℝ) * α) * |u.im|)
          = ((Real.cos (Real.pi / 4) / 2) * Real.exp (α * |u.im|)) ^ k := by
              rw [mul_pow, ← Real.exp_nat_mul, mul_assoc]
        _ ≤ ‖Complex.cos ((α : ℂ) * (u - (m : ℂ)))‖ ^ k :=
            pow_le_pow_left₀ (by positivity) h1 k
    have hh_pos : 0 < ‖h u‖ := lt_of_lt_of_le (by positivity) hh_low
    have hCu' : ‖C u‖ ≤ M * Real.exp (((k : ℝ) * α) * |u.im|) :=
      hCu.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAk (abs_nonneg u.im))) hM)
    dsimp only [g, M']; rw [norm_div, div_le_iff₀ hh_pos]
    calc ‖C u‖ ≤ M * Real.exp (((k : ℝ) * α) * |u.im|) := hCu'
      _ = (M / (Real.cos (Real.pi / 4) / 2) ^ k) *
            ((Real.cos (Real.pi / 4) / 2) ^ k * Real.exp (((k : ℝ) * α) * |u.im|)) := by
          field_simp [(pow_pos hbase_pos k).ne']
      _ ≤ (M / (Real.cos (Real.pi / 4) / 2) ^ k) * ‖h u‖ :=
          mul_le_mul_of_nonneg_left hh_low hM'_nn
  have hstrip_C : ∀ u : ℂ, a ≤ u.re → u.re ≤ b →
      ‖C u‖ ≤ M' * Real.exp (((k : ℝ) * α) * |u.im|) := by
    intro u hua hub
    have hg_le : ‖g u‖ ≤ M' :=
      PhragmenLindelof.vertical_strip hg_diff ⟨α, hc_lt, B, hg_O⟩
        (fun w hw => hbd_g w ⟨hw.ge, hw.le.trans hab.le⟩ (hbd_a w hw))
        (fun w hw => hbd_g w ⟨hab.le.trans hw.ge, hw.le⟩ (hbd_b w hw)) hua hub
    have hb := cos_shifted_strip_bounds hab u hua hub
    have hh_up : ‖h u‖ ≤ Real.exp (((k : ℝ) * α) * |u.im|) := by
      dsimp only [h]; rw [norm_pow]
      calc ‖Complex.cos ((α : ℂ) * (u - (m : ℂ)))‖ ^ k
          ≤ (Real.exp (α * |u.im|)) ^ k := pow_le_pow_left₀ (norm_nonneg _) hb.2.2.2.2 k
        _ = Real.exp (((k : ℝ) * α) * |u.im|) := by rw [← Real.exp_nat_mul, mul_assoc]
    have hmul_eq : ‖C u‖ = ‖g u‖ * ‖h u‖ := by
      dsimp only [g]; rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hh_ne u hua hub))]
    rw [hmul_eq]; exact mul_le_mul hg_le hh_up (norm_nonneg _) hM'_nn
  refine ⟨⟨M', (k : ℝ) * α, hM'_nn, mul_nonneg (Nat.cast_nonneg k) hα.le, hstrip_C⟩, ?_⟩
  refine hasOrderAtMostOneOn_of_exp_linear (M := M') (A := (k : ℝ) * α) fun u hu => ?_
  exact (hstrip_C u hu.1 hu.2).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm u)
      (mul_nonneg (Nat.cast_nonneg k) hα.le))) hM'_nn)

/-- **Proposition 3.1 Global Order-at-Most-One Theorem (`TeX 961`):**
Splits `ℂ` into `{u.re ≥ 3/2}`, `{u.re ≤ -1/2}`, and `{-1/2 ≤ u.re ≤ 3/2}` (with `σ = 1`!),
bridging the critical strip via `phragmen_lindelof_vertical_strip_cosine` and accepting genuine
`HasOrderAtMostOneOn` (including Stirling `x log x` growth) on the outer half-planes! -/
theorem prop31_global_order_at_most_one
    (C B U ε Cdual : ℂ → ℂ) {ρ K M A : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hentire : Differentiable ℂ C)
    (hfinite_strip : ∀ u : ℂ, (-1 / 2 : ℝ) < u.re → u.re < (3 / 2 : ℝ) →
      ‖C u‖ ≤ Real.exp (K * (1 + ‖u‖) ^ ρ))
    (hbd_left : ∀ u : ℂ, u.re = (-1 / 2 : ℝ) → ‖C u‖ ≤ M * Real.exp (A * |u.im|))
    (hbd_right : ∀ u : ℂ, u.re = (3 / 2 : ℝ) → ‖C u‖ ≤ M * Real.exp (A * |u.im|))
    (hCB : ∀ u : ℂ, (3 / 2 : ℝ) ≤ u.re → C u = U u * B u)
    (hU : HasOrderAtMostOneOn U {u : ℂ | (3 / 2 : ℝ) ≤ u.re})
    (hB : HasOrderAtMostOneOn B {u : ℂ | (3 / 2 : ℝ) ≤ u.re})
    (hfe : ∀ u : ℂ, u.re ≤ (-1 / 2 : ℝ) → C u = ε u * Cdual (1 - u))
    (hε : HasOrderAtMostOneOn ε {u : ℂ | u.re ≤ (-1 / 2 : ℝ)})
    (hCd : HasOrderAtMostOneOn Cdual {u : ℂ | (3 / 2 : ℝ) ≤ u.re}) :
    HasOrderAtMostOneOn C {u : ℂ | (-1 / 2 : ℝ) ≤ u.re ∧ u.re ≤ (3 / 2 : ℝ)} ∧
    HasOrderAtMostOneOn C Set.univ := by
  have hstrip : HasOrderAtMostOneOn C {u : ℂ | (-1 / 2 : ℝ) ≤ u.re ∧ u.re ≤ (3 / 2 : ℝ)} :=
    (phragmen_lindelof_vertical_strip_cosine C (a := -1 / 2) (b := 3 / 2) (by norm_num) hK hM
      hentire.differentiableOn.diffContOnCl hfinite_strip hbd_left hbd_right).2
  have hright : HasOrderAtMostOneOn C {u : ℂ | (3 / 2 : ℝ) ≤ u.re} := by
    have hprod := hasOrderAtMostOneOn_mul hU hB
    intro δ hδ; obtain ⟨Kr, hKr, hbr⟩ := hprod δ hδ
    exact ⟨Kr, hKr, fun u hu => by rw [hCB u hu]; exact hbr u hu⟩
  have hCd_refl : HasOrderAtMostOneOn (fun u => Cdual (1 - u)) {u : ℂ | u.re ≤ (-1 / 2 : ℝ)} := by
    intro δ hδ; obtain ⟨Kd, hKd, hbd⟩ := hCd δ hδ
    refine ⟨Kd * (2 : ℝ) ^ (1 + δ), mul_nonneg hKd (Real.rpow_nonneg (by norm_num) _), fun u hu => ?_⟩
    have h1 : (3 / 2 : ℝ) ≤ (1 - u).re := by
      simp only [Complex.sub_re, Complex.one_re]; linarith [show u.re ≤ (-1 / 2 : ℝ) from hu]
    have hnorm : 1 + ‖(1 : ℂ) - u‖ ≤ 2 * (1 + ‖u‖) := by
      have hsub : ‖(1 : ℂ) - u‖ ≤ 1 + ‖u‖ :=
        (norm_sub_le (1 : ℂ) u).trans (by simp)
      linarith [norm_nonneg u]
    have hpow : (1 + ‖(1 : ℂ) - u‖) ^ (1 + δ) ≤ (2 : ℝ) ^ (1 + δ) * (1 + ‖u‖) ^ (1 + δ) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith [norm_nonneg u])]
      exact Real.rpow_le_rpow (by linarith [norm_nonneg ((1 : ℂ) - u)]) hnorm (by linarith)
    calc ‖Cdual (1 - u)‖ ≤ Real.exp (Kd * (1 + ‖(1 : ℂ) - u‖) ^ (1 + δ)) := hbd (1 - u) h1
      _ ≤ Real.exp ((Kd * (2 : ℝ) ^ (1 + δ)) * (1 + ‖u‖) ^ (1 + δ)) := by
          apply Real.exp_le_exp.mpr; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hpow hKd
  have hleft : HasOrderAtMostOneOn C {u : ℂ | u.re ≤ (-1 / 2 : ℝ)} := by
    have hprod := hasOrderAtMostOneOn_mul hε hCd_refl
    intro δ hδ; obtain ⟨Kl, hKl, hbl⟩ := hprod δ hδ
    exact ⟨Kl, hKl, fun u hu => by rw [hfe u hu]; exact hbl u hu⟩
  refine ⟨hstrip, fun δ hδ => ?_⟩
  obtain ⟨Ks, hKs, hbs⟩ := hstrip δ hδ
  obtain ⟨Kr, hKr, hbr⟩ := hright δ hδ
  obtain ⟨Kl, hKl, hbl⟩ := hleft δ hδ
  set Ktot : ℝ := max Ks (max Kr Kl)
  refine ⟨Ktot, le_trans hKs (le_max_left _ _), fun u _ => ?_⟩
  have hpow_nn : 0 ≤ (1 + ‖u‖) ^ (1 + δ) := Real.rpow_nonneg (by linarith [norm_nonneg u]) _
  by_cases hl : u.re ≤ (-1 / 2 : ℝ)
  · exact (hbl u hl).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hpow_nn))
  · by_cases hr : (3 / 2 : ℝ) ≤ u.re
    · exact (hbr u hr).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hpow_nn))
    · push Not at hl hr
      exact (hbs u ⟨hl.le, hr.le⟩).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn))

/-! ### Part 2: Virtual Quotient (`B = L^S / ζ^e`, `C = Λ / Λ_F^e`, `e = 0` & general `e`) & `L`-Function Entireness (`TeX 947–971`) -/

/-- **Proposition 3.1 Full Virtual-Quotient Completion & Global Order `≤ 1` (`TeX 947–961`):**
Given the virtual quotient `B u = L_S u / (ζ_S u) ^ e`, `C u = Λ_M u / (Λ_F u) ^ e` (working
uniformly for `e = 0` and general `e ≥ 1` with cancellation before removable critical-line
filling!), wires `prop_rm_completion_removable_extension` and `prop31_global_order_at_most_one`
to produce the filled-in entire order-`≤ 1` function `C_ext : ℂ → ℂ` with all zeros on
`Re u = 1/2` and global functional equation! -/
theorem prop31_virtual_quotient_entire_order_one
    (e : ℕ) (L_S ζ_S Λ_M Λ_F U Cdual ε : ℂ → ℂ)
    {ρ K M A : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hU_ana : ∀ u : ℂ, 0 < u.re → AnalyticAt ℂ U u ∧ U u ≠ 0 ∧
      Λ_M u / (Λ_F u) ^ e = U u * (L_S u / (ζ_S u) ^ e))
    (hB_ana : ∀ u : ℂ, (1 / 2 : ℝ) < u.re →
      AnalyticAt ℂ (fun z => L_S z / (ζ_S z) ^ e) u ∧ L_S u / (ζ_S u) ^ e ≠ 0)
    (hfe : ∀ u : ℂ, u.re ≠ (1 / 2 : ℝ) → Λ_M u / (Λ_F u) ^ e = ε u * Cdual (1 - u))
    (hε_ana : ∀ u : ℂ, AnalyticAt ℂ ε u ∧ ε u ≠ 0)
    (hCdual_ana_right : ∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ Cdual u ∧ Cdual u ≠ 0)
    (hmero_crit : ∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) →
      ∃ (m : ℤ) (g : ℂ → ℂ), AnalyticAt ℂ g u₀ ∧ g u₀ ≠ 0 ∧
        ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, Λ_M u / (Λ_F u) ^ e = (u - u₀) ^ m * g u)
    (hB_log_crit : ∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) →
      ∃ θ : ℝ, θ < 1 ∧
        ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          δ * (-(deriv (fun z => L_S z / (ζ_S z) ^ e) (u₀ + (δ : ℂ)) /
            (L_S (u₀ + (δ : ℂ)) / (ζ_S (u₀ + (δ : ℂ))) ^ e))).re ≤ θ)
    -- Strip finite order & boundary vertical-line bounds (off `Re u = 1/2`, extended continuously to `Re u = 1/2`!)
    (hfinite_strip : ∀ u : ℂ, (-1 / 2 : ℝ) < u.re → u.re < (3 / 2 : ℝ) → u.re ≠ (1 / 2 : ℝ) →
      ‖Λ_M u / (Λ_F u) ^ e‖ ≤ Real.exp (K * (1 + ‖u‖) ^ ρ))
    (hbd_left : ∀ u : ℂ, u.re = (-1 / 2 : ℝ) → ‖Λ_M u / (Λ_F u) ^ e‖ ≤ M * Real.exp (A * |u.im|))
    (hbd_right : ∀ u : ℂ, u.re = (3 / 2 : ℝ) → ‖Λ_M u / (Λ_F u) ^ e‖ ≤ M * Real.exp (A * |u.im|))
    (hU_ord : HasOrderAtMostOneOn U {u : ℂ | (3 / 2 : ℝ) ≤ u.re})
    (hB_ord : HasOrderAtMostOneOn (fun z => L_S z / (ζ_S z) ^ e) {u : ℂ | (3 / 2 : ℝ) ≤ u.re})
    (hε_ord : HasOrderAtMostOneOn ε {u : ℂ | u.re ≤ (-1 / 2 : ℝ)})
    (hCd_ord : HasOrderAtMostOneOn Cdual {u : ℂ | (3 / 2 : ℝ) ≤ u.re}) :
    ∃ C_ext : ℂ → ℂ,
      AnalyticOnNhd ℂ C_ext Set.univ ∧
      (∀ u : ℂ, u.re ≠ (1 / 2 : ℝ) → C_ext u = Λ_M u / (Λ_F u) ^ e ∧ C_ext u ≠ 0) ∧
      (∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) → ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, C_ext u = Λ_M u / (Λ_F u) ^ e) ∧
      (AnalyticOnNhd ℂ Cdual Set.univ → ∀ u : ℂ, C_ext u = ε u * Cdual (1 - u)) ∧
      HasOrderAtMostOneOn C_ext Set.univ := by
  let B : ℂ → ℂ := fun z => L_S z / (ζ_S z) ^ e
  let C : ℂ → ℂ := fun z => Λ_M z / (Λ_F z) ^ e
  obtain ⟨C_ext, hana_ext, hoff, hcrit_eq, hfe_glob⟩ :=
    prop_rm_completion_removable_extension B C Cdual ε ⟨U, hU_ana⟩ hB_ana hfe hε_ana
      hCdual_ana_right hmero_crit hB_log_crit
  have hdiff_ext : Differentiable ℂ C_ext := fun u => (hana_ext u trivial).differentiableAt
  -- Extend finite-order bound across `u.re = 1/2` by continuity of `C_ext`!
  have hfinite_ext : ∀ u : ℂ, (-1 / 2 : ℝ) < u.re → u.re < (3 / 2 : ℝ) →
      ‖C_ext u‖ ≤ Real.exp (K * (1 + ‖u‖) ^ ρ) := by
    intro u hua hub
    by_cases hre : u.re = (1 / 2 : ℝ)
    · have htend_seq : Tendsto (fun n : ℕ => u + ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) atTop (nhds u) := by
        have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 2)⁻¹ : ℝ)) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hcont : ContinuousAt (fun t : ℝ => u + (t : ℂ)) 0 :=
          continuousAt_const.add Complex.continuous_ofReal.continuousAt
        simpa only [Function.comp_def, Complex.ofReal_zero, add_zero] using hcont.tendsto.comp h1
      have hLHS : Tendsto (fun n : ℕ => ‖C_ext (u + ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ))‖) atTop
          (nhds ‖C_ext u‖) :=
        ((hdiff_ext.continuous.norm).continuousAt).tendsto.comp htend_seq
      have hRHS_cont : ContinuousAt (fun z : ℂ => Real.exp (K * (1 + ‖z‖) ^ ρ)) u := by
        have h1 : ContinuousAt (fun z : ℂ => 1 + ‖z‖) u :=
          continuousAt_const.add continuous_norm.continuousAt
        have hne : (1 + ‖u‖ : ℝ) ≠ 0 := by linarith [norm_nonneg u]
        exact Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (h1.rpow_const (Or.inl hne)))
      have hRHS : Tendsto (fun n : ℕ => Real.exp (K * (1 + ‖u + ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)‖) ^ ρ))
          atTop (nhds (Real.exp (K * (1 + ‖u‖) ^ ρ))) :=
        hRHS_cont.tendsto.comp htend_seq
      refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun n => ?_)
      dsimp only
      set z : ℂ := u + ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)
      have hz_re : z.re = u.re + ((n : ℝ) + 2)⁻¹ := by
        dsimp only [z]; rw [Complex.add_re, Complex.ofReal_re]
      have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      have hle_half : ((n : ℝ) + 2)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
      have hz_a : (-1 / 2 : ℝ) < z.re := by linarith
      have hz_b : z.re < (3 / 2 : ℝ) := by linarith
      have hz_ne : z.re ≠ (1 / 2 : ℝ) := by linarith
      rw [(hoff z hz_ne).1]
      exact hfinite_strip z hz_a hz_b hz_ne
    · rw [(hoff u hre).1]
      exact hfinite_strip u hua hub hre
  have hord := (prop31_global_order_at_most_one C_ext B U ε Cdual hK hM hdiff_ext hfinite_ext
    (fun u hu => by rw [(hoff u (by linarith)).1]; exact hbd_left u hu)
    (fun u hu => by rw [(hoff u (by linarith)).1]; exact hbd_right u hu)
    (fun u hu => by rw [(hoff u (by linarith)).1]; exact (hU_ana u (by linarith)).2.2)
    hU_ord hB_ord
    (fun u hu => by rw [(hoff u (by linarith)).1]; exact hfe u (by linarith))
    hε_ord hCd_ord).2
  exact ⟨C_ext, hana_ext, hoff, hcrit_eq, hfe_glob, hord⟩

/-- **Lemma 3.2(i) Direct `L`-Function Entireness & Non-Zero Germ (`TeX 967–971`):**
Given an entire completed `L`-function `Λ : ℂ → ℂ` with `Λ 2 ≠ 0` (automatic from GRH
`∀ s, s.re ≠ 1 → Λ s ≠ 0`!), positive conductor `A_cond > 0`, and archimedean count `n : ℕ`,
defines the entire `L`-function `L_ext s := Λ s * (A_cond : ℂ) ^ (-s / 2) * (Complex.Gammaℂ s)⁻¹ ^ n`
using Mathlib's Deligne factor `Complex.Gammaℂ s = 2 (2π)^{-s} Γ(s)` and proves:
1. `AnalyticOnNhd ℂ L_ext Set.univ` (entire on `ℂ`!),
2. `∀ s, 0 < s.re → Λ s = (A_cond : ℂ) ^ (s / 2) * (Complex.Gammaℂ s) ^ n * L_ext s`,
3. `L_ext 2 ≠ 0`, **`analyticOrderAt L_ext 1 ≠ ⊤`**,
4. **`analyticOrderAt L_ext 1 = analyticOrderAt Λ 1`** and
   **`analyticOrderNatAt L_ext 1 = analyticOrderNatAt Λ 1`**! -/
theorem lFun_entire_and_nonzero_germ_of_completed
    (Λ : ℂ → ℂ) (A_cond : ℝ) (hA_pos : 0 < A_cond) (n : ℕ)
    (hΛ_ana : AnalyticOnNhd ℂ Λ Set.univ)
    (hΛ_ne2 : Λ 2 ≠ 0) :
    let L_ext : ℂ → ℂ := fun s => Λ s * (A_cond : ℂ) ^ (-s / 2) * (Complex.Gammaℂ s)⁻¹ ^ n
    AnalyticOnNhd ℂ L_ext Set.univ ∧
    (∀ s : ℂ, 0 < s.re → Λ s = (A_cond : ℂ) ^ (s / 2) * (Complex.Gammaℂ s) ^ n * L_ext s) ∧
    L_ext 2 ≠ 0 ∧
    analyticOrderAt L_ext 1 ≠ ⊤ ∧
    analyticOrderAt L_ext 1 = analyticOrderAt Λ 1 ∧
    analyticOrderNatAt L_ext 1 = analyticOrderNatAt Λ 1 := by
  intro L_ext
  have hA_ne : (A_cond : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hpow_diff : Differentiable ℂ (fun s : ℂ => (A_cond : ℂ) ^ (-s / 2)) := fun s =>
    ((differentiableAt_id.neg.div_const (2 : ℂ)).const_cpow (Or.inl hA_ne))
  have hgam_diff : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℂ s)⁻¹ ^ n) :=
    Complex.differentiable_Gammaℂ_inv.pow n
  have hfac_ana : AnalyticOnNhd ℂ
      (fun s : ℂ => (A_cond : ℂ) ^ (-s / 2) * (Complex.Gammaℂ s)⁻¹ ^ n) Set.univ :=
    (hpow_diff.mul hgam_diff).differentiableOn.analyticOnNhd isOpen_univ
  have hL_ana : AnalyticOnNhd ℂ L_ext Set.univ := fun s hs => by
    have hmul : AnalyticAt ℂ
        (fun z => Λ z * ((A_cond : ℂ) ^ (-z / 2) * (Complex.Gammaℂ z)⁻¹ ^ n)) s :=
      (hΛ_ana s hs).mul (hfac_ana s hs)
    exact hmul.congr (Eventually.of_forall fun z => by ring)
  have hGammaℂ_ne : ∀ s : ℂ, 0 < s.re → Complex.Gammaℂ s ≠ 0 := fun s hs => by
    rw [Complex.Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hrel : ∀ s : ℂ, 0 < s.re →
      Λ s = (A_cond : ℂ) ^ (s / 2) * (Complex.Gammaℂ s) ^ n * L_ext s := fun s hs => by
    have hcpow_mul : (A_cond : ℂ) ^ (s / 2) * (A_cond : ℂ) ^ (-s / 2) = 1 := by
      rw [← Complex.cpow_add _ _ hA_ne]
      have h0 : s / 2 + -s / 2 = 0 := by ring
      rw [h0, Complex.cpow_zero]
    have hgam_mul : (Complex.Gammaℂ s) ^ n * (Complex.Gammaℂ s)⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (hGammaℂ_ne s hs), one_pow]
    dsimp only [L_ext]
    calc Λ s = Λ s * 1 * 1 := by ring
      _ = Λ s * ((A_cond : ℂ) ^ (s / 2) * (A_cond : ℂ) ^ (-s / 2)) *
            ((Complex.Gammaℂ s) ^ n * (Complex.Gammaℂ s)⁻¹ ^ n) := by rw [hcpow_mul, hgam_mul]
      _ = (A_cond : ℂ) ^ (s / 2) * (Complex.Gammaℂ s) ^ n *
            (Λ s * (A_cond : ℂ) ^ (-s / 2) * (Complex.Gammaℂ s)⁻¹ ^ n) := by ring
  have hL_ne2 : L_ext 2 ≠ 0 := by
    dsimp only [L_ext]
    refine mul_ne_zero (mul_ne_zero hΛ_ne2 (Complex.cpow_ne_zero_iff.mpr (Or.inl hA_ne))) ?_
    exact pow_ne_zero n (inv_ne_zero (hGammaℂ_ne 2 (by norm_num)))
  have hL_ord_ne : analyticOrderAt L_ext 1 ≠ ⊤ := by
    intro htop
    have hev : L_ext =ᶠ[nhds 1] 0 := (analyticOrderAt_eq_top).mp htop
    have hzero : Set.EqOn L_ext 0 Set.univ :=
      hL_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hev
    exact hL_ne2 (hzero trivial)
  have hfac_ne1 : (A_cond : ℂ) ^ (-(1 : ℂ) / 2) * (Complex.Gammaℂ 1)⁻¹ ^ n ≠ 0 := by
    refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hA_ne)) ?_
    exact pow_ne_zero n (inv_ne_zero (hGammaℂ_ne 1 (by norm_num)))
  have hord_eq : analyticOrderAt L_ext 1 = analyticOrderAt Λ 1 := by
    have hfn : L_ext = Λ * (fun z : ℂ => (A_cond : ℂ) ^ (-z / 2) * (Complex.Gammaℂ z)⁻¹ ^ n) := by
      ext z; dsimp only [L_ext, Pi.mul_apply]; ring
    rw [hfn, analyticOrderAt_mul (hΛ_ana 1 trivial) (hfac_ana 1 trivial),
      (hfac_ana 1 trivial).analyticOrderAt_eq_zero.mpr hfac_ne1, add_zero]
  have hnat_eq : analyticOrderNatAt L_ext 1 = analyticOrderNatAt Λ 1 := by
    unfold analyticOrderNatAt; rw [hord_eq]
  exact ⟨hL_ana, hrel, hL_ne2, hL_ord_ne, hord_eq, hnat_eq⟩

/-- **Block 3 Completed-to-Uncompleted Discharge (`completed_lFun_entire_and_nonzero_germ`):**
Directly discharges `CompletedLFunData L` into `AnalyticOnNhd ℂ L Set.univ` and
`analyticOrderAt L 1 ≠ ⊤` via `lFun_entire_and_nonzero_germ_of_completed`! -/
theorem completed_lFun_entire_and_nonzero_germ
    (L : ℂ → ℂ) (h : CompletedLFunData L) :
    AnalyticOnNhd ℂ L Set.univ ∧ analyticOrderAt L 1 ≠ ⊤ := by
  obtain ⟨Λ, A_cond, n, hA_pos, hΛ_ana, hΛ_ne2, hL_eq⟩ := h
  have hres := lFun_entire_and_nonzero_germ_of_completed Λ A_cond hA_pos n hΛ_ana hΛ_ne2
  have hfun : L = fun s => Λ s * (A_cond : ℂ) ^ (-s / 2) * (Complex.Gammaℂ s)⁻¹ ^ n := funext hL_eq
  rw [hfun]
  exact ⟨hres.1, hres.2.2.2.1⟩

/-- Helper: `AnalyticAt` for natural power `fun z => (f z) ^ k` avoiding `NormedAlgebra` instance clash. -/
private lemma analyticAt_pow_complex {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f u) :
    ∀ k : ℕ, AnalyticAt ℂ (fun z => (f z) ^ k) u
  | 0 => by simpa only [pow_zero] using analyticAt_const
  | k + 1 => by
    have hsmul : AnalyticAt ℂ (fun z => (f z) ^ k • f z) u := (analyticAt_pow_complex hf k).smul hf
    exact hsmul.congr (Eventually.of_forall fun z => by simp only [smul_eq_mul, pow_succ])

/-- Helper: `AnalyticAt` and nonvanishing for an integer power `(f z) ^ (n : ℤ)` of a nonvanishing analytic function. -/
private lemma analyticAt_zpow_of_ne_zero {f : ℂ → ℂ} {u : ℂ} (n : ℤ)
    (hf : AnalyticAt ℂ f u) (hne : f u ≠ 0) :
    AnalyticAt ℂ (fun z => (f z) ^ n) u ∧ (f u) ^ n ≠ 0 := by
  refine ⟨?_, zpow_ne_zero n hne⟩
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using analyticAt_pow_complex hf k
  | negSucc k =>
    have hpow : AnalyticAt ℂ (fun z => (f z) ^ (k + 1)) u := analyticAt_pow_complex hf (k + 1)
    have hdiv : AnalyticAt ℂ (fun z => (1 : ℂ) / (f z) ^ (k + 1)) u :=
      analyticAt_const.div hpow (pow_ne_zero (k + 1) hne)
    simpa only [zpow_negSucc, one_div] using hdiv

/-- Helper: `AnalyticAt` and nonvanishing for a finite `ℤ`-exponent virtual product `∏ α, (f α z) ^ (n_α α)`. -/
private lemma analyticAt_finset_zpow_prod {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (n_α : ι → ℤ) {u : ℂ}
    (hf : ∀ α, AnalyticAt ℂ (f α) u ∧ f α u ≠ 0) :
    AnalyticAt ℂ (fun z => ∏ α : ι, (f α z) ^ (n_α α)) u ∧
    (∏ α : ι, (f α u) ^ (n_α α)) ≠ 0 := by
  refine ⟨Finset.analyticAt_fun_prod Finset.univ fun α _ =>
      (analyticAt_zpow_of_ne_zero (n_α α) (hf α).1 (hf α).2).1,
    Finset.prod_ne_zero_iff.mpr fun α _ =>
      (analyticAt_zpow_of_ne_zero (n_α α) (hf α).1 (hf α).2).2⟩

/-- **Block 3 Full Interface Discharge (`prop31_completed_lFun_entire_and_nonzero_germ`):**
Directly discharges `Prop31CompletedLFunData F R L` into:
1. `AnalyticOnNhd ℂ L Set.univ` (entire analytic continuation on `ℂ`),
2. `analyticOrderAt L 1 ≠ ⊤` (non-zero germ at `s = 1`), and
3. the filled-in entire order-`≤ 1` virtual-quotient completion `C_ext` with
   `HasOrderAtMostOneOn C_ext Set.univ` and
   `analyticOrderNatAt L 1 = analyticOrderNatAt (fun s => C_ext (s - 1/2)) 1`
(verifying `prop_rm_completion_galois_tower` on the compositum `L_comp = H' P₀` and constructing
the explicit `ℤ`-exponent virtual quotient `(∏_α Λ_α^{n_α}) / Λ_F^e` from per-component data!). -/
theorem prop31_completed_lFun_entire_and_nonzero_germ
    {F R : Type} [Field F] [Field R] [Algebra F R]
    (L : ℂ → ℂ) (h : Prop31CompletedLFunData F R L) :
    AnalyticOnNhd ℂ L Set.univ ∧
    analyticOrderAt L 1 ≠ ⊤ ∧
    ∃ C_ext : ℂ → ℂ,
      AnalyticOnNhd ℂ C_ext Set.univ ∧
      HasOrderAtMostOneOn C_ext Set.univ ∧
      analyticOrderNatAt L 1 = analyticOrderNatAt (fun s => C_ext (s - (1 / 2 : ℂ))) 1 := by
  classical
  obtain ⟨hL_cont, H', P₀, L_comp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ι_brauer, _, H_α, n_α, e, Λ_α, L_α, U_α, Cdual_α, ε_α, Λ_F, ζ_S, U_F, Cdual_F, ε_F,
    ρ, K, M, A, A_cond, n, hcomp, habP0, hK, hM, hA_pos,
    hUα, hUF, hLα, hζ, hfeα, hfeF, hεα, hεF, hCdα, hCdF, hmeroα, hmeroF,
    hBlog, hfin, hbdL, hbdR, hU_ord, hB_ord, hε_ord, hCd_ord, hL_off⟩ := h
  -- (1) Verify Proposition 3.1 Galois compositum tower (`TeX 945–954`) on `L_comp = H' P₀`!
  have htower := prop_rm_completion_galois_tower (F := F) (R := R) (H' := H') (P₀ := P₀) (L := L_comp)
    hcomp habP0
  have _hfix_all := fun α : ι_brauer => htower.2.2 (H_α α)
  let Λ_M : ℂ → ℂ := fun z => ∏ α : ι_brauer, (Λ_α α z) ^ (n_α α)
  let L_S : ℂ → ℂ := fun z => ∏ α : ι_brauer, (L_α α z) ^ (n_α α)
  let U : ℂ → ℂ := fun z => (∏ α : ι_brauer, (U_α α z) ^ (n_α α)) / (U_F z) ^ e
  let ε : ℂ → ℂ := fun z => (∏ α : ι_brauer, (ε_α α z) ^ (n_α α)) / (ε_F z) ^ e
  let Cdual : ℂ → ℂ := fun z => (∏ α : ι_brauer, (Cdual_α α z) ^ (n_α α)) / (Cdual_F z) ^ e
  -- (2) Derive virtual-product analyticity, nonvanishing, factorization, FE, and meromorphicity!
  have hU_ana : ∀ u : ℂ, 0 < u.re → AnalyticAt ℂ U u ∧ U u ≠ 0 ∧
      Λ_M u / (Λ_F u) ^ e = U u * (L_S u / (ζ_S u) ^ e) := by
    intro u hu
    have hUp := analyticAt_finset_zpow_prod U_α n_α fun α => ⟨(hUα α u hu).1, (hUα α u hu).2.1⟩
    have hUFp : AnalyticAt ℂ (fun z => (U_F z) ^ e) u ∧ (U_F u) ^ e ≠ 0 :=
      ⟨analyticAt_pow_complex (hUF u hu).1 e, pow_ne_zero e (hUF u hu).2.1⟩
    refine ⟨hUp.1.div hUFp.1 hUFp.2, div_ne_zero hUp.2 hUFp.2, ?_⟩
    have hnum : Λ_M u = (∏ α : ι_brauer, (U_α α u) ^ (n_α α)) * L_S u := by
      dsimp only [Λ_M, L_S]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun α _ => by rw [(hUα α u hu).2.2, mul_zpow]
    have hden : (Λ_F u) ^ e = (U_F u) ^ e * (ζ_S u) ^ e := by
      rw [(hUF u hu).2.2, mul_pow]
    rw [hnum, hden]; dsimp only [U]; ring
  have hB_ana : ∀ u : ℂ, (1 / 2 : ℝ) < u.re →
      AnalyticAt ℂ (fun z => L_S z / (ζ_S z) ^ e) u ∧ L_S u / (ζ_S u) ^ e ≠ 0 := by
    intro u hu
    have hLp := analyticAt_finset_zpow_prod L_α n_α fun α => hLα α u hu
    have hζp : AnalyticAt ℂ (fun z => (ζ_S z) ^ e) u ∧ (ζ_S u) ^ e ≠ 0 :=
      ⟨analyticAt_pow_complex (hζ u hu).1 e, pow_ne_zero e (hζ u hu).2⟩
    exact ⟨hLp.1.div hζp.1 hζp.2, div_ne_zero hLp.2 hζp.2⟩
  have hfe : ∀ u : ℂ, u.re ≠ (1 / 2 : ℝ) → Λ_M u / (Λ_F u) ^ e = ε u * Cdual (1 - u) := by
    intro u hu
    have hnum : Λ_M u = (∏ α : ι_brauer, (ε_α α u) ^ (n_α α)) *
        (∏ α : ι_brauer, (Cdual_α α (1 - u)) ^ (n_α α)) := by
      dsimp only [Λ_M]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun α _ => by rw [hfeα α u hu, mul_zpow]
    have hden : (Λ_F u) ^ e = (ε_F u) ^ e * (Cdual_F (1 - u)) ^ e := by
      rw [hfeF u hu, mul_pow]
    rw [hnum, hden]; dsimp only [ε, Cdual]; ring
  have hε_ana : ∀ u : ℂ, AnalyticAt ℂ ε u ∧ ε u ≠ 0 := by
    intro u
    have hεp := analyticAt_finset_zpow_prod ε_α n_α fun α => hεα α u
    have hεFp : AnalyticAt ℂ (fun z => (ε_F z) ^ e) u ∧ (ε_F u) ^ e ≠ 0 :=
      ⟨analyticAt_pow_complex (hεF u).1 e, pow_ne_zero e (hεF u).2⟩
    exact ⟨hεp.1.div hεFp.1 hεFp.2, div_ne_zero hεp.2 hεFp.2⟩
  have hCd_ana : ∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ Cdual u ∧ Cdual u ≠ 0 := by
    intro u hu
    have hCdp := analyticAt_finset_zpow_prod Cdual_α n_α fun α => hCdα α u hu
    have hCdFp : AnalyticAt ℂ (fun z => (Cdual_F z) ^ e) u ∧ (Cdual_F u) ^ e ≠ 0 :=
      ⟨analyticAt_pow_complex (hCdF u hu).1 e, pow_ne_zero e (hCdF u hu).2⟩
    exact ⟨hCdp.1.div hCdFp.1 hCdFp.2, div_ne_zero hCdp.2 hCdFp.2⟩
  have hmero : ∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) →
      ∃ (m : ℤ) (g : ℂ → ℂ), AnalyticAt ℂ g u₀ ∧ g u₀ ≠ 0 ∧
        ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, Λ_M u / (Λ_F u) ^ e = (u - u₀) ^ m * g u := by
    intro u₀ hu₀
    choose m_α g_α hgα_ana hgα_ne hgα_ev using fun α => hmeroα α u₀ hu₀
    obtain ⟨m_F, g_F, hgF_ana, hgF_ne, hgF_ev⟩ := hmeroF u₀ hu₀
    let m_tot : ℤ := (∑ α : ι_brauer, m_α α * n_α α) - (e : ℤ) * m_F
    let g_tot : ℂ → ℂ := fun z => (∏ α : ι_brauer, (g_α α z) ^ (n_α α)) / (g_F z) ^ e
    have hg_p := analyticAt_finset_zpow_prod g_α n_α fun α => ⟨hgα_ana α, hgα_ne α⟩
    have hgF_p : AnalyticAt ℂ (fun z => (g_F z) ^ e) u₀ ∧ (g_F u₀) ^ e ≠ 0 :=
      ⟨analyticAt_pow_complex hgF_ana e, pow_ne_zero e hgF_ne⟩
    refine ⟨m_tot, g_tot, hg_p.1.div hgF_p.1 hgF_p.2, div_ne_zero hg_p.2 hgF_p.2, ?_⟩
    have hall_α : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, ∀ α : ι_brauer, Λ_α α u = (u - u₀) ^ (m_α α) * g_α α u :=
      Filter.eventually_all.mpr hgα_ev
    filter_upwards [hall_α, hgF_ev, self_mem_nhdsWithin] with u huα huF hne
    have hsub_ne : u - u₀ ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hne)
    have hnum : Λ_M u = (u - u₀) ^ (∑ α : ι_brauer, m_α α * n_α α) *
        (∏ α : ι_brauer, (g_α α u) ^ (n_α α)) := by
      have hprod1 : Λ_M u = (∏ α : ι_brauer, (u - u₀) ^ (m_α α * n_α α)) *
          (∏ α : ι_brauer, (g_α α u) ^ (n_α α)) := by
        dsimp only [Λ_M]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun α _ => by rw [huα α, mul_zpow, ← zpow_mul]
      rw [hprod1]
      congr 1
      have hsum_zpow : ∀ (s : Finset ι_brauer),
          ∏ α ∈ s, (u - u₀) ^ (m_α α * n_α α) = (u - u₀) ^ (∑ α ∈ s, m_α α * n_α α) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hsub_ne]
      exact hsum_zpow Finset.univ
    have hden : (Λ_F u) ^ e = (u - u₀) ^ ((e : ℤ) * m_F) * (g_F u) ^ e := by
      rw [huF, mul_pow, ← zpow_natCast ((u - u₀) ^ m_F), ← zpow_mul, mul_comm m_F (e : ℤ)]
    rw [hnum, hden]
    dsimp only [m_tot, g_tot]
    rw [zpow_sub₀ hsub_ne]
    ring
  -- (3) Feed derived virtual-quotient hypotheses into `prop31_virtual_quotient_entire_order_one` + `lFun_entire_and_nonzero_germ_of_completed`!
  obtain ⟨C_ext, hC_ana, hC_off, _, _, hC_ord⟩ :=
    prop31_virtual_quotient_entire_order_one e L_S ζ_S Λ_M Λ_F U Cdual ε hK hM
      hU_ana hB_ana hfe hε_ana hCd_ana hmero hBlog hfin hbdL hbdR hU_ord hB_ord hε_ord hCd_ord
  let Λ : ℂ → ℂ := fun s => C_ext (s - (1 / 2 : ℂ))
  have hΛ_ana : AnalyticOnNhd ℂ Λ Set.univ := fun s _ => by
    have hsub : AnalyticAt ℂ (fun z : ℂ => z - (1 / 2 : ℂ)) s :=
      analyticAt_id.sub analyticAt_const
    exact (hC_ana (s - (1 / 2 : ℂ)) trivial).comp_of_eq hsub rfl
  have hΛ_ne2 : Λ 2 ≠ 0 := by
    dsimp only [Λ]
    have hre : ((2 : ℂ) - (1 / 2 : ℂ)).re ≠ (1 / 2 : ℝ) := by norm_num
    exact (hC_off _ hre).2
  have hLext := lFun_entire_and_nonzero_germ_of_completed Λ A_cond hA_pos n hΛ_ana hΛ_ne2
  let L_ext : ℂ → ℂ := fun s => Λ s * (A_cond : ℂ) ^ (-s / 2) * (Complex.Gammaℂ s)⁻¹ ^ n
  have hLext_cont : Continuous L_ext :=
    continuous_iff_continuousAt.mpr fun s => (hLext.1 s trivial).continuousAt
  have hL_eq : L = L_ext := by
    funext s
    have hL_ne : ∀ z : ℂ, z.re ≠ 1 → L z = L_ext z := fun z hz => by
      have hu : (z - (1 / 2 : ℂ)).re ≠ (1 / 2 : ℝ) := by
        simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
        intro h; apply hz; linarith
      rw [hL_off z hz]
      dsimp only [L_ext, Λ]
      rw [(hC_off (z - (1 / 2 : ℂ)) hu).1]
    by_cases hs : s.re = 1
    · have htend_seq : Tendsto (fun k : ℕ => s + ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (nhds s) := by
        have h1 : Tendsto (fun k : ℕ => (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hcont : ContinuousAt (fun t : ℝ => s + (t : ℂ)) 0 :=
          continuousAt_const.add Complex.continuous_ofReal.continuousAt
        simpa only [Function.comp_def, Complex.ofReal_zero, add_zero] using hcont.tendsto.comp h1
      have h1 : Tendsto (fun k : ℕ => L (s + ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ))) atTop (nhds (L s)) :=
        hL_cont.continuousAt.tendsto.comp htend_seq
      have h2 : Tendsto (fun k : ℕ => L_ext (s + ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ))) atTop (nhds (L_ext s)) :=
        hLext_cont.continuousAt.tendsto.comp htend_seq
      have heq_seq : (fun k : ℕ => L (s + ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ))) =
          (fun k : ℕ => L_ext (s + ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ))) := by
        funext k
        apply hL_ne
        rw [Complex.add_re, Complex.ofReal_re, hs]
        have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        linarith
      rw [heq_seq] at h1
      exact tendsto_nhds_unique h1 h2
    · exact hL_ne s hs
  rw [hL_eq]
  exact ⟨hLext.1, hLext.2.2.2.1, C_ext, hC_ana, hC_ord, hLext.2.2.2.2.2⟩

end BSDArtinCMRM.Proofs
