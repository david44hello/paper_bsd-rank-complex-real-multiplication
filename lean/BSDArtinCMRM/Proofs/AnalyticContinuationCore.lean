-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Proofs.AnalyticBridge
public import BSDArtinCMRM.Proofs.EulerProductAnalytic
public import BSDArtinCMRM.Proofs.LocalArtinInduction
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Classical Topology

/-! ### Block 3 Completion: Nonvanishing Euler Products, Product Continuations, & Critical-Line Pole Removal

Closes the Block 3 analytic continuation safeguards and pole-exclusion deductions:
1. **`hasProd_ne_zero_of_summable_sub_one`** & **`analyticOrderAt_ne_top_of_hasProd_summable`**:
   proves that if `L : ℂ → ℂ` is entire and admits a convergent Euler product `HasProd f (L s₀)`
   at some point `s₀ : ℂ` with `∀ v, f v ≠ 0` and `Summable (fun v => ‖f v - 1‖)`, then `L s₀ ≠ 0`
   and (by the identity principle on connected `ℂ`) `analyticOrderAt L 1 ≠ ⊤` (still allowing any
   finite vanishing order `≥ 0` at `s = 1`).
2. **`product_lFun_analytic_and_euler`** & **`virtual_quotient_order_cancel`**:
   constructs finite-product continuations directly (`L_prod s := ∏ i, L_i i s`), proving entireness,
   finite order additivity, and the Euler product on `Re s > 3/2` from local Frobenius cyclic blocks
   directly on `ℂ`, plus virtual-quotient cancellation before evaluating orders at zeros.
3. **`removable_pole_of_one_sided_logDeriv_bound`**, **`removable_pole_of_one_sided_logDeriv_const`**,
   **`removable_pole_of_one_sided_norm_bound`**, & **`prop_rm_completion_entire_of_logDeriv_bound`**:
   proves Proposition 3.1 (`TeX 961`) critical-line pole exclusion from a one-sided Abel–Laplace
   upper bound on `Re(-(F'/F)(u₀ + ε))` (or norm bound) as `ε → 0⁺`, eliminating the assumed
   critical-line analyticity `hcrit` from `prop_rm_completion_analytic_quotient`.
-/

/-! ### Part 1: Absolute Euler-Product Nonvanishing & Non-Zero Germ at `s = 1` -/

/-- Elementary lower bound `exp (-2 t) ≤ 1 - t` for `0 ≤ t ≤ 1 / 2` (from `1 + 2 t ≤ exp (2 t)`). -/
private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have hpos1 : 0 < 1 + 2 * t := by linarith
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have hprod : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hinv : (1 + 2 * t)⁻¹ ≤ 1 - t := by
    rw [inv_le_iff_one_le_mul₀ hpos1]; linarith
  have hinv_exp : Real.exp (-2 * t) ≤ (1 + 2 * t)⁻¹ := by
    rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
    exact inv_anti₀ hpos1 hexp
  exact hinv_exp.trans hinv

/-- **Nonvanishing of Absolutely Convergent Infinite Products (`hasProd_ne_zero_of_summable_sub_one`):**
If `HasProd f L`, `∀ v, f v ≠ 0`, and `Summable (fun v => ‖f v - 1‖)`, then `L ≠ 0`. -/
theorem hasProd_ne_zero_of_summable_sub_one {ι : Type*} (f : ι → ℂ) (L : ℂ)
    (hprod : HasProd f L) (hf_ne : ∀ v, f v ≠ 0)
    (hsum : Summable (fun v => ‖f v - 1‖)) : L ≠ 0 := by
  have htend : Filter.Tendsto (fun v => ‖f v - 1‖) Filter.cofinite (nhds 0) :=
    hsum.tendsto_cofinite_zero
  have hev : ∀ᶠ v in Filter.cofinite, ‖f v - 1‖ < (1 / 2 : ℝ) :=
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hfin : Set.Finite {v : ι | ¬ (‖f v - 1‖ < (1 / 2 : ℝ))} :=
    Filter.mem_cofinite.mp hev
  let S₀ : Finset ι := hfin.toFinset
  have hS₀ : ∀ v : ι, v ∉ S₀ → ‖f v - 1‖ ≤ (1 / 2 : ℝ) := by
    intro v hv
    have hlt : ‖f v - 1‖ < (1 / 2 : ℝ) := by
      by_contra hnot
      exact hv (hfin.mem_toFinset.mpr hnot)
    exact le_of_lt hlt
  let c₀ : ℝ := (∏ v ∈ S₀, ‖f v‖) * Real.exp (-2 * ∑' v : ι, ‖f v - 1‖)
  have hc₀_pos : 0 < c₀ :=
    mul_pos (Finset.prod_pos fun v _ => norm_pos_iff.mpr (hf_ne v)) (Real.exp_pos _)
  have hbound : ∀ S : Finset ι, S₀ ⊆ S → c₀ ≤ ‖∏ v ∈ S, f v‖ := by
    intro S hsub
    rw [norm_prod, ← Finset.prod_sdiff hsub, mul_comm (∏ v ∈ S \ S₀, ‖f v‖)]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun v _ => norm_nonneg _)
    have hstep : ∀ v ∈ S \ S₀, Real.exp (-2 * ‖f v - 1‖) ≤ ‖f v‖ := by
      intro v hv
      have hv_not : v ∉ S₀ := (Finset.mem_sdiff.mp hv).2
      have hle_half : ‖f v - 1‖ ≤ 1 / 2 := hS₀ v hv_not
      have htri : 1 - ‖f v - 1‖ ≤ ‖f v‖ := by
        have h1 : ‖(1 : ℂ)‖ - ‖1 - f v‖ ≤ ‖(1 : ℂ) - (1 - f v)‖ := norm_sub_norm_le 1 (1 - f v)
        simpa [norm_sub_rev] using h1
      exact (exp_neg_two_mul_le_one_sub (norm_nonneg _) hle_half).trans htri
    have hprod_le : Real.exp (-2 * ∑ v ∈ S \ S₀, ‖f v - 1‖) ≤ ∏ v ∈ S \ S₀, ‖f v‖ := by
      rw [Finset.mul_sum, Real.exp_sum]
      have hgen : ∀ T : Finset ι, (∀ v ∈ T, Real.exp (-2 * ‖f v - 1‖) ≤ ‖f v‖) →
          ∏ v ∈ T, Real.exp (-2 * ‖f v - 1‖) ≤ ∏ v ∈ T, ‖f v‖ := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hT a (Finset.mem_insert_self a T))
            (ih fun v hv => hT v (Finset.mem_insert_of_mem hv))
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (norm_nonneg _)
      exact hgen (S \ S₀) hstep
    have hsum_le : ∑ v ∈ S \ S₀, ‖f v - 1‖ ≤ ∑' v : ι, ‖f v - 1‖ :=
      hsum.sum_le_tsum (S \ S₀) (fun _ _ => norm_nonneg _)
    have hexp_le : Real.exp (-2 * ∑' v : ι, ‖f v - 1‖) ≤ Real.exp (-2 * ∑ v ∈ S \ S₀, ‖f v - 1‖) :=
      Real.exp_le_exp.mpr (by linarith)
    exact hexp_le.trans hprod_le
  have hnorm_tend : Filter.Tendsto (fun S : Finset ι => ‖∏ v ∈ S, f v‖) Filter.atTop (nhds ‖L‖) :=
    hprod.norm
  have hL_ge : c₀ ≤ ‖L‖ :=
    ge_of_tendsto hnorm_tend (Filter.eventually_atTop.mpr ⟨S₀, hbound⟩)
  exact norm_pos_iff.mp (lt_of_lt_of_le hc₀_pos hL_ge)

/-- **Block 3 Theorem 1 (`analyticOrderAt_ne_top_of_hasProd_summable`):**
For any entire function `L : ℂ → ℂ` (`AnalyticOnNhd ℂ L Set.univ`), point `s₀ : ℂ`, and convergent
Euler product `HasProd f (L s₀)` with `∀ v, f v ≠ 0` and `Summable (fun v => ‖f v - 1‖)`:
1. `L s₀ ≠ 0`, and
2. `analyticOrderAt L 1 ≠ ⊤` (non-identically-zero germ at `s = 1`, still allowing any finite
   vanishing order `≥ 0` at `s = 1`). -/
theorem analyticOrderAt_ne_top_of_hasProd_summable {ι : Type*}
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L Set.univ)
    (s₀ : ℂ) (f : ι → ℂ) (hprod : HasProd f (L s₀))
    (hf_ne : ∀ v, f v ≠ 0) (hsum : Summable (fun v => ‖f v - 1‖)) :
    L s₀ ≠ 0 ∧ analyticOrderAt L 1 ≠ ⊤ := by
  have hne : L s₀ ≠ 0 := hasProd_ne_zero_of_summable_sub_one f (L s₀) hprod hf_ne hsum
  refine ⟨hne, fun htop => ?_⟩
  have hev : L =ᶠ[nhds (1 : ℂ)] (0 : ℂ → ℂ) := analyticOrderAt_eq_top.mp htop
  have hzero : L = (0 : ℂ → ℂ) := hL.eq_of_eventuallyEq analyticOnNhd_const hev
  exact hne (by rw [hzero]; rfl)

/-! ### Part 2: Direct Finite-Product Analytic Continuations & Virtual-Quotient Order Cancellation -/

/-- **Block 3 Theorem 2(a) (`product_lFun_analytic_and_euler`):**
Constructs the finite product `L_prod s := ∏ i : ι, L_i i s` directly from entire non-zero-germ
factor `L`-functions `L_i i` and local Frobenius cyclic-block decompositions, proving:
1. `AnalyticOnNhd ℂ L_prod Set.univ`,
2. `analyticOrderAt L_prod 1 ≠ ⊤`,
3. `analyticOrderNatAt L_prod 1 = ∑ i : ι, analyticOrderNatAt (L_i i) 1`,
4. `∀ s, (3/2 : ℝ) < s.re → HasProd (fun v => localEulerFactor D_tot v ρ_tot s) (L_prod s)`. -/
theorem product_lFun_analytic_and_euler
    {ι G_tot : Type} [Fintype ι] [Group G_tot]
    (D_tot : LocalEulerData G_tot) (ρ_tot : FDRep ℂ G_tot)
    (G_i : ι → Type) [∀ i, Group (G_i i)]
    (D_i : ∀ i, LocalEulerData (G_i i)) (ρ_i : ∀ i, FDRep ℂ (G_i i))
    (L_i : ι → ℂ → ℂ)
    (h_ana_i : ∀ i, AnalyticOnNhd ℂ (L_i i) Set.univ)
    (h_ord_i : ∀ i, analyticOrderAt (L_i i) 1 ≠ ⊤)
    (h_euler_i : ∀ (i : ι) (s : ℂ), (3 / 2 : ℝ) < s.re →
      HasProd (fun w : (D_i i).Place => localEulerFactor (D_i i) w (ρ_i i) s) (L_i i s))
    (π : ∀ i : ι, (D_i i).Place → D_tot.Place)
    [hfin_fib : ∀ i v, Fintype {w : (D_i i).Place // π i w = v}]
    (f : ∀ i : ι, (D_i i).Place → ℕ) [∀ i w, NeZero (f i w)]
    (hq_eq : ∀ (i : ι) (w : (D_i i).Place), (D_i i).q w = (D_tot.q (π i w)) ^ (f i w))
    (hlocal : ∀ v : D_tot.Place,
      ∃ e : localInvSpace D_tot v ρ_tot ≃ₗ[ℂ]
          (∀ p : (Σ i : ι, {w : (D_i i).Place // π i w = v}),
            Fin (f p.1 p.2.1) → localInvSpace (D_i p.1) p.2.1 (ρ_i p.1)),
        ∀ (x : localInvSpace D_tot v ρ_tot)
          (p : Σ i : ι, {w : (D_i i).Place // π i w = v}),
          e (localFrobEndo D_tot v ρ_tot x) p =
            cyclicShiftEndo (f p.1 p.2.1) (localFrobEndo (D_i p.1) p.2.1 (ρ_i p.1)) (e x p)) :
    let L_prod : ℂ → ℂ := fun s => ∏ i : ι, L_i i s
    AnalyticOnNhd ℂ L_prod Set.univ ∧
    analyticOrderAt L_prod 1 ≠ ⊤ ∧
    analyticOrderNatAt L_prod 1 = ∑ i : ι, analyticOrderNatAt (L_i i) 1 ∧
    (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      HasProd (fun v : D_tot.Place => localEulerFactor D_tot v ρ_tot s) (L_prod s)) := by
  intro L_prod
  have h_ana_prod : AnalyticOnNhd ℂ L_prod Set.univ := fun s hs =>
    Finset.analyticAt_fun_prod Finset.univ (fun i _ => h_ana_i i s hs)
  have h_ord_finset : ∀ S : Finset ι,
      analyticOrderAt (fun s => ∏ i ∈ S, L_i i s) 1 = ∑ i ∈ S, analyticOrderAt (L_i i) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero
    | @insert a S ha ih =>
      have hfun : (fun s => ∏ i ∈ insert a S, L_i i s) = fun s => L_i a s * ∏ i ∈ S, L_i i s := by
        ext s; exact Finset.prod_insert ha
      rw [hfun, Finset.sum_insert ha, ← ih]
      exact analyticOrderAt_mul (h_ana_i a 1 trivial)
        (Finset.analyticAt_fun_prod S fun i _ => h_ana_i i 1 trivial)
  have h_ord_eq : analyticOrderAt L_prod 1 = ∑ i : ι, analyticOrderAt (L_i i) 1 :=
    h_ord_finset Finset.univ
  have h_ord_ne : analyticOrderAt L_prod 1 ≠ ⊤ := by
    rw [h_ord_eq]
    have hsum_ne : ∀ S : Finset ι, (∀ i ∈ S, analyticOrderAt (L_i i) 1 ≠ ⊤) →
        ∑ i ∈ S, analyticOrderAt (L_i i) 1 ≠ ⊤ := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha]
        exact WithTop.add_ne_top.mpr ⟨hS a (Finset.mem_insert_self a S),
          ih fun i hi => hS i (Finset.mem_insert_of_mem hi)⟩
    exact hsum_ne Finset.univ fun i _ => h_ord_i i
  have h_nat : analyticOrderNatAt L_prod 1 = ∑ i : ι, analyticOrderNatAt (L_i i) 1 := by
    have hcast : ((analyticOrderNatAt L_prod 1 : ℕ) : ENat) =
        ((∑ i : ι, analyticOrderNatAt (L_i i) 1 : ℕ) : ENat) := by
      unfold analyticOrderNatAt
      rw [Nat.cast_sum, ENat.natCast_toNat h_ord_ne, h_ord_eq]
      refine Finset.sum_congr rfl fun i _ => (ENat.natCast_toNat (h_ord_i i)).symm
    exact Nat.cast_injective hcast
  refine ⟨h_ana_prod, h_ord_ne, h_nat, fun s hs => ?_⟩
  have hfib := fun i : ι =>
    @hasProd_fiberwise (D_i i).Place D_tot.Place (π i) (hfin_fib i)
      (fun w => localEulerFactor (D_i i) w (ρ_i i) s) (L_i i s) (h_euler_i i s hs)
  have h2 := hasProd_finset_prod Finset.univ
    (fun i v => @Finset.prod _ _ _ (@Finset.univ _ (hfin_fib i v))
      (fun w => localEulerFactor (D_i i) w.1 (ρ_i i) s))
    (fun i => L_i i s) (fun i _ => hfib i)
  have hfun : (fun v : D_tot.Place => localEulerFactor D_tot v ρ_tot s) =
      (fun v : D_tot.Place => ∏ i : ι,
        @Finset.prod _ _ _ (@Finset.univ _ (hfin_fib i v))
          (fun w => localEulerFactor (D_i i) w.1 (ρ_i i) s)) := by
    ext v
    obtain ⟨e, hconj⟩ := hlocal v
    let _ : ∀ i : ι, Fintype {w : (D_i i).Place // π i w = v} := fun i => hfin_fib i v
    have _ : ∀ p : (Σ i : ι, {w : (D_i i).Place // π i w = v}),
        FiniteDimensional ℂ (localInvSpace (D_i p.1) p.2.1 (ρ_i p.1)) :=
      fun p => localInvSpace_finiteDimensional (D_i p.1) p.2.1 (ρ_i p.1)
    have _ : FiniteDimensional ℂ (localInvSpace D_tot v ρ_tot) :=
      localInvSpace_finiteDimensional D_tot v ρ_tot
    let g_sig : (Σ i : ι, {w : (D_i i).Place // π i w = v}) → ℂ :=
      fun p => localEulerFactor (D_i p.1) p.2.1 (ρ_i p.1) s
    have hblk := localEulerFactor_cyclic_block_eq (D_tot.q v) (D_tot.hq v)
      (fun p : (Σ i : ι, {w : (D_i i).Place // π i w = v}) => f p.1 p.2.1)
      (fun p => localInvSpace (D_i p.1) p.2.1 (ρ_i p.1))
      (localFrobEndo D_tot v ρ_tot)
      (fun p => localFrobEndo (D_i p.1) p.2.1 (ρ_i p.1)) e hconj s
    have hsig_eq : localEulerFactor D_tot v ρ_tot s = ∏ p, g_sig p :=
      hblk.trans (Finset.prod_congr rfl fun p _ => by
        have hq_p : (D_tot.q v) ^ (f p.1 p.2.1) = (D_i p.1).q p.2.1 := by
          rw [hq_eq p.1 p.2.1, p.2.2]
        dsimp only [g_sig]
        unfold localEulerFactor
        rw [hq_p])
    exact hsig_eq.trans (Fintype.prod_sigma g_sig)
  rw [hfun]
  exact h2

/-- **Block 3 Theorem 2(b) (`virtual_quotient_order_cancel`):**
For virtual quotients (canceling before evaluating at zeros): if `N, D, Q : ℂ → ℂ`
are entire with `analyticOrderAt D 1 ≠ ⊤`, `analyticOrderAt Q 1 ≠ ⊤`, and `N s = Q s * D s` on
`Re s > 3/2`, then `N = fun s => Q s * D s` on all of `ℂ`, `analyticOrderAt N 1 ≠ ⊤`, and
`analyticOrderNatAt N 1 = analyticOrderNatAt Q 1 + analyticOrderNatAt D 1`. -/
theorem virtual_quotient_order_cancel (N D Q : ℂ → ℂ)
    (hN : AnalyticOnNhd ℂ N Set.univ)
    (hD : AnalyticOnNhd ℂ D Set.univ) (hD_ne : analyticOrderAt D 1 ≠ ⊤)
    (hQ : AnalyticOnNhd ℂ Q Set.univ) (hQ_ne : analyticOrderAt Q 1 ≠ ⊤)
    (heq : ∀ s : ℂ, (3 / 2 : ℝ) < s.re → N s = Q s * D s) :
    (∀ s : ℂ, N s = Q s * D s) ∧
    analyticOrderAt N 1 ≠ ⊤ ∧
    analyticOrderNatAt N 1 = analyticOrderNatAt Q 1 + analyticOrderNatAt D 1 := by
  have hfun : N = fun s => Q s * D s :=
    entire_eq_of_eq_on_halfPlane hN (hQ.mul hD) heq
  have hord : analyticOrderAt N 1 = analyticOrderAt Q 1 + analyticOrderAt D 1 := by
    rw [hfun]; exact analyticOrderAt_mul (hQ 1 trivial) (hD 1 trivial)
  have hN_ne : analyticOrderAt N 1 ≠ ⊤ := by
    rw [hord]; exact WithTop.add_ne_top.mpr ⟨hQ_ne, hD_ne⟩
  have hnat : analyticOrderNatAt N 1 = analyticOrderNatAt Q 1 + analyticOrderNatAt D 1 := by
    have hcast : ((analyticOrderNatAt N 1 : ℕ) : ENat) =
        ((analyticOrderNatAt Q 1 + analyticOrderNatAt D 1 : ℕ) : ENat) := by
      unfold analyticOrderNatAt
      rw [Nat.cast_add, ENat.natCast_toNat hN_ne, ENat.natCast_toNat hQ_ne,
        ENat.natCast_toNat hD_ne, hord]
    exact Nat.cast_injective hcast
  exact ⟨fun s => congrFun hfun s, hN_ne, hnat⟩

/-! ### Part 3: Proposition 3.1 Critical-Line Pole Removal from One-Sided Abel–Laplace Bounds -/

/-- Exact logarithmic derivative of a meromorphic local factor `F(u) = (u - u₀)^{-k} * g(u)` on a
punctured neighborhood of `u₀`. -/
private lemma eventually_neg_logDeriv_meromorphic
    (F g : ℂ → ℂ) (u₀ : ℂ) (k : ℕ)
    (hg : AnalyticAt ℂ g u₀) (hg0 : g u₀ ≠ 0)
    (hF : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, F u = (u - u₀) ^ (-(k : ℤ)) * g u) :
    ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ,
      -(deriv F u / F u) = (k : ℂ) / (u - u₀) - deriv g u / g u := by
  have hF_nhds : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ,
      F =ᶠ[nhds u] fun z => ((z - u₀) ^ k)⁻¹ * g z := by
    have h1 : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, F u = ((u - u₀) ^ k)⁻¹ * g u :=
      hF.mono fun u hu => by simpa [zpow_neg, zpow_natCast] using hu
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    filter_upwards [eventually_eventually_nhds.mpr h1] with u hu hne
    have hne_nhds : ∀ᶠ z in nhds u, z ≠ u₀ := isOpen_ne.mem_nhds hne
    filter_upwards [hu, hne_nhds] with z hz hzne
    exact hz hzne
  have hg_ana : ∀ᶠ u in nhds u₀, AnalyticAt ℂ g u := hg.eventually_analyticAt
  have hg_ne : ∀ᶠ u in nhds u₀, g u ≠ 0 := hg.continuousAt.eventually_ne hg0
  filter_upwards [hF_nhds, eventually_nhdsWithin_of_eventually_nhds hg_ana,
    eventually_nhdsWithin_of_eventually_nhds hg_ne, self_mem_nhdsWithin] with u hFu hgu hgun hne
  have hsub_ne : u - u₀ ≠ 0 := sub_ne_zero.mpr hne
  have hpow_ne : (u - u₀) ^ k ≠ 0 := pow_ne_zero k hsub_ne
  have hderiv_eq : deriv F u = deriv (fun z => ((z - u₀) ^ k)⁻¹ * g z) u := hFu.deriv_eq
  have hval_eq : F u = ((u - u₀) ^ k)⁻¹ * g u := hFu.self_of_nhds
  have h_sub : HasDerivAt (fun z : ℂ => z - u₀) 1 u := (hasDerivAt_id u).sub_const u₀
  have h_pow : HasDerivAt (fun z : ℂ => (z - u₀) ^ k) ((k : ℂ) * (u - u₀) ^ (k - 1) * 1) u :=
    h_sub.pow k
  have h_inv : HasDerivAt (fun z : ℂ => ((z - u₀) ^ k)⁻¹)
      (-((k : ℂ) * (u - u₀) ^ (k - 1) * 1) / ((u - u₀) ^ k) ^ 2) u :=
    h_pow.inv hpow_ne
  have h_g : HasDerivAt g (deriv g u) u := hgu.differentiableAt.hasDerivAt
  have h_mul := h_inv.mul h_g
  have h_deriv_mul : deriv (fun z => ((z - u₀) ^ k)⁻¹ * g z) u =
      -((k : ℂ) * (u - u₀) ^ (k - 1) * 1) / ((u - u₀) ^ k) ^ 2 * g u +
        ((u - u₀) ^ k)⁻¹ * deriv g u := h_mul.deriv
  rw [hderiv_eq, h_deriv_mul, hval_eq]
  cases k with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, inv_one, zero_mul, neg_zero, zero_div, one_mul,
      zero_add, zero_sub]
  | succ m =>
    simp only [Nat.add_sub_cancel, mul_one, pow_succ]
    field_simp [hsub_ne, pow_ne_zero m hsub_ne, hgun]
    ring

/-- **Block 3 Theorem 3(a) (`removable_pole_of_one_sided_logDeriv_bound`, Prop. 3.1 `TeX 961`):**
If `F` has meromorphic behavior `F u = (u - u₀)^{-k} * g u` (`g` analytic, `g u₀ ≠ 0`, `k : ℕ`) on
`𝓝[≠] u₀` and satisfies a one-sided Abel–Laplace bound
`∃ θ < 1, ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * Re(-(deriv F (u₀ + ε) / F (u₀ + ε))) ≤ θ`, then **`k = 0`**
and `F` agrees with the analytic function `g` on `𝓝[≠] u₀` (hence `AnalyticAt ℂ F u₀` if `F u₀ = g u₀`)! -/
theorem removable_pole_of_one_sided_logDeriv_bound
    (F g : ℂ → ℂ) (u₀ : ℂ) (k : ℕ)
    (hg : AnalyticAt ℂ g u₀) (hg0 : g u₀ ≠ 0)
    (hF : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, F u = (u - u₀) ^ (-(k : ℤ)) * g u)
    (hbound : ∃ θ : ℝ, θ < 1 ∧
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ε * (-(deriv F (u₀ + (ε : ℂ)) / F (u₀ + (ε : ℂ)))).re ≤ θ) :
    k = 0 ∧ (∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, F u = g u) ∧ (F u₀ = g u₀ → AnalyticAt ℂ F u₀) := by
  obtain ⟨θ, hθ, hε_bound⟩ := hbound
  have hlog := eventually_neg_logDeriv_meromorphic F g u₀ k hg hg0 hF
  have hmap_tend : Filter.Tendsto (fun ε : ℝ => u₀ + (ε : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin u₀ {u₀}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun ε : ℝ => u₀ + (ε : ℂ)) :=
        continuous_const.add Complex.continuous_ofReal
      have h0 : Filter.Tendsto (fun ε : ℝ => u₀ + (ε : ℂ)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (u₀ + ((0 : ℝ) : ℂ))) :=
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp [Set.mem_compl_iff, Complex.ofReal_eq_zero, ne_of_gt hε]
  have hlog_ε : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ε * (-(deriv F (u₀ + (ε : ℂ)) / F (u₀ + (ε : ℂ)))).re =
        (k : ℝ) - ε * (deriv g (u₀ + (ε : ℂ)) / g (u₀ + (ε : ℂ))).re := by
    filter_upwards [hmap_tend.eventually hlog, self_mem_nhdsWithin] with ε hε (hεpos : 0 < ε)
    have hεne : (ε : ℝ) ≠ 0 := ne_of_gt hεpos
    have hdiv : ((k : ℂ) / ((u₀ + (ε : ℂ)) - u₀)).re = (k : ℝ) / ε := by
      rw [add_sub_cancel_left]
      change ((k : ℝ) / (ε : ℝ) : ℂ).re = (k : ℝ) / ε
      simp
    rw [hε, Complex.sub_re, hdiv, mul_sub, mul_div_cancel₀ _ hεne]
  have hcont_g : ContinuousAt (fun z : ℂ => (deriv g z / g z).re) u₀ :=
    Complex.continuous_re.continuousAt.comp
      ((hg.deriv.continuousAt).div hg.continuousAt hg0)
  have htail_tend : Filter.Tendsto
      (fun ε : ℝ => ε * (deriv g (u₀ + (ε : ℂ)) / g (u₀ + (ε : ℂ))).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 : Filter.Tendsto (fun ε : ℝ => (deriv g (u₀ + (ε : ℂ)) / g (u₀ + (ε : ℂ))).re)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((deriv g u₀ / g u₀).re)) :=
      hcont_g.tendsto.comp (hmap_tend.mono_right nhdsWithin_le_nhds)
    simpa using h0.mul h1
  have hk_tend : Filter.Tendsto
      (fun ε : ℝ => ε * (-(deriv F (u₀ + (ε : ℂ)) / F (u₀ + (ε : ℂ)))).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (k : ℝ)) := by
    have hlim : Filter.Tendsto
        (fun ε : ℝ => (k : ℝ) - ε * (deriv g (u₀ + (ε : ℂ)) / g (u₀ + (ε : ℂ))).re)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((k : ℝ) - 0)) :=
      tendsto_const_nhds.sub htail_tend
    rw [sub_zero] at hlim
    exact hlim.congr' (hlog_ε.mono fun _ h => h.symm)
  have hk_le : (k : ℝ) ≤ θ := le_of_tendsto hk_tend hε_bound
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    linarith
  have hFg : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, F u = g u :=
    hF.mono fun u hu => by simpa [hk0] using hu
  refine ⟨hk0, hFg, fun hval => ?_⟩
  have heq_nhds : F =ᶠ[nhds u₀] g := by
    rw [eventually_nhdsWithin_iff] at hFg
    filter_upwards [hFg] with u hu
    by_cases h : u = u₀
    · subst h; exact hval
    · exact hu h
  exact hg.congr heq_nhds.symm

/-- **Block 3 Theorem 3(b) (`removable_pole_of_one_sided_logDeriv_const`):**
Constant upper-bound specialization: `∃ C, ∀ᶠ ε in 𝓝[>] 0, Re(-(F'/F)(u₀ + ε)) ≤ C` implies `k = 0`. -/
theorem removable_pole_of_one_sided_logDeriv_const
    (F g : ℂ → ℂ) (u₀ : ℂ) (k : ℕ)
    (hg : AnalyticAt ℂ g u₀) (hg0 : g u₀ ≠ 0)
    (hF : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, F u = (u - u₀) ^ (-(k : ℤ)) * g u)
    (hbound : ∃ C : ℝ, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (-(deriv F (u₀ + (ε : ℂ)) / F (u₀ + (ε : ℂ)))).re ≤ C) :
    k = 0 ∧ (∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, F u = g u) ∧ (F u₀ = g u₀ → AnalyticAt ℂ F u₀) := by
  obtain ⟨C, hC⟩ := hbound
  refine removable_pole_of_one_sided_logDeriv_bound F g u₀ k hg hg0 hF ⟨1 / 2, by norm_num, ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε * C ≤ 1 / 2 := by
    have htend : Filter.Tendsto (fun ε : ℝ => ε * C) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.mul (tendsto_const_nhds (x := C))
    exact (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => le_of_lt h
  filter_upwards [hC, hsmall, self_mem_nhdsWithin] with ε hε hεC (hpos : 0 < ε)
  exact (mul_le_mul_of_nonneg_left hε hpos.le).trans hεC

/-- **Block 3 Theorem 3(c) (`removable_pole_of_one_sided_norm_bound`):**
One-sided norm-bound version: `∃ C, ∀ᶠ ε in 𝓝[>] 0, ‖F (u₀ + ε)‖ ≤ C` implies `k = 0`. -/
theorem removable_pole_of_one_sided_norm_bound
    (F g : ℂ → ℂ) (u₀ : ℂ) (k : ℕ)
    (hg : AnalyticAt ℂ g u₀) (hg0 : g u₀ ≠ 0)
    (hF : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, F u = (u - u₀) ^ (-(k : ℤ)) * g u)
    (hbound : ∃ C : ℝ, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖F (u₀ + (ε : ℂ))‖ ≤ C) :
    k = 0 ∧ (∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, F u = g u) ∧ (F u₀ = g u₀ → AnalyticAt ℂ F u₀) := by
  obtain ⟨C, hC⟩ := hbound
  have hmap_tend : Filter.Tendsto (fun ε : ℝ => u₀ + (ε : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin u₀ {u₀}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun ε : ℝ => u₀ + (ε : ℂ)) :=
        continuous_const.add Complex.continuous_ofReal
      have h0 : Filter.Tendsto (fun ε : ℝ => u₀ + (ε : ℂ)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (u₀ + ((0 : ℝ) : ℂ))) :=
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp [Set.mem_compl_iff, Complex.ofReal_eq_zero, ne_of_gt hε]
  have hk0 : k = 0 := by
    by_contra hne
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hne
    have hnorm_g : Filter.Tendsto (fun ε : ℝ => ‖g (u₀ + (ε : ℂ))‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖g u₀‖) :=
      (hg.continuousAt.norm).tendsto.comp (hmap_tend.mono_right nhdsWithin_le_nhds)
    have hnorm_bound : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ‖g (u₀ + (ε : ℂ))‖ ≤ ε ^ k * C := by
      filter_upwards [hmap_tend.eventually hF, hC, self_mem_nhdsWithin] with ε hFε hCε (hpos : 0 < ε)
      have hpow_pos : 0 < ε ^ k := pow_pos hpos k
      have hnorm_eq : ‖F (u₀ + (ε : ℂ))‖ = (ε ^ k)⁻¹ * ‖g (u₀ + (ε : ℂ))‖ := by
        rw [hFε, add_sub_cancel_left, norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hpos.le]
      rw [hnorm_eq] at hCε
      have hmul := mul_le_mul_of_nonneg_left hCε hpow_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at hmul
    have hrhs_tend : Filter.Tendsto (fun ε : ℝ => ε ^ k * C) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hp : Filter.Tendsto (fun ε : ℝ => ε ^ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : Continuous (fun ε : ℝ => ε ^ k) := continuous_pow k
        have h0 : Filter.Tendsto (fun ε : ℝ => ε ^ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ k)) :=
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa [zero_pow hne] using h0
      simpa using hp.mul (tendsto_const_nhds (x := C))
    have hle : ‖g u₀‖ ≤ 0 := le_of_tendsto_of_tendsto hnorm_g hrhs_tend hnorm_bound
    exact not_lt_of_ge hle (norm_pos_iff.mpr hg0)
  have hFg : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, F u = g u :=
    hF.mono fun u hu => by simpa [hk0] using hu
  refine ⟨hk0, hFg, fun hval => ?_⟩
  have heq_nhds : F =ᶠ[nhds u₀] g := by
    rw [eventually_nhdsWithin_iff] at hFg
    filter_upwards [hFg] with u hu
    by_cases h : u = u₀
    · subst h; exact hval
    · exact hu h
  exact hg.congr heq_nhds.symm

/-- **Block 3 Theorem 3(d) (`prop_rm_completion_entire_of_logDeriv_bound`, Prop. 3.1 Full Gluing):**
Eliminates assumed critical-line analyticity `hcrit` from `prop_rm_completion_analytic_quotient`:
given meromorphicity at every critical-line point `Re u₀ = 1/2` (with removable limit when `k = 0`)
plus the one-sided Abel–Laplace log-derivative bound `ε * Re(-(C'/C)(u₀ + ε)) ≤ θ < 1`, deduces
`AnalyticOnNhd ℂ C Set.univ ∧ ∀ u, u.re ≠ 1/2 → C u ≠ 0`! -/
theorem prop_rm_completion_entire_of_logDeriv_bound
    (B C Cdual ε : ℂ → ℂ)
    (hCB : ∃ U : ℂ → ℂ, ∀ u : ℂ, 0 < u.re → AnalyticAt ℂ U u ∧ U u ≠ 0 ∧ C u = U u * B u)
    (hB : ∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ B u ∧ B u ≠ 0)
    (hfe : ∀ u : ℂ, C u = ε u * Cdual (1 - u))
    (hε : ∀ u : ℂ, AnalyticAt ℂ ε u ∧ ε u ≠ 0)
    (hCdual : ∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ Cdual u ∧ Cdual u ≠ 0)
    (hmero_crit : ∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) →
      ∃ (k : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g u₀ ∧ g u₀ ≠ 0 ∧
        (∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, C u = (u - u₀) ^ (-(k : ℤ)) * g u) ∧
        (k = 0 → C u₀ = g u₀))
    (hlog_crit : ∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) →
      ∃ θ : ℝ, θ < 1 ∧
        ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          δ * (-(deriv C (u₀ + (δ : ℂ)) / C (u₀ + (δ : ℂ)))).re ≤ θ) :
    AnalyticOnNhd ℂ C Set.univ ∧ ∀ u : ℂ, u.re ≠ (1 / 2 : ℝ) → C u ≠ 0 := by
  refine prop_rm_completion_analytic_quotient B C Cdual ε hCB hB hfe hε hCdual fun u₀ hu₀ => ?_
  obtain ⟨k, g, hg, hg0, hF, hrem⟩ := hmero_crit u₀ hu₀
  have hres := removable_pole_of_one_sided_logDeriv_bound C g u₀ k hg hg0 hF (hlog_crit u₀ hu₀)
  exact hres.2.2 (hrem hres.1)

/-- **Block 3 Theorem 3(e) (`nonneg_order_of_incomplete_logDeriv_bound`):**
Handles ANY integer meromorphic order `m : ℤ` (excluding negative poles `m < 0` while allowing
arbitrary zeros `m ≥ 0`!) and transfers the cited one-sided Abel–Laplace bound on the **INCOMPLETE**
`B` (`Re(-B'/B)`) to `C = U * B` via an analytic unit `U` (`U u₀ ≠ 0`, locally bounded `U'/U`),
returning a filled-in analytic germ `h` at `u₀` with `C =ᶠ[𝓝[≠] u₀] h`! -/
theorem nonneg_order_of_incomplete_logDeriv_bound
    (B C U g : ℂ → ℂ) (u₀ : ℂ) (m : ℤ)
    (hU : AnalyticAt ℂ U u₀) (hU0 : U u₀ ≠ 0)
    (hCB : ∀ᶠ u in nhds u₀, C u = U u * B u)
    (hg : AnalyticAt ℂ g u₀) (hg0 : g u₀ ≠ 0)
    (hC_mero : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, C u = (u - u₀) ^ m * g u)
    (hB_bound : ∃ θ : ℝ, θ < 1 ∧
      ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
        δ * (-(deriv B (u₀ + (δ : ℂ)) / B (u₀ + (δ : ℂ)))).re ≤ θ) :
    0 ≤ m ∧ ∃ h : ℂ → ℂ, AnalyticAt ℂ h u₀ ∧ (∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, C u = h u) := by
  have hm_ge : 0 ≤ m := by
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 < k ∧ m = -(k : ℤ) :=
      ⟨(-m).toNat, by omega, by omega⟩
    obtain ⟨θ, hθ, hδB⟩ := hB_bound
    have hC_pole : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, C u = (u - u₀) ^ (-(k : ℤ)) * g u := by
      simpa [hk.2] using hC_mero
    -- Transfer `Re(-B'/B)` bound to `Re(-C'/C)` via `C = U * B` (`U'/U` continuous at `u₀`).
    have hB_eq : ∀ᶠ u in nhds u₀, B u = (U u)⁻¹ * C u := by
      filter_upwards [hCB, hU.continuousAt.eventually_ne hU0] with u hcu hu0
      rw [hcu, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    have hC_ne : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, C u ≠ 0 := by
      filter_upwards [hC_pole, eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hg0),
        self_mem_nhdsWithin] with u hcu hgu (hne : u ≠ u₀)
      rw [hcu]; exact mul_ne_zero (zpow_ne_zero _ (sub_ne_zero.mpr hne)) hgu
    have hC_diff : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, DifferentiableAt ℂ C u := by
      have h1 : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, C =ᶠ[nhds u] fun z => ((z - u₀) ^ k)⁻¹ * g z := by
        have h2 : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, C u = ((u - u₀) ^ k)⁻¹ * g u :=
          hC_pole.mono fun u hu => by simpa [zpow_neg, zpow_natCast] using hu
        rw [eventually_nhdsWithin_iff] at h2 ⊢
        filter_upwards [eventually_eventually_nhds.mpr h2] with u hu hne
        filter_upwards [hu, isOpen_ne.mem_nhds hne] with z hz hzne
        exact hz hzne
      filter_upwards [h1, eventually_nhdsWithin_of_eventually_nhds hg.eventually_analyticAt,
        self_mem_nhdsWithin] with u hCu hgu (hne : u ≠ u₀)
      have hsub : DifferentiableAt ℂ (fun z : ℂ => z - u₀) u := (differentiableAt_id).sub_const u₀
      have hinv : DifferentiableAt ℂ (fun z : ℂ => ((z - u₀) ^ k)⁻¹) u :=
        (hsub.pow k).inv (pow_ne_zero k (sub_ne_zero.mpr hne))
      exact (hinv.mul hgu.differentiableAt).congr_of_eventuallyEq hCu
    have hlog_rel : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ,
        -(deriv C u / C u) = -(deriv B u / B u) - deriv U u / U u := by
      have hCB_loc : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, C =ᶠ[nhds u] fun z => U z * B z :=
        eventually_nhdsWithin_of_eventually_nhds (eventually_eventually_nhds.mpr hCB)
      have hB_loc : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, B =ᶠ[nhds u] fun z => (U z)⁻¹ * C z :=
        eventually_nhdsWithin_of_eventually_nhds (eventually_eventually_nhds.mpr hB_eq)
      filter_upwards [hCB_loc, hB_loc, hC_ne, hC_diff,
        eventually_nhdsWithin_of_eventually_nhds hU.eventually_analyticAt,
        eventually_nhdsWithin_of_eventually_nhds (hU.continuousAt.eventually_ne hU0)] with
          u hCBu hBu hCu_ne hCu_d hUu hUu_ne
      have hBu_d : DifferentiableAt ℂ B u :=
        ((hUu.differentiableAt.inv hUu_ne).mul hCu_d).congr_of_eventuallyEq hBu
      have hBu_ne : B u ≠ 0 := by
        intro h0
        have h1 : C u = U u * B u := hCBu.self_of_nhds
        rw [h0, mul_zero] at h1
        exact hCu_ne h1
      have hderiv : deriv C u = deriv U u * B u + U u * deriv B u := by
        rw [hCBu.deriv_eq]; exact (hUu.differentiableAt.hasDerivAt.mul hBu_d.hasDerivAt).deriv
      have hval : C u = U u * B u := hCBu.self_of_nhds
      rw [hderiv, hval]; field_simp [hUu_ne, hBu_ne]; ring
    have hmap_tend : Filter.Tendsto (fun δ : ℝ => u₀ + (δ : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin u₀ {u₀}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Filter.Tendsto (fun δ : ℝ => u₀ + (δ : ℂ)) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (u₀ + ((0 : ℝ) : ℂ))) :=
          ((continuous_const.add Complex.continuous_ofReal).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        simp [Set.mem_compl_iff, Complex.ofReal_eq_zero, ne_of_gt hδ]
    have hU_tend : Filter.Tendsto (fun δ : ℝ => δ * (-(deriv U (u₀ + (δ : ℂ)) / U (u₀ + (δ : ℂ)))).re)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun z : ℂ => (-(deriv U z / U z)).re) u₀ :=
        Complex.continuous_re.continuousAt.comp
          ((hU.deriv.continuousAt).div hU.continuousAt hU0).neg
      have h1 : Filter.Tendsto (fun δ : ℝ => (-(deriv U (u₀ + (δ : ℂ)) / U (u₀ + (δ : ℂ)))).re)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((-(deriv U u₀ / U u₀)).re)) :=
        hc.tendsto.comp (hmap_tend.mono_right nhdsWithin_le_nhds)
      have h0 : Filter.Tendsto (fun δ : ℝ => δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h0.mul h1
    have hC_bound : ∃ θ' : ℝ, θ' < 1 ∧ ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
        δ * (-(deriv C (u₀ + (δ : ℂ)) / C (u₀ + (δ : ℂ)))).re ≤ θ' := by
      refine ⟨(θ + 1) / 2, by linarith, ?_⟩
      have hU_small : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          δ * (-(deriv U (u₀ + (δ : ℂ)) / U (u₀ + (δ : ℂ)))).re < (1 - θ) / 2 :=
        hU_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (1 - θ) / 2))
      filter_upwards [hmap_tend.eventually hlog_rel, hδB, hU_small] with δ hrel hBδ hUδ
      rw [hrel, sub_eq_add_neg, Complex.add_re, mul_add]
      linarith
    have hk0 := (removable_pole_of_one_sided_logDeriv_bound C g u₀ k hg hg0 hC_pole hC_bound).1
    omega
  refine ⟨hm_ge, fun u => (u - u₀) ^ m.toNat * g u,
    ((analyticAt_id.sub analyticAt_const).pow m.toNat).mul hg, ?_⟩
  filter_upwards [hC_mero] with u hu
  have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_ge
  rw [hu, ← zpow_natCast, hm_eq]

/-- **Block 3 Theorem 3(f) (`prop_rm_completion_removable_extension`, Prop. 3.1 Full Removable Gluing):**
Constructs the filled-in entire function `C_ext : ℂ → ℂ` directly from the incomplete `Re(-B'/B)`
Abel–Laplace bound on `Re u = 1/2` and meromorphic order `m : ℤ` (allowing zeros and NOT assuming
`C` is already filled in at removable critical-line points), and
transfers the functional equation `C_ext u = ε u * Cdual (1 - u)` to ALL of `ℂ` whenever `Cdual`
is entire! -/
theorem prop_rm_completion_removable_extension
    (B C Cdual ε : ℂ → ℂ)
    (hCB : ∃ U : ℂ → ℂ, ∀ u : ℂ, 0 < u.re → AnalyticAt ℂ U u ∧ U u ≠ 0 ∧ C u = U u * B u)
    (hB : ∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ B u ∧ B u ≠ 0)
    (hfe : ∀ u : ℂ, u.re ≠ (1 / 2 : ℝ) → C u = ε u * Cdual (1 - u))
    (hε : ∀ u : ℂ, AnalyticAt ℂ ε u ∧ ε u ≠ 0)
    (hCdual : ∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ Cdual u ∧ Cdual u ≠ 0)
    (hmero_crit : ∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) →
      ∃ (m : ℤ) (g : ℂ → ℂ), AnalyticAt ℂ g u₀ ∧ g u₀ ≠ 0 ∧
        ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, C u = (u - u₀) ^ m * g u)
    (hB_log_crit : ∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) →
      ∃ θ : ℝ, θ < 1 ∧
        ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          δ * (-(deriv B (u₀ + (δ : ℂ)) / B (u₀ + (δ : ℂ)))).re ≤ θ) :
    ∃ C_ext : ℂ → ℂ,
      AnalyticOnNhd ℂ C_ext Set.univ ∧
      (∀ u : ℂ, u.re ≠ (1 / 2 : ℝ) → C_ext u = C u ∧ C_ext u ≠ 0) ∧
      (∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) → ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, C_ext u = C u) ∧
      (AnalyticOnNhd ℂ Cdual Set.univ → ∀ u : ℂ, C_ext u = ε u * Cdual (1 - u)) := by
  obtain ⟨U, hU⟩ := hCB
  have hgerm : ∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) →
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h u₀ ∧ ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, C u = h u := by
    intro u₀ hu₀
    obtain ⟨m, g, hg, hg0, hC_mero⟩ := hmero_crit u₀ hu₀
    have hpos : 0 < u₀.re := by linarith
    have hCB_nhds : ∀ᶠ u in nhds u₀, C u = U u * B u := by
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      exact Filter.eventually_of_mem (hopen.mem_nhds hpos) fun z hz => (hU z hz).2.2
    exact (nonneg_order_of_incomplete_logDeriv_bound B C U g u₀ m (hU u₀ hpos).1 (hU u₀ hpos).2.1
      hCB_nhds hg hg0 hC_mero (hB_log_crit u₀ hu₀)).2
  let C_ext : ℂ → ℂ := fun u =>
    if hu : u.re = (1 / 2 : ℝ) then (hgerm u hu).choose u else C u
  have hC_ext_off : ∀ u : ℂ, u.re ≠ (1 / 2 : ℝ) → C_ext u = C u := fun u hu => by
    simp only [C_ext, hu, ↓reduceDIte]
  -- Off the critical line `C_ext` agrees locally with `C`, hence is analytic & nonzero; on the
  -- critical line `C_ext` agrees on `𝓝 u₀` with the analytic germ `h`!
  have hC_ext_crit_nhds : ∀ (u₀ : ℂ) (hu₀ : u₀.re = (1 / 2 : ℝ)),
      C_ext =ᶠ[nhds u₀] (hgerm u₀ hu₀).choose := by
    intro u₀ hu₀
    set h := (hgerm u₀ hu₀).choose
    have hh_ana : AnalyticAt ℂ h u₀ := (hgerm u₀ hu₀).choose_spec.1
    have hh_eq : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ, C u = h u := (hgerm u₀ hu₀).choose_spec.2
    rw [eventually_nhdsWithin_iff] at hh_eq
    filter_upwards [eventually_eventually_nhds.mpr hh_eq, hh_ana.eventually_analyticAt] with u hu hhu
    by_cases hre : u.re = (1 / 2 : ℝ)
    · by_cases hueq : u = u₀
      · subst hueq; simp [C_ext, hre, h]
      · -- At a nearby critical-line point `u ≠ u₀`, its own germ `h'` agrees with `C = h` off `u`!
        set h' := (hgerm u hre).choose
        have hh'_ana : AnalyticAt ℂ h' u := (hgerm u hre).choose_spec.1
        have hh'_eq : ∀ᶠ z in nhdsWithin u {u}ᶜ, C z = h' z := (hgerm u hre).choose_spec.2
        have h_agree : ∀ᶠ z in nhdsWithin u {u}ᶜ, h' z = h z := by
          filter_upwards [hh'_eq, eventually_nhdsWithin_of_eventually_nhds hu,
            eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hueq)] with z hz1 hz2 hzne
          rw [← hz1, hz2 hzne]
        have hlim1 : Filter.Tendsto h' (nhdsWithin u {u}ᶜ) (nhds (h' u)) :=
          hh'_ana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Filter.Tendsto h (nhdsWithin u {u}ᶜ) (nhds (h u)) :=
          hhu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hnebot : Filter.NeBot (nhdsWithin u ({u}ᶜ : Set ℂ)) :=
          mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun ε hε =>
            ⟨u + ((ε / 2 : ℝ) : ℂ), by
              simp [Set.mem_compl_iff, Complex.ofReal_eq_zero, ne_of_gt hε],
              by
                rw [dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real,
                  Real.norm_of_nonneg (half_pos hε).le]
                linarith⟩
        have hval : h' u = h u := tendsto_nhds_unique (hlim1.congr' h_agree) hlim2
        simpa [C_ext, hre, h'] using hval
    · have hne : u ≠ u₀ := fun h => hre (h ▸ hu₀)
      simp only [C_ext, hre, ↓reduceDIte]
      exact hu.self_of_nhds hne
  have hana_ext : AnalyticOnNhd ℂ C_ext Set.univ := by
    intro u _
    by_cases hre : u.re = (1 / 2 : ℝ)
    · exact (hgerm u hre).choose_spec.1.congr (hC_ext_crit_nhds u hre).symm
    · rcases lt_or_gt_of_ne hre with hlt | hgt
      · have hopen : IsOpen {z : ℂ | z.re < (1 / 2 : ℝ)} := isOpen_lt Complex.continuous_re continuous_const
        have h1 : (1 / 2 : ℝ) < (1 - u).re := by simp; linarith
        have hana_rhs : AnalyticAt ℂ (fun z => ε z * Cdual (1 - z)) u :=
          (hε u).1.mul ((hCdual (1 - u) h1).1.comp (analyticAt_const.sub analyticAt_id))
        refine hana_rhs.congr (Filter.eventually_of_mem (hopen.mem_nhds hlt) fun z hz => ?_)
        have hzne : z.re ≠ (1 / 2 : ℝ) := ne_of_lt hz
        rw [hC_ext_off z hzne, hfe z hzne]
      · have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have hana_rhs : AnalyticAt ℂ (fun z => U z * B z) u :=
          (hU u (by linarith)).1.mul (hB u hgt).1
        refine hana_rhs.congr (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun z hz => ?_)
        have hzne : z.re ≠ (1 / 2 : ℝ) := ne_of_gt hz
        have hz0 : (0 : ℝ) < z.re := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hz
        rw [hC_ext_off z hzne, (hU z hz0).2.2]
  have hne_off : ∀ u : ℂ, u.re ≠ (1 / 2 : ℝ) → C_ext u = C u ∧ C_ext u ≠ 0 := by
    intro u hre
    refine ⟨hC_ext_off u hre, ?_⟩
    rw [hC_ext_off u hre]
    rcases lt_or_gt_of_ne hre with hlt | hgt
    · rw [hfe u hre]
      exact mul_ne_zero (hε u).2 (hCdual (1 - u) (by simp; linarith)).2
    · rw [(hU u (by linarith)).2.2]
      exact mul_ne_zero (hU u (by linarith)).2.1 (hB u hgt).2
  refine ⟨C_ext, hana_ext, hne_off, fun u₀ hu₀ => ?_, fun hCdual_ana u => ?_⟩
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hC_ext_crit_nhds u₀ hu₀),
      (hgerm u₀ hu₀).choose_spec.2] with z hz1 hz2
    exact hz1.trans hz2.symm
  · have h_rhs_ana : AnalyticOnNhd ℂ (fun z => ε z * Cdual (1 - z)) Set.univ := fun z _ =>
      (hε z).1.mul ((hCdual_ana (1 - z) trivial).comp (analyticAt_const.sub analyticAt_id))
    have heq_fn : C_ext = fun z => ε z * Cdual (1 - z) :=
      entire_eq_of_eq_on_halfPlane hana_ext h_rhs_ana fun z hz => by
        have hzne : z.re ≠ (1 / 2 : ℝ) := by linarith
        rw [hC_ext_off z hzne, hfe z hzne]
    exact congrFun heq_fn u

end BSDArtinCMRM.Proofs
