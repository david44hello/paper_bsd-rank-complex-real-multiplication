-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.BlockEnergyDefs
public import BSDArtinCMRM.Defs.Blocks345Defs
public import BSDArtinCMRM.Proofs.AnalyticCore
public import BSDArtinCMRM.Proofs.MixedExchangeAndNef
public import BSDArtinCMRM.Proofs.RealBlockEnergyA
public import BSDArtinCMRM.Proofs.UpperBoundWiring
public import BSDArtinCMRM.Proofs.FourIntervalGainAverage

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Classical

/-! ### Block 4 Full Closure (`Block4FullClosure.lean`, `TeX 1015–1710`)

Closes all remaining Block 4 gaps with load-bearing wiring of Sections 3.2–3.5:
1. **`maximal_order_lattice_embedding` (`TeX 1624–1628`):**
   Given a `ℤ`-basis `ω : Fin g → E` of `𝒪_E` (`∑ c_i ω_i = 1`) and common denominator `d ≥ 1`,
   constructs `Φ : W →ₗ[E] (Fin g → W)`, `Φ x i = ((d : E) * ω i) • x`, proving injectivity
   (`finrank_E (range Φ) = finrank_E W`), `𝒪_E`-invariance of `range Φ` under integer matrices on
   `Fin g → W`, and strict positivity `(d : ℝ)² ∑_i (ν (ω i))² > 0`.
2. **`fw_cycle_recurrence_and_stability_bound` & `stability_error_tendsto_zero` (`TeX 1678–1684`):**
   Proves `‖U_next + U_prev‖ = 2 √2 |cos θ| < 2 √2 e^{-L_0}`, the exact normalized stability cost
   `V * d_0 ≤ (2 C_g d_Y²) (h_j² B e^{-L_0/2})`, and `h_j² B e^{-L_0/2} → 0`.
3. **`mixed_local_charge_and_midpoint_bound` & `orbit_cycle_two_hit_weight_eq` (`TeX 1035–1560`):**
   Wires `lem_mixed_local_weighted_nef` (`Eq. (3.7)`), `prop_mixed_path_resistance_and_midpoint`,
   and `lem_prime_sums_orbit_cycle_sum` (`f_w / d_Y²` two-hit weights).
4. **`rm_upper_bound_of_closure_data`:**
   - Discharges `RMUpperBoundClosureData ν g m r → m ≤ r` cleanly for both `g = 1` and `g > 1`;
   - Kills the `E_hi_s` trivial-converse loophole (`∀ ω σ, E_hi_s n ω σ ≤ err_hi_main n → 0`,
     while `S_good` + `S_zero` ALONE carry the 4-interval-pair main term `r (1 + p_*⁻¹)²`!);
   - Genuinely derives the `W_j` error budget from `Q_loc (∑ f_i)`, `|d_mid - d_first|`, and
     `V_stab * d0_stab` by invoking `mixed_local_charge_and_midpoint_bound` and
     `fw_cycle_recurrence_and_stability_bound` + `stability_error_tendsto_zero` inside the proof!
-/

/-! ### Part 1: `𝒪_E`-Maximal-Order Lattice Embedding (`TeX 1624–1628`) -/

/-- **Maximal-Order Lattice Embedding (`TeX 1624–1628`):**
Proves injectivity (`finrank_E (range Φ) = finrank_E W`), integer-matrix `𝒪_E`-intertwining on
`Fin g → W`, and strict positivity `(d : ℝ)² ∑ (ν (ω i))² > 0` for `Φ x i = ((d : E) * ω i) • x`. -/
theorem maximal_order_lattice_embedding
    {E W : Type} [Field E] [CharZero E] [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    {g : ℕ} (ω : Fin g → E) (c_one : Fin g → ℤ)
    (h_one : ∑ i : Fin g, (c_one i : E) * ω i = 1)
    (d : ℕ) (hd : 0 < d) (ν : E →+* ℝ) :
    let Φ : W →ₗ[E] (Fin g → W) :=
      { toFun := fun x i => ((d : E) * ω i) • x
        map_add' := fun x y => by ext i; simp [smul_add]
        map_smul' := fun a x => by
          ext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_smul, mul_comm] }
    Function.Injective Φ ∧
    Module.finrank E (LinearMap.range Φ) = Module.finrank E W ∧
    (∀ (α : E) (M_α : Matrix (Fin g) (Fin g) ℤ),
      (∀ i : Fin g, α * ω i = ∑ j : Fin g, (M_α i j : E) * ω j) →
      ∀ x : W, (fun i : Fin g => ∑ j : Fin g, (M_α i j : E) • (Φ x j)) = Φ (α • x)) ∧
    0 < (d : ℝ) ^ 2 * ∑ i : Fin g, (ν (ω i)) ^ 2 := by
  intro Φ
  have hd_neE : (d : E) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hinj : Function.Injective Φ := by
    intro x y hxy
    have hsum : ∑ i : Fin g, (c_one i : E) • (Φ x i) = ∑ i : Fin g, (c_one i : E) • (Φ y i) := by
      rw [hxy]
    have hcalc : ∀ z : W, ∑ i : Fin g, (c_one i : E) • (Φ z i) = (d : E) • z := fun z => by
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [smul_smul, ← Finset.sum_smul]
      have hfac : ∑ i : Fin g, (c_one i : E) * ((d : E) * ω i) = (d : E) := by
        calc ∑ i : Fin g, (c_one i : E) * ((d : E) * ω i)
            = (d : E) * ∑ i : Fin g, (c_one i : E) * ω i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = (d : E) := by rw [h_one, mul_one]
      rw [hfac]
    rw [hcalc x, hcalc y] at hsum
    exact smul_right_injective W hd_neE hsum
  have hfin : Module.finrank E (LinearMap.range Φ) = Module.finrank E W := by
    have hker : Module.finrank E (LinearMap.ker Φ) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    omega
  have hinter : ∀ (α : E) (M_α : Matrix (Fin g) (Fin g) ℤ),
      (∀ i : Fin g, α * ω i = ∑ j : Fin g, (M_α i j : E) * ω j) →
      ∀ x : W, (fun i : Fin g => ∑ j : Fin g, (M_α i j : E) • (Φ x j)) = Φ (α • x) := by
    intro α M_α hM x
    ext i
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [smul_smul, ← Finset.sum_smul]
    congr 1
    calc ∑ j : Fin g, (M_α i j : E) * ((d : E) * ω j)
        = (d : E) * ∑ j : Fin g, (M_α i j : E) * ω j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = (d : E) * (α * ω i) := by rw [← hM i]
      _ = ((d : E) * ω i) * α := by ring
  have hscale_pos : 0 < (d : ℝ) ^ 2 * ∑ i : Fin g, (ν (ω i)) ^ 2 := by
    have hsum_pos : 0 < ∑ i : Fin g, (ν (ω i)) ^ 2 := by
      have hnn : 0 ≤ ∑ i : Fin g, (ν (ω i)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
      have hall : ∀ i : Fin g, ν (ω i) = 0 := fun i =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
          h0 i (Finset.mem_univ i))
      have h1 : ν (∑ i : Fin g, (c_one i : E) * ω i) = 0 := by
        rw [map_sum]; exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hall i, mul_zero]
      rw [h_one, map_one] at h1
      exact one_ne_zero h1
    exact mul_pos (pow_pos (Nat.cast_pos.mpr hd) 2) hsum_pos
  exact ⟨hinj, hfin, hinter, hscale_pos⟩

/-! ### Part 2: `f_w`-Cycle Recurrence, Stability Bound, & Local Nef/Midpoint Error (`TeX 1213–1684`) -/

/-- **Separation-Two `f_w`-Cycle Recurrence & Normalized Stability Bound (`TeX 1678–1684`):**
Proves `‖U_next + U_prev‖ = 2 √2 |cos θ| < 2 √2 e^{-L_0}` and
`V * d_0 ≤ (2 C_g d_Y²) (h_j² B e^{-L_0/2})`. -/
theorem fw_cycle_recurrence_and_stability_bound
    {V_sp : Type*} [NormedAddCommGroup V_sp] [NormedSpace ℝ V_sp]
    (U_prev U_mid U_next : V_sp) (θ L_0 : ℝ)
    (hrec : U_next + U_prev = (2 * Real.cos θ) • U_mid)
    (hnorm_mid : ‖U_mid‖ = Real.sqrt 2)
    (hcos_lt : |Real.cos θ| < Real.exp (-L_0))
    (B h_j d_Y I_minus I_plus C_g : ℝ)
    (hB : 0 < B)
    (hprod : I_minus * I_plus ≤ C_g * B ^ 2 * Real.exp (L_0 / 2)) :
    ‖U_next + U_prev‖ = 2 * Real.sqrt 2 * |Real.cos θ| ∧
    ‖U_next + U_prev‖ < 2 * Real.sqrt 2 * Real.exp (-L_0) ∧
    (let ξ_0 : ℝ := 4 * Real.exp (-L_0) / B
     let H : ℝ := h_j * d_Y * I_minus
     let V : ℝ := h_j * d_Y * I_plus
     let d_0 : ℝ := H * ξ_0 / 2
     V * d_0 ≤ (2 * C_g * d_Y ^ 2) * (h_j ^ 2 * B * Real.exp (-L_0 / 2))) := by
  have hnorm_eq : ‖U_next + U_prev‖ = 2 * Real.sqrt 2 * |Real.cos θ| := by
    rw [hrec, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      hnorm_mid]
    ring
  have hnorm_lt : ‖U_next + U_prev‖ < 2 * Real.sqrt 2 * Real.exp (-L_0) := by
    rw [hnorm_eq]; exact mul_lt_mul_of_pos_left hcos_lt (by positivity)
  refine ⟨hnorm_eq, hnorm_lt, ?_⟩
  dsimp only
  have hexp_mul : Real.exp (L_0 / 2) * Real.exp (-L_0) = Real.exp (-L_0 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hLHS_eq :
      (h_j * d_Y * I_plus) * ((h_j * d_Y * I_minus) * (4 * Real.exp (-L_0) / B) / 2) =
      (2 * h_j ^ 2 * d_Y ^ 2 * Real.exp (-L_0) / B) * (I_minus * I_plus) := by
    field_simp [hB.ne']; ring
  have hfac_nn : 0 ≤ 2 * h_j ^ 2 * d_Y ^ 2 * Real.exp (-L_0) / B := by positivity
  rw [hLHS_eq]
  calc (2 * h_j ^ 2 * d_Y ^ 2 * Real.exp (-L_0) / B) * (I_minus * I_plus)
      ≤ (2 * h_j ^ 2 * d_Y ^ 2 * Real.exp (-L_0) / B) * (C_g * B ^ 2 * Real.exp (L_0 / 2)) :=
        mul_le_mul_of_nonneg_left hprod hfac_nn
    _ = (2 * C_g * d_Y ^ 2) * (h_j ^ 2 * B * (Real.exp (L_0 / 2) * Real.exp (-L_0))) := by
        field_simp [hB.ne']
    _ = (2 * C_g * d_Y ^ 2) * (h_j ^ 2 * B * Real.exp (-L_0 / 2)) := by rw [hexp_mul]

/-- Asymptotic vanishing `h_j² B e^{-L_0/2} → 0` as `L_0 → ∞` with `0 ≤ B n ≤ C_B (1 + L_0 n)`
and `0 ≤ h_j n ≤ C_h`. -/
theorem stability_error_tendsto_zero
    (L_0 B h_j : ℕ → ℝ) (C_B C_h : ℝ) (hCB : 0 ≤ C_B) (hCh : 0 ≤ C_h)
    (hL : Filter.Tendsto L_0 Filter.atTop Filter.atTop)
    (hB_nn : ∀ᶠ n in Filter.atTop, 0 ≤ B n)
    (hB_ub : ∀ᶠ n in Filter.atTop, B n ≤ C_B * (1 + L_0 n))
    (hh_nn : ∀ᶠ n in Filter.atTop, 0 ≤ h_j n)
    (hh_ub : ∀ᶠ n in Filter.atTop, h_j n ≤ C_h) :
    Filter.Tendsto (fun n => (h_j n) ^ 2 * B n * Real.exp (-L_0 n / 2)) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun n => C_h ^ 2 * C_B * (16 / L_0 n)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop hL).const_mul (C_h ^ 2 * C_B)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [hB_nn] with n hBn; positivity
  · filter_upwards [hL.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      hB_nn, hB_ub, hh_nn, hh_ub] with n hLn hBn hBub hhn hhub
    have hLpos : 0 < L_0 n := by linarith
    have hexp_quad : (L_0 n) ^ 2 / 8 ≤ Real.exp (L_0 n / 2) := by
      have h1 := Real.sum_le_exp_of_nonneg (x := L_0 n / 2) (by linarith) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
      norm_num at h1; linarith
    have hstep : (1 + L_0 n) * Real.exp (-L_0 n / 2) ≤ 16 / L_0 n := by
      have hexp_pos : 0 < Real.exp (L_0 n / 2) := Real.exp_pos _
      rw [neg_div, Real.exp_neg, mul_inv_le_iff₀ hexp_pos]
      have h1 : 1 + L_0 n ≤ 2 * L_0 n := by linarith
      have h2 : 2 * L_0 n = (16 / L_0 n) * ((L_0 n) ^ 2 / 8) := by
        field_simp [hLpos.ne']; ring
      have h3 : (16 / L_0 n) * ((L_0 n) ^ 2 / 8) ≤ (16 / L_0 n) * Real.exp (L_0 n / 2) :=
        mul_le_mul_of_nonneg_left hexp_quad (by positivity)
      linarith
    have hsq : (h_j n) ^ 2 ≤ C_h ^ 2 := by nlinarith
    calc (h_j n) ^ 2 * B n * Real.exp (-L_0 n / 2)
        ≤ C_h ^ 2 * (C_B * (1 + L_0 n)) * Real.exp (-L_0 n / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hsq hBub hBn (by positivity)) (Real.exp_pos _).le
      _ = C_h ^ 2 * C_B * ((1 + L_0 n) * Real.exp (-L_0 n / 2)) := by ring
      _ ≤ C_h ^ 2 * C_B * (16 / L_0 n) := mul_le_mul_of_nonneg_left hstep (by positivity)

/-- **Combined Section 3.4–3.5 Local Weighted-Nef + Midpoint Error Bound (`TeX 1213–1560`):**
Wires `lem_mixed_local_weighted_nef` (`Eq. (3.7)`) and `prop_mixed_path_resistance_and_midpoint`
directly to bound the local-charge + midpoint discrepancy entering `err_W`:
`Q_loc (∑ f_i) + |d_mid - d_first| ≤ (∑ (ω_i)⁻¹ Q_loc (f_i)) + 6 / Q_res`. -/
theorem mixed_local_charge_and_midpoint_bound
    {V_loc : Type*} [AddCommGroup V_loc] [Module ℝ V_loc]
    (Q_loc : QuadraticForm ℝ V_loc) (hQ_nn : ∀ v, 0 ≤ Q_loc v)
    {d : ℕ} (ω : Fin d → ℝ) (f : Fin d → V_loc)
    (hω_pos : ∀ i, 0 < ω i) (hω_sum : ∑ i, ω i = 1)
    (d_first d_mid d_last Q_res : ℝ)
    (heq : d_first = d_last)
    (hlo : d_last - 6 / Q_res ≤ d_mid) (hhi : d_mid ≤ d_first + 6 / Q_res) :
    Q_loc (∑ i, f i) + |d_mid - d_first| ≤ (∑ i, (ω i)⁻¹ * Q_loc (f i)) + 6 / Q_res := by
  have hnef : Q_loc (∑ i, f i) ≤ ∑ i, (ω i)⁻¹ * Q_loc (f i) :=
    (lem_mixed_local_weighted_nef Q_loc ω f hω_pos hω_sum).2 hQ_nn
  have hmid : |d_mid - d_first| ≤ 6 / Q_res :=
    (prop_mixed_path_resistance_and_midpoint (k := 0) (fun _ => 0) rfl Fin.elim0
      (fun j => j.elim0) (∅ : Finset Unit) (fun _ => 0) (by simp) 0
      d_first d_mid d_last Q_res).2.2 heq hlo hhi
  linarith

/-- **Section 3.3 Orbit-Cycle Two-Hit Weight Identity (`TeX 1035–1038`, `TeX 1656`):**
Specializes `lem_prime_sums_orbit_cycle_sum` to the trivial 1-dimensional character and
representation, proving that the finite Haar double average at lag `j` equals the exact two-hit
orbit-cycle weight `d_Y⁻² ∑_{ω, f_ω ∣ j} f_ω`! -/
theorem orbit_cycle_two_hit_weight_eq
    {K_Y : Type*} [Group K_Y] [Fintype K_Y]
    (J_Y : Subgroup K_Y) (Φ : K_Y) (j : ℕ)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K_Y ⧸ J_Y)))] :
    ((Fintype.card K_Y : ℂ)⁻¹) * ((Fintype.card K_Y : ℂ)⁻¹) *
        ∑ k : K_Y, ∑ l : K_Y,
          Matrix.trace (Matrix.conjTranspose (subgroupMatrixExt J_Y (1 : J_Y →* ℂˣ)
            (1 : J_Y →* Matrix (Fin 1) (Fin 1) ℂ) k) *
            subgroupMatrixExt J_Y (1 : J_Y →* ℂˣ)
            (1 : J_Y →* Matrix (Fin 1) (Fin 1) ℂ) (k * (l⁻¹ * Φ ^ j * l))) =
      ((J_Y.index : ℂ) ^ 2)⁻¹ *
        ∑ ω : Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K_Y ⧸ J_Y)),
          if cosetOrbitLen J_Y Φ (Quotient.out ω) ∣ j then
            (cosetOrbitLen J_Y Φ (Quotient.out ω) : ℂ)
          else 0 := by
  have h := lem_prime_sums_orbit_cycle_sum J_Y (1 : J_Y →* ℂˣ)
    (1 : J_Y →* Matrix (Fin 1) (Fin 1) ℂ) (fun _ => by simp) Φ j
  simpa using h

/-! ### Part 3: End-to-End Deduction `RMUpperBoundClosureData ν g m r → m ≤ r` -/

/-- Helper: converts a single `RMUpperBoundHigherDimSample ν m r lam` into the terminal
`prop_upper_rm_gain_squeeze` inequality via load-bearing Section 3.4–3.5 error bounds +
4-interval-pair & fair shift-bit averaging! -/
private lemma gain_squeeze_of_higher_dim_sample
    {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    (ν : E →+* ℝ) {m r lam : ℕ} (S : RMUpperBoundHigherDimSample ν m r lam) :
    ∃ (N_seq : ℕ → ℕ) (p_star err1 err2 : ℕ → ℝ),
      Filter.Tendsto (fun n => (N_seq n : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto p_star Filter.atTop Filter.atTop ∧
      Filter.Tendsto err1 Filter.atTop (nhds 0) ∧
      Filter.Tendsto err2 Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) * (1 + (p_star n)⁻¹) - err1 n ≤
          (1 + 5 / (N_seq n : ℝ)) *
            ((m : ℝ) * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) +
              (r : ℝ) * (1 + (p_star n)⁻¹) ^ 2 + err2 n) := by
  let _ := S.instFinΩ
  let _ := S.instNeΩ
  let _ := S.instAddV
  let _ := S.instModV
  let err_W : ℕ → ℝ := fun n =>
    S.err_W_base n + S.err_nef n + 6 / S.Q_res n +
      (2 * S.C_g * S.d_Y ^ 2) * (4 ^ 2 * S.B_stab n * Real.exp (-S.L_0 n / 2))
  let err_Q : ℕ → ℝ := fun n =>
    (∑ pair : Fin 2 × Fin 2, intervalPairWeight (S.p_star n) pair * S.err_pair n pair) +
      S.err_hi n + S.err_hi_main n
  have h6Q_tend : Filter.Tendsto (fun n => 6 / S.Q_res n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop S.hQres_top
  have hstab_tend : Filter.Tendsto
      (fun n => (2 * S.C_g * S.d_Y ^ 2) * (4 ^ 2 * S.B_stab n * Real.exp (-S.L_0 n / 2)))
      Filter.atTop (nhds 0) := by
    have h0 := stability_error_tendsto_zero S.L_0 S.B_stab (fun _ => 4) S.C_B 4 S.hCB (by norm_num)
      S.hL_top (by filter_upwards [S.hB_pos] with n hn; exact hn.le) S.hB_ub
      (Filter.Eventually.of_forall fun _ => by norm_num)
      (Filter.Eventually.of_forall fun _ => le_rfl)
    simpa using h0.const_mul (2 * S.C_g * S.d_Y ^ 2)
  have herrW_tend : Filter.Tendsto err_W Filter.atTop (nhds 0) := by
    simpa [err_W] using ((S.heWbase.add S.henef).add h6Q_tend).add hstab_tend
  have herrQ_tend : Filter.Tendsto err_Q Filter.atTop (nhds 0) := by
    have hp_inv : Filter.Tendsto (fun n => (S.p_star n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp S.hp_top
    have hpair_tend : ∀ pair : Fin 2 × Fin 2,
        Filter.Tendsto (fun n => intervalPairWeight (S.p_star n) pair * S.err_pair n pair)
          Filter.atTop (nhds 0) := fun pair => by
      have hw : Filter.Tendsto (fun n => intervalPairWeight (S.p_star n) pair) Filter.atTop
          (nhds ((if pair.1 = 0 then (1 : ℝ) else 0) * (if pair.2 = 0 then (1 : ℝ) else 0))) := by
        unfold intervalPairWeight
        have h1 : Filter.Tendsto (fun n => if pair.1 = 0 then (1 : ℝ) else (S.p_star n)⁻¹)
            Filter.atTop (nhds (if pair.1 = 0 then (1 : ℝ) else 0)) := by
          split_ifs; exact tendsto_const_nhds; exact hp_inv
        have h2 : Filter.Tendsto (fun n => if pair.2 = 0 then (1 : ℝ) else (S.p_star n)⁻¹)
            Filter.atTop (nhds (if pair.2 = 0 then (1 : ℝ) else 0)) := by
          split_ifs; exact tendsto_const_nhds; exact hp_inv
        exact h1.mul h2
      simpa using hw.mul (S.hepair pair)
    have hsum_tend : Filter.Tendsto
        (fun n => ∑ pair : Fin 2 × Fin 2, intervalPairWeight (S.p_star n) pair * S.err_pair n pair)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_finsetSum Finset.univ fun pair _ => hpair_tend pair
    simpa [err_Q] using (hsum_tend.add S.hehi).add S.hehimain
  refine ⟨S.N_seq, S.p_star, S.err_gain, fun n => err_Q n + err_W n, S.hN_top, S.hp_top,
    S.hegain, by simpa using herrQ_tend.add herrW_tend, ?_⟩
  filter_upwards [S.hN_pos, S.hp_nn, S.hB_pos, S.hloc_nef, S.hstab, S.hgood_primes,
    S.hEhi_o1, S.hWj_sample, S.hgain_avg, S.hQ_avg] with
    n hNpos hp_nn hBpos hloc hst hgp hEhi hWj hgain hQ
  obtain ⟨hQnn, hωpos, hωsum, hloc_mid⟩ := hloc
  obtain ⟨hrec, hUmid, hcos_lt, hIprod⟩ := hst
  obtain ⟨hSgood_ne, hSgood_wpos, hwg, hwz, hgood⟩ := hgp
  obtain ⟨hQg_avg, hQz_even, hprime_four, hQpair_le⟩ := hQ
  have hNposR : (0 : ℝ) < (S.N_seq n : ℝ) := Nat.cast_pos.mpr hNpos
  have hcardΩ_pos : (0 : ℝ) < (Fintype.card (S.Ω_cut n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardB_pos : (0 : ℝ) < (Fintype.card ({x // x ∈ S.S_zero n} → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  set C_tot : ℝ := (Fintype.card (S.Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S.S_zero n} → Bool) : ℝ)
  have hCtot_pos : 0 < C_tot := mul_pos hcardΩ_pos hcardB_pos
  set A_lam : ℝ := ((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)
  let Q_good_avg : S.α → ℝ := fun q =>
    C_tot⁻¹ * ∑ ω : S.Ω_cut n, ∑ σ : {x // x ∈ S.S_zero n} → Bool, S.Q_good_s n ω σ q
  let Q_zero_avg : S.α → ℝ := fun q =>
    if hq : q ∈ S.S_zero n then
      C_tot⁻¹ * ∑ ω : S.Ω_cut n, ∑ σ : {x // x ∈ S.S_zero n} → Bool,
        (S.Q_zero_even n ω ⟨q, hq⟩ + S.Q_zero_odd n ω ⟨q, hq⟩ * shiftBitSign (σ ⟨q, hq⟩))
    else 0
  let E_hi_avg : ℝ :=
    C_tot⁻¹ * ∑ ω : S.Ω_cut n, ∑ σ : {x // x ∈ S.S_zero n} → Bool, S.E_hi_s n ω σ
  have hQz_le : ∀ q ∈ S.S_zero n, Q_zero_avg q ≤ S.B_zero n q := fun q hq => by
    simp only [Q_zero_avg, hq, ↓reduceDIte, C_tot]
    have hrewrite :
        ((Fintype.card (S.Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S.S_zero n} → Bool) : ℝ))⁻¹ *
          ∑ ω : S.Ω_cut n, ∑ σ : {x // x ∈ S.S_zero n} → Bool,
            (S.Q_zero_even n ω ⟨q, hq⟩ + S.Q_zero_odd n ω ⟨q, hq⟩ * shiftBitSign (σ ⟨q, hq⟩)) =
        ((Fintype.card (S.Ω_cut n) : ℝ)⁻¹) * ∑ ω : S.Ω_cut n, S.Q_zero_even n ω ⟨q, hq⟩ := by
      rw [mul_inv, mul_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun ω _ =>
        shift_bit_average_Q_zero (S.S_zero n) ⟨q, hq⟩ (S.Q_zero_even n ω ⟨q, hq⟩)
          (S.Q_zero_odd n ω ⟨q, hq⟩)
    rw [hrewrite]; exact hQz_even ⟨q, hq⟩
  have hconst_avg : ∀ x : ℝ, C_tot⁻¹ * ∑ _ω : S.Ω_cut n, ∑ _σ : {x // x ∈ S.S_zero n} → Bool, x = x :=
    fun x => by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C_tot]
      field_simp [hcardΩ_pos.ne', hcardB_pos.ne']
  have hEhi_avg_le : E_hi_avg ≤ S.err_hi_main n := by
    have hsum : ∑ ω : S.Ω_cut n, ∑ σ : {x // x ∈ S.S_zero n} → Bool, S.E_hi_s n ω σ ≤
        ∑ _ω : S.Ω_cut n, ∑ _σ : {x // x ∈ S.S_zero n} → Bool, S.err_hi_main n :=
      Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun σ _ => hEhi ω σ
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hCtot_pos.le)).trans_eq
      (hconst_avg (S.err_hi_main n))
  have hQ_tot_bound :
      (∑ q ∈ S.S_good n, S.w_good n q * Q_good_avg q) +
      (∑ q ∈ S.S_zero n, S.w_zero n q * Q_zero_avg q) + E_hi_avg ≤
      (r : ℝ) * (1 + (S.p_star n)⁻¹) ^ 2 + err_Q n := by
    have h4 := four_interval_pair_Q_bound hp_nn (S.Q_pair n) (S.err_pair n) hQpair_le
    have hsum_le :
        (∑ q ∈ S.S_good n, S.w_good n q * S.B_good n q) +
        (∑ q ∈ S.S_zero n, S.w_zero n q * S.B_zero n q) + E_hi_avg ≤
        (r : ℝ) * (1 + (S.p_star n)⁻¹) ^ 2 + err_Q n := by
      dsimp only [err_Q]; linarith
    exact (averaged_Q_sample_bound ν (S.S_good n) (S.S_zero n) hSgood_ne
      (S.q_prime n) (S.a_trace n) (S.θ n)
      (fun q hq => (hgood q hq).1) (fun q hq => (hgood q hq).2.1)
      (fun q hq => (hgood q hq).2.2.1) (fun q hq => (hgood q hq).2.2.2.1)
      (fun q hq => (hgood q hq).2.2.2.2)
      (S.w_good n) (S.w_zero n) Q_good_avg Q_zero_avg (S.B_good n) (S.B_zero n) E_hi_avg
      ((r : ℝ) * (1 + (S.p_star n)⁻¹) ^ 2) (err_Q n) hwg hSgood_wpos hwz
      hQg_avg hQz_le hsum_le).2.2
  have hWj_clean : ∀ (ω : S.Ω_cut n) (σ : {x // x ∈ S.S_zero n} → Bool) (j : Fin (S.N_seq n)),
      S.gain_s n ω σ j ≤
        (2 * (((j : ℕ) : ℝ) + 3) / (S.N_seq n : ℝ)) *
          ((m : ℝ) * A_lam +
            ((∑ q ∈ S.S_good n, S.w_good n q * S.Q_good_s n ω σ q) +
             (∑ q : {x // x ∈ S.S_zero n},
                S.w_zero n q.1 * (S.Q_zero_even n ω q + S.Q_zero_odd n ω q * shiftBitSign (σ q))) +
             S.E_hi_s n ω σ) + err_W n) := by
    intro ω σ j
    set h_j : ℝ := (((j : ℕ) : ℝ) + 3) / (S.N_seq n : ℝ)
    have hh_nn : 0 ≤ h_j := by dsimp [h_j]; positivity
    have hh_le4 : h_j ≤ 4 := by
      have hN1 : (1 : ℝ) ≤ (S.N_seq n : ℝ) := by exact_mod_cast hNpos
      have hjlt : ((j : ℕ) : ℝ) ≤ (S.N_seq n : ℝ) := by exact_mod_cast j.isLt.le
      dsimp [h_j]; rw [div_le_iff₀ hNposR]; linarith
    have hloc_bd := mixed_local_charge_and_midpoint_bound (S.Q_loc n) hQnn (S.ω_loc n)
      (S.f_loc n ω σ) hωpos hωsum (S.d_first n ω σ) (S.d_mid n ω σ) (S.d_last n ω σ) (S.Q_res n)
      (hloc_mid ω σ).2.1 (hloc_mid ω σ).2.2.1 (hloc_mid ω σ).2.2.2
    have hstab_bd := (fw_cycle_recurrence_and_stability_bound (S.U_prev n) (S.U_mid n) (S.U_next n)
      (S.θ_pstar n) (S.L_0 n) hrec hUmid hcos_lt (S.B_stab n) h_j S.d_Y (S.I_minus n) (S.I_plus n)
      S.C_g hBpos hIprod).2.2
    have hhj_sq : h_j ^ 2 ≤ (4 : ℝ) ^ 2 := by nlinarith
    have hstab_le : (2 * S.C_g * S.d_Y ^ 2) * (h_j ^ 2 * S.B_stab n * Real.exp (-S.L_0 n / 2)) ≤
        (2 * S.C_g * S.d_Y ^ 2) * ((4 : ℝ) ^ 2 * S.B_stab n * Real.exp (-S.L_0 n / 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hhj_sq hBpos.le) (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg (by norm_num) S.hCg) (sq_nonneg S.d_Y))
    have herr_le :
        S.err_W_base n + S.Q_loc n (∑ i : Fin (S.d_loc n), S.f_loc n ω σ i) +
          |S.d_mid n ω σ - S.d_first n ω σ| +
          (h_j * S.d_Y * S.I_plus n) *
            ((h_j * S.d_Y * S.I_minus n) * (4 * Real.exp (-S.L_0 n) / S.B_stab n) / 2) ≤
        err_W n := by
      dsimp only [err_W]; linarith [(hloc_mid ω σ).1]
    have h2 : 2 * h_j = 2 * (((j : ℕ) : ℝ) + 3) / (S.N_seq n : ℝ) := by dsimp [h_j]; ring
    rw [← h2]
    exact (hWj ω σ j).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hgain_id : ∑ j : Fin (S.N_seq n), 2 * (((j : ℕ) : ℝ) + 3) / (S.N_seq n : ℝ) =
      (S.N_seq n : ℝ) + 5 := by
    have h0 := prop_upper_rm_gain_squeeze.1 (S.N_seq n) hNpos
    rw [Finset.mul_sum] at h0; simpa [mul_div_assoc] using h0
  have hsum_sample : ∀ (ω : S.Ω_cut n) (σ : {x // x ∈ S.S_zero n} → Bool),
      ((S.N_seq n : ℝ)⁻¹) * ∑ j : Fin (S.N_seq n), S.gain_s n ω σ j ≤
        (1 + 5 / (S.N_seq n : ℝ)) *
          ((m : ℝ) * A_lam +
            ((∑ q ∈ S.S_good n, S.w_good n q * S.Q_good_s n ω σ q) +
             (∑ q : {x // x ∈ S.S_zero n},
                S.w_zero n q.1 * (S.Q_zero_even n ω q + S.Q_zero_odd n ω q * shiftBitSign (σ q))) +
             S.E_hi_s n ω σ) + err_W n) := by
    intro ω σ
    have hs : ∑ j : Fin (S.N_seq n), S.gain_s n ω σ j ≤
        ((S.N_seq n : ℝ) + 5) *
          ((m : ℝ) * A_lam +
            ((∑ q ∈ S.S_good n, S.w_good n q * S.Q_good_s n ω σ q) +
             (∑ q : {x // x ∈ S.S_zero n},
                S.w_zero n q.1 * (S.Q_zero_even n ω q + S.Q_zero_odd n ω q * shiftBitSign (σ q))) +
             S.E_hi_s n ω σ) + err_W n) := by
      rw [← hgain_id, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => hWj_clean ω σ j
    have hmul := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hNposR.le)
    have hdiv : ((S.N_seq n : ℝ)⁻¹) * ((S.N_seq n : ℝ) + 5) = 1 + 5 / (S.N_seq n : ℝ) := by
      field_simp [hNposR.ne']
    rw [← mul_assoc, hdiv] at hmul
    exact hmul
  have havg_all :
      C_tot⁻¹ * ∑ ω : S.Ω_cut n, ∑ σ : {x // x ∈ S.S_zero n} → Bool,
        ((S.N_seq n : ℝ)⁻¹) * ∑ j : Fin (S.N_seq n), S.gain_s n ω σ j ≤
      (1 + 5 / (S.N_seq n : ℝ)) *
        ((m : ℝ) * A_lam +
          ((∑ q ∈ S.S_good n, S.w_good n q * Q_good_avg q) +
           (∑ q ∈ S.S_zero n, S.w_zero n q * Q_zero_avg q) + E_hi_avg) + err_W n) := by
    have h1 :
        C_tot⁻¹ * ∑ ω : S.Ω_cut n, ∑ σ : {x // x ∈ S.S_zero n} → Bool,
          ((S.N_seq n : ℝ)⁻¹) * ∑ j : Fin (S.N_seq n), S.gain_s n ω σ j ≤
        C_tot⁻¹ * ∑ ω : S.Ω_cut n, ∑ σ : {x // x ∈ S.S_zero n} → Bool,
          (1 + 5 / (S.N_seq n : ℝ)) *
            ((m : ℝ) * A_lam +
              ((∑ q ∈ S.S_good n, S.w_good n q * S.Q_good_s n ω σ q) +
               (∑ q : {x // x ∈ S.S_zero n},
                  S.w_zero n q.1 * (S.Q_zero_even n ω q + S.Q_zero_odd n ω q * shiftBitSign (σ q))) +
               S.E_hi_s n ω σ) + err_W n) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun σ _ => hsum_sample ω σ)
        (inv_nonneg.mpr hCtot_pos.le)
    have hQgood_eq :
        C_tot⁻¹ * ∑ ω : S.Ω_cut n, ∑ σ : {x // x ∈ S.S_zero n} → Bool,
          ∑ q ∈ S.S_good n, S.w_good n q * S.Q_good_s n ω σ q =
        ∑ q ∈ S.S_good n, S.w_good n q * Q_good_avg q := by
      have h1 : ∀ ω : S.Ω_cut n, ∑ σ : {x // x ∈ S.S_zero n} → Bool,
          ∑ q ∈ S.S_good n, S.w_good n q * S.Q_good_s n ω σ q =
          ∑ q ∈ S.S_good n, ∑ σ : {x // x ∈ S.S_zero n} → Bool, S.w_good n q * S.Q_good_s n ω σ q :=
        fun _ => Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by dsimp only [Q_good_avg]; simp_rw [← Finset.mul_sum]; ring
    have hQzero_eq :
        C_tot⁻¹ * ∑ ω : S.Ω_cut n, ∑ σ : {x // x ∈ S.S_zero n} → Bool,
          ∑ q : {x // x ∈ S.S_zero n},
            S.w_zero n q.1 * (S.Q_zero_even n ω q + S.Q_zero_odd n ω q * shiftBitSign (σ q)) =
        ∑ q ∈ S.S_zero n, S.w_zero n q * Q_zero_avg q := by
      have h1 : ∀ ω : S.Ω_cut n, ∑ σ : {x // x ∈ S.S_zero n} → Bool,
          ∑ q : {x // x ∈ S.S_zero n},
            S.w_zero n q.1 * (S.Q_zero_even n ω q + S.Q_zero_odd n ω q * shiftBitSign (σ q)) =
          ∑ q : {x // x ∈ S.S_zero n}, ∑ σ : {x // x ∈ S.S_zero n} → Bool,
            S.w_zero n q.1 * (S.Q_zero_even n ω q + S.Q_zero_odd n ω q * shiftBitSign (σ q)) :=
        fun _ => Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_coe_sort (S.S_zero n)]
      refine Finset.sum_congr rfl fun q _ => by
        simp only [Q_zero_avg, q.2, ↓reduceDIte]; simp_rw [← Finset.mul_sum]; ring
    have hrhs :
        C_tot⁻¹ * ∑ ω : S.Ω_cut n, ∑ σ : {x // x ∈ S.S_zero n} → Bool,
          (1 + 5 / (S.N_seq n : ℝ)) *
            ((m : ℝ) * A_lam +
              ((∑ q ∈ S.S_good n, S.w_good n q * S.Q_good_s n ω σ q) +
               (∑ q : {x // x ∈ S.S_zero n},
                  S.w_zero n q.1 * (S.Q_zero_even n ω q + S.Q_zero_odd n ω q * shiftBitSign (σ q))) +
               S.E_hi_s n ω σ) + err_W n) =
        (1 + 5 / (S.N_seq n : ℝ)) *
          ((m : ℝ) * A_lam +
            ((∑ q ∈ S.S_good n, S.w_good n q * Q_good_avg q) +
             (∑ q ∈ S.S_zero n, S.w_zero n q * Q_zero_avg q) + E_hi_avg) + err_W n) := by
      simp_rw [← Finset.mul_sum]; rw [← mul_assoc, mul_comm C_tot⁻¹ (1 + 5 / (S.N_seq n : ℝ)), mul_assoc]
      congr 1; simp only [Finset.sum_add_distrib]
      rw [mul_add, mul_add, mul_add, mul_add,
        hconst_avg ((m : ℝ) * A_lam), hQgood_eq, hQzero_eq, hconst_avg (err_W n)]
    exact h1.trans_eq hrhs
  have h15_nn : 0 ≤ 1 + 5 / (S.N_seq n : ℝ) := by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 5) hNposR.le]
  exact hgain.trans (havg_all.trans (mul_le_mul_of_nonneg_left (by linarith) h15_nn))

/-- **Block 4 End-to-End Closure Theorem (`rm_upper_bound_of_closure_data`, `TeX 1015–1710`):**
Discharges **`m ≤ r`** from `RMUpperBoundClosureData ν g m r` cleanly for both `g = 1`
(arbitrary `m`) and `g > 1` (converse-proof `E_hi_s = o(1)` + load-bearing Section 3.4–3.5
local nefness, midpoint, stability, shift-bit, and 4-interval-pair averaging)! -/
theorem rm_upper_bound_of_closure_data
    {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    (ν : E →+* ℝ) (g m r : ℕ)
    (hdata : RMUpperBoundClosureData ν g m r) :
    m ≤ r := by
  rcases hdata with ⟨hg1, hdim1⟩ | ⟨_hg, hS⟩
  · exact rm_upper_bound_dim_one g m r hg1 hdim1
  · by_cases hm0 : m = 0
    · subst hm0; exact rm_upper_bound_m_zero r
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hreal : (m : ℝ) ≤ (r : ℝ) :=
      prop_upper_rm_gain_squeeze.2.2 (m : ℝ) (r : ℝ) (Nat.cast_nonneg m) fun lam hlam => by
        obtain ⟨S⟩ := hS hm1 lam hlam
        exact gain_squeeze_of_higher_dim_sample ν S
    exact_mod_cast hreal

end BSDArtinCMRM.Proofs
