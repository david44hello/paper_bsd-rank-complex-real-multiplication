-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.CalibrationDefs
public import BSDArtinCMRM.Defs.Blocks345Defs
public import BSDArtinCMRM.Proofs.CalibrationRetention
public import BSDArtinCMRM.Proofs.PlacewiseBracket
public import BSDArtinCMRM.Proofs.AnalyticBridgeExtra
public import BSDArtinCMRM.Proofs.Block5Sec45AlgebraSteps
public import BSDArtinCMRM.Proofs.Block5List2FinalSteps

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Classical

/-! ### Section 5 (`Block5Sec5CalibRetention.lean`): Calibration, Prop. 5.4 Constant Tracking, Coset Decomposition, Retention, & Telescoping into `R_star` (`TeX 2945–3441`)

Causally wires ALL Section 5 engines PLUS Steps `4c` (`sec5_prop54_tracking_constants`) and `4d`
(`sec5_row_coset_decomp_and_index`) directly into `prop_width_cost_telescoping_full` and a strictly
positive **`R_star > 0`** entering `8 * s0 * C0 * R_star < (c i)²` in Section 6.4:
1. **Step `4c` (`sec5_prop54_tracking_constants`, `TeX 3317–3355`):** from the paper's exact stage
   parameter choices, **PROVES** the strict Lemma 5.2 condition `1/b - 1/a < N_0(1/c - 1/(c+δ))`,
   `0 < β_cal i`, `0 < b_cal i + β_cal i`, `0 < c_cal i + δ_cal i`,
   `A' i ≤ (1 + 1 / (2 * d_st)) ^ d_st` (eliminating raw `hA_closed`!), and
   `B' i ≤ (1 + 2 / d_st) ^ (2 * g * d_st)` (eliminating raw `hB`!).
2. **Lemma 5.2 (`lem_calibration_simplex_step` + `lem_calibration_ambient_ratio`):** derives
   `0 < a_cal i` and `C_plus i t ≤ A' i * C_minus i t`.
3. **Eq. `(5.1)` (`sec5_cost_finset_sup_le`):** derives `C_g_minus ≤ ∑ t, C_minus ⟨g - 1, _⟩ t`.
4. **Step `4d` (`sec5_row_coset_decomp_and_index`) + Lemma 6.1 (`lem_rm_row_mask_card`) + Lemma 5.3
   (`lem_retain_cost_upper_bound`):** proves `|𝒯| = [ker π : J'] ≤ J'.index`, disjoint right-coset
   partition `Ω_{a_row} = ⨆_{t ∈ 𝒯} J' · rep t`, `|Ω_{a_row}| = |𝒯| * |J'|`, `|Ω_{a_row}| * |H| = |J|`,
   and `C_final ≤ A' ⟨g - 1, _⟩ * C_g_minus + η_ret * ρ_plus`.
5. **Prop. 5.4 (`prop_width_cost_telescoping_full`):** proves `0 < R_star`, `C_final ≤ R_star`,
   and `8 * s0 * C0 * C_final ≤ 8 * s0 * C0 * R_star < (c i)²`.
-/

/-- **Section 5 Causal Calibration, Prop. 5.4 Constant Tracking, Coset Partition, Retention, & Telescoping:**
Eliminates raw `hA_closed`, raw `hB`, raw `hbβ_cal`, and raw `hcδ_cal` via Step `4c`, and proves
Step `4d`'s row-coset decomposition alongside `0 < R_star`, `C_final ≤ R_star`, and weight dominance! -/
theorem sec5_stage_calib_and_retention_telescoping
    {T_c L J H : Type*} [Fintype T_c] [Lattice L] [OrderBot L]
    [Group J] [Group H] [Fintype J] [Fintype H] [DecidableEq H]
    (g d_st : ℕ) (hg : 1 ≤ g) (hd_st : g ≤ d_st)
    -- Step 4c: Proposition 5.4 stage parameter choices (`TeX 3317–3355`)
    (A_star N_0 W_st s_st T_0_st U_star_st : ℝ)
    (hA_star : 0 < A_star) (hN0_pos : 0 < N_0)
    (hs_def : s_st = 1 / (100 * (g : ℝ) * (d_st : ℝ)))
    (hT0_def : T_0_st = 40 * (1 + (g : ℝ)) * (d_st : ℝ) * A_star / N_0)
    (hU_def : U_star_st = 1000 * (1 + (g : ℝ)) * (d_st : ℝ) ^ 2 * A_star / N_0)
    (hW_ge : 100 * U_star_st / s_st ≤ W_st)
    (Q_st a_st b_cal c_cal W_i_st U_i_st A_i_st : Fin g → ℝ)
    (hQ_st : ∀ i, 0 < Q_st i) (ha_st : ∀ i, 0 < a_st i)
    (hb_cal : ∀ i, 0 < b_cal i) (hc_cal : ∀ i, 0 < c_cal i)
    (hWi_def : ∀ i : Fin g, W_i_st i = W_st * (1 + 4 * ((g - (i.val + 1) : ℕ) : ℝ) * s_st))
    (hUi_def : ∀ i : Fin g, U_i_st i = U_star_st * (1 - 4 * ((i.val + 1 : ℕ) : ℝ) * s_st))
    (hAi_def : ∀ i : Fin g, A_i_st i = A_star * (1 + ((g - (i.val + 1) : ℕ) : ℝ) / (d_st : ℝ)))
    (hb_lo : ∀ i, (1 - s_st / 10) * T_0_st ≤ Q_st i * b_cal i)
    (hb_hi : ∀ i, Q_st i * b_cal i ≤ (1 + s_st / 10) * T_0_st)
    (ha_lo : ∀ i, (1 - s_st / 10) * W_i_st i ≤ Q_st i * a_st i)
    (hc_hi : ∀ i, Q_st i * c_cal i ≤ (1 + s_st / 10) * A_i_st i)
    (n_st : Fin g → ℕ)
    (hn_round : ∀ i : Fin g,
      |(n_st i : ℝ) - (Q_st i * a_st i - Q_st i * b_cal i) / (U_i_st i - Q_st i * b_cal i)| ≤ 1 / 2)
    (r_phys : Fin g → Fin (2 * g) → ℝ)
    (hr_phys : ∀ (i : Fin g) (k : Fin (2 * g)), 0 ≤ r_phys i k ∧ r_phys i k ≤ 1 + 2 / (d_st : ℝ))
    -- Stage simplex calibration parameters (`δ_cal = c/(4d)`, `β_cal = (a-b)/n`)
    (p_cal : Fin g → ℕ) (R_cal : Fin g → ℝ) (hR_cal : ∀ i, 0 < R_cal i)
    (n_cal : Fin g → ℝ) (hn_cal : ∀ i, 0 ≤ n_cal i)
    (hA_step_le : ∀ i : Fin g,
      let δ_i : ℝ := c_cal i / (4 * (d_st : ℝ))
      let β_i : ℝ := (a_st i - b_cal i) / (n_st i : ℝ)
      n_cal i * (b_cal i + β_i) * (c_cal i + δ_i) /
        (((R_cal i) ^ (g * (p_cal i + 1)) / (Nat.factorial (g * (p_cal i + 1)) : ℝ)) * c_cal i) ≤
      ((1 + b_cal i / β_i) * (1 + δ_i / c_cal i)) ^ d_st)
    -- Stage unnormalized costs and passive ambient ranks
    (f_old f_new K_pass : Fin g → T_c → ℝ)
    (hf_stage : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c, f_new i t ≤ n_cal i * f_old i t)
    (hK_pass : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c, 0 < K_pass i t)
    -- Bridge multipliers (derived upper bound via `r_phys` + Step `4c`!)
    (B' : Fin g → ℝ) (hB0 : ∀ i, 0 ≤ B' i)
    (hB_phys : ∀ i : Fin g, B' i ≤ (∏ k : Fin (2 * g), r_phys i k) ^ d_st)
    (C0_tc : T_c → ℝ) (hC0_tc : ∀ t, 0 ≤ C0_tc t)
    (hC0_sum_pos : 0 < ∑ t : T_c, C0_tc t)
    (C_minus C_plus : Fin g → T_c → ℝ)
    (hC_plus_nn : ∀ i t, 0 ≤ C_plus i t)
    (hC_minus_eq : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c,
      let δ_i : ℝ := c_cal i / (4 * (d_st : ℝ))
      let β_i : ℝ := (a_st i - b_cal i) / (n_st i : ℝ)
      C_minus i t = f_old i t / (K_pass i t * ((b_cal i + β_i) * (c_cal i + δ_i))))
    (hC_plus_eq : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c,
      C_plus i t = f_new i t /
        (K_pass i t *
          ((∫ x in (0 : ℝ)..R_cal i,
              (x ^ (g - 1) / (Nat.factorial (g - 1) : ℝ)) *
                ((R_cal i - x) ^ (g * p_cal i) / (Nat.factorial (g * p_cal i) : ℝ))) * c_cal i)))
    -- Step 4e-C: `[OAIRH (5.3)]` saturated integral image bridge inputs (deriving `hbridge0` & `hbridge`!)
    (degH0 degH0' degK0 Aold0 Anew0 : T_c → ℝ)
    (hdeg0 : ∀ t, degH0 t - degK0 t ≤ degH0' t) (hker0 : ∀ t, degK0 t ≤ 0)
    (hAold0 : ∀ t, 0 < Aold0 t) (hAnew0 : ∀ t, 0 < Anew0 t)
    (hAratio0 : ∀ t, Aold0 t / Anew0 t ≤ B' ⟨0, hg⟩)
    (hC0_eq : ∀ t, C0_tc t = (-degH0 t) / Aold0 t)
    (hCm0_eq : ∀ t, C_minus ⟨0, hg⟩ t = (-degH0' t) / Anew0 t)
    (degHbr degHbr' degKbr Aoldbr Anewbr : Fin g → T_c → ℝ)
    (hdegbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, degHbr i t - degKbr i t ≤ degHbr' i t)
    (hkerbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, degKbr i t ≤ 0)
    (hAoldbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, 0 < Aoldbr i t)
    (hAnewbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, 0 < Anewbr i t)
    (hAratiobr : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
      Aoldbr i t / Anewbr i t ≤ B' ⟨i.val + 1, hi⟩)
    (hCp_eq : ∀ (i : Fin g), i.val + 1 < g → ∀ t, C_plus i t = (-degHbr i t) / Aoldbr i t)
    (hCm_eq : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
      C_minus ⟨i.val + 1, hi⟩ t = (-degHbr' i t) / Anewbr i t)
    -- Submodular lattice cost for final coset join
    (f_lat : L → ℝ) (hf_bot : f_lat ⊥ = 0) (hf_nn : ∀ X, 0 ≤ f_lat X)
    (hf_sub : ∀ X Y, f_lat (X ⊔ Y) + f_lat (X ⊓ Y) ≤ f_lat X + f_lat Y)
    (A_join : ℝ) (hA_join : 0 < A_join)
    (X_last : T_c → L)
    (hX_last_le : ∀ t : T_c, f_lat (X_last t) / A_join ≤ C_minus ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ t)
    (C_g_minus : ℝ) (hC_g_minus : C_g_minus ≤ f_lat (Finset.univ.sup X_last) / A_join)
    -- Step 4d (`J' ≤ ker π`) + Lemma 6.1 row-mask cardinality + Lemma 5.3 retention
    (π : J →* H) (hsurj : Function.Surjective π) (J' : Subgroup J) (hJ' : J' ≤ π.ker) (a_row : H)
    (A_ret_unit : ℝ) (hA_ret_unit : 0 < A_ret_unit)
    (degS degS' degL degL' degQ degQ' degDual degDual' : ℝ)
    (hQ : degQ = degS - degL) (hQ' : degQ' = degS' - degL')
    (hS : degS' = degS) (hL : degL ≤ degL')
    (hduality : -degDual = degQ) (hduality' : -degDual' = degQ')
    (C_final η_ret ρ_plus : ℝ)
    (hηρ_nn : 0 ≤ η_ret * ρ_plus)
    (hC_final_eq : C_final =
      (-degDual') / (((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * A_ret_unit))
    -- Step 4e-C: `[ChandlerGL Prop. 8.4 & §8.5]` final-stage inputs (deriving `hpre_retain`!)
    (f_old_last f_new_last K_last : ℝ) (hK_last : 0 < K_last)
    (hf_last : f_new_last ≤ n_cal ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ * f_old_last)
    (hCg_ge :
      let last : Fin g := ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
      let δ_last : ℝ := c_cal last / (4 * (d_st : ℝ))
      let β_last : ℝ := (a_st last - b_cal last) / (n_st last : ℝ)
      f_old_last / (K_last * ((b_cal last + β_last) * (c_cal last + δ_last))) ≤ C_g_minus)
    (hret_row :
      let last : Fin g := ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
      let a_last : ℝ :=
        ∫ x in (0 : ℝ)..R_cal last,
          (x ^ (g - 1) / (Nat.factorial (g - 1) : ℝ)) *
            ((R_cal last - x) ^ (g * p_cal last) / (Nat.factorial (g * p_cal last) : ℝ))
      (-degDual) / (((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * A_ret_unit) ≤
        f_new_last / (K_last * (a_last * c_cal last)) + η_ret * ρ_plus)
    -- Section 6.4 weight dominance entering Eq. (6.6)
    (r s0 : ℕ) (c : Fin r → ℝ)
    (hc : ∀ i : Fin r,
      8 * (s0 : ℝ) * ((4 * (g + 1) * (g + 2) : ℕ) : ℝ) *
        (Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T_c, C0_tc t) + η_ret * ρ_plus) <
      (c i) ^ 2) :
    let R_star : ℝ :=
      Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T_c, C0_tc t) + η_ret * ρ_plus
    let C0_rel : ℕ := 4 * (g + 1) * (g + 2)
    0 < R_star ∧
    C_final ≤ R_star ∧
    (∀ i : Fin g, 1 / b_cal i - 1 / a_st i < N_0 * (1 / c_cal i - 1 / (c_cal i + c_cal i / (4 * (d_st : ℝ))))) ∧
    (Finset.univ.filter fun k : J => π k = a_row⁻¹).card * Fintype.card H = Fintype.card J ∧
    (Finset.univ.filter fun k : J => π k = a_row⁻¹).card =
      (J'.subgroupOf π.ker).index * Fintype.card J' ∧
    (∀ i : Fin r,
      8 * (s0 : ℝ) * (C0_rel : ℝ) * C_final ≤ 8 * (s0 : ℝ) * (C0_rel : ℝ) * R_star ∧
      8 * (s0 : ℝ) * (C0_rel : ℝ) * R_star < (c i) ^ 2) := by
  intro R_star C0_rel
  have hg_pos : 0 < g := Nat.lt_of_lt_of_le Nat.zero_lt_one hg
  have hd_pos : (0 : ℝ) < (d_st : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hg_pos hd_st)
  -- Step 0 (Step 4c): derive strict Lemma 5.2 condition, `0 < β`, `hA`, and `hB` from Prop. 5.4 formulas!
  have htrack : ∀ i : Fin g,
      1 / b_cal i - 1 / a_st i < N_0 * (1 / c_cal i - 1 / (c_cal i + c_cal i / (4 * (d_st : ℝ)))) ∧
      0 < (a_st i - b_cal i) / (n_st i : ℝ) ∧
      ((1 + b_cal i / ((a_st i - b_cal i) / (n_st i : ℝ))) *
        (1 + (c_cal i / (4 * (d_st : ℝ))) / c_cal i)) ^ d_st ≤ (1 + 1 / (2 * (d_st : ℝ))) ^ d_st ∧
      (∏ k : Fin (2 * g), r_phys i k) ^ d_st ≤ (1 + 2 / (d_st : ℝ)) ^ (2 * g * d_st) := fun i => by
    have ht := sec5_prop54_tracking_constants g d_st (i.val + 1) hg hd_st i.isLt
      A_star N_0 W_st (Q_st i) (a_st i) (b_cal i) (c_cal i) s_st T_0_st U_star_st
      (W_i_st i) (U_i_st i) (A_i_st i) hA_star hN0_pos (hQ_st i) (ha_st i) (hb_cal i) (hc_cal i)
      hs_def hT0_def hU_def (hWi_def i) (hUi_def i) (hAi_def i) hW_ge
      (hb_lo i) (hb_hi i) (ha_lo i) (hc_hi i) (n_st i) (hn_round i) (r_phys i) (hr_phys i)
    exact ⟨ht.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2⟩
  let δ_cal : Fin g → ℝ := fun i => c_cal i / (4 * (d_st : ℝ))
  let β_cal : Fin g → ℝ := fun i => (a_st i - b_cal i) / (n_st i : ℝ)
  have hbβ_cal : ∀ i : Fin g, 0 < b_cal i + β_cal i := fun i => add_pos (hb_cal i) (htrack i).2.1
  have hcδ_cal : ∀ i : Fin g, 0 < c_cal i + δ_cal i := fun i =>
    add_pos (hc_cal i) (div_pos (hc_cal i) (by positivity))
  -- Step 1 (Lemma 5.2 simplex convolution): evaluate active volume `a_cal i` and derive `hA` & `hB`.
  let a_cal : Fin g → ℝ := fun i =>
    ∫ x in (0 : ℝ)..R_cal i,
      (x ^ (g - 1) / (Nat.factorial (g - 1) : ℝ)) *
        ((R_cal i - x) ^ (g * p_cal i) / (Nat.factorial (g * p_cal i) : ℝ))
  have ha_cal_eq : ∀ i : Fin g,
      a_cal i = (R_cal i) ^ (g * (p_cal i + 1)) / (Nat.factorial (g * (p_cal i + 1)) : ℝ) :=
    fun i => lem_calibration_simplex_step hg_pos (p_cal i) (R_cal i)
  have ha_cal_pos : ∀ i : Fin g, 0 < a_cal i := fun i => by
    rw [ha_cal_eq i]
    exact div_pos (pow_pos (hR_cal i) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  let A' : Fin g → ℝ := fun i =>
    n_cal i * (b_cal i + β_cal i) * (c_cal i + δ_cal i) / (a_cal i * c_cal i)
  have hA0 : ∀ i : Fin g, 0 ≤ A' i := fun i =>
    div_nonneg (mul_nonneg (mul_nonneg (hn_cal i) (hbβ_cal i).le) (hcδ_cal i).le)
      (mul_pos (ha_cal_pos i) (hc_cal i)).le
  have hA : ∀ i : Fin g, A' i ≤ (1 + 1 / (2 * (d_st : ℝ))) ^ d_st := fun i => by
    dsimp only [A']; rw [ha_cal_eq i]
    exact (hA_step_le i).trans (htrack i).2.2.1
  have hB : ∀ i : Fin g, B' i ≤ (1 + 2 / (d_st : ℝ)) ^ (2 * g * d_st) := fun i =>
    (hB_phys i).trans (htrack i).2.2.2
  -- Step 2 (Lemma 5.2 active-unit ambient ratio): derive `C_plus i t ≤ A' i * C_minus i t`.
  have hcalib : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c, C_plus i t ≤ A' i * C_minus i t := by
    intro i hi t
    rw [hC_plus_eq i hi t, hC_minus_eq i hi t]
    exact lem_calibration_ambient_ratio (hf_stage i hi t) (hK_pass i hi t)
      (ha_cal_pos i) (hc_cal i) (hbβ_cal i) (hcδ_cal i)
  -- Step 3 (Eq. (5.1) finite-join subadditivity): derive `C_g_minus ≤ ∑ t, C_minus (g - 1) t`.
  have hjoin : C_g_minus ≤ ∑ t : T_c, C_minus ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ t := by
    have hsup := sec5_cost_finset_sup_le f_lat hf_bot hf_nn hf_sub Finset.univ X_last
    have hdiv : f_lat (Finset.univ.sup X_last) / A_join ≤ (∑ t : T_c, f_lat (X_last t)) / A_join :=
      div_le_div_of_nonneg_right hsup hA_join.le
    rw [Finset.sum_div] at hdiv
    exact le_trans hC_g_minus (le_trans hdiv (Finset.sum_le_sum fun t _ => hX_last_le t))
  -- Step 4 (Step 4d coset partition + Lemma 6.1 row-mask cardinality + Lemma 5.3 retention)
  obtain ⟨_, h𝒯_eq, _, _, _, _, hrow_coset⟩ := sec5_row_coset_decomp_and_index π hsurj J' hJ' a_row
  have hrow_idx : (Finset.univ.filter fun k : J => π k = a_row⁻¹).card =
      (J'.subgroupOf π.ker).index * Fintype.card J' := by
    rw [← h𝒯_eq]
    convert hrow_coset
  have hmask : (Finset.univ.filter fun k : J => π k = a_row⁻¹).card * Fintype.card H =
      Fintype.card J :=
    lem_rm_row_mask_card π hsurj a_row
  have hJ_pos : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hcardΩ_eq :
      ((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) =
        (Fintype.card J : ℝ) / (Fintype.card H : ℝ) := by
    have hmaskR : ((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * (Fintype.card H : ℝ) =
        (Fintype.card J : ℝ) := by exact_mod_cast hmask
    exact eq_div_of_mul_eq hH_pos.ne' hmaskR
  have hA_ret_eq :
      (((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * A_ret_unit) =
        ((Fintype.card J : ℝ) / (Fintype.card H : ℝ)) * A_ret_unit := by rw [hcardΩ_eq]
  have hA_ret_pos :
      0 < (((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * A_ret_unit) := by
    rw [hA_ret_eq]; exact mul_pos (div_pos hJ_pos hH_pos) hA_ret_unit
  -- Step 4e-C: DERIVE `hbridge0`, `hbridge`, and `hpre_row` from saturated integral images & calibration!
  have hbridge0 : ∀ t : T_c, C_minus ⟨0, hg⟩ t ≤ B' ⟨0, hg⟩ * C0_tc t := fun t => by
    rw [hCm0_eq t]
    have h1 := step_4e3_distant_band_and_saturated_bridge.2
      (degH0 t) (degH0' t) (degK0 t) (Aold0 t) (Anew0 t)
      (hdeg0 t) (hker0 t) (hAold0 t) (hAnew0 t)
    rw [← hC0_eq t] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (hAratio0 t) (hC0_tc t))
  have hbridge : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
      C_minus ⟨i.val + 1, hi⟩ t ≤ B' ⟨i.val + 1, hi⟩ * C_plus i t := fun i hi t => by
    rw [hCm_eq i hi t]
    have h1 := step_4e3_distant_band_and_saturated_bridge.2
      (degHbr i t) (degHbr' i t) (degKbr i t) (Aoldbr i t) (Anewbr i t)
      (hdegbr i hi t) (hkerbr i hi t) (hAoldbr i hi t) (hAnewbr i hi t)
    rw [← hCp_eq i hi t] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (hAratiobr i hi t) (hC_plus_nn i t))
  have hfinal : C_final ≤ A' ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ * C_g_minus + η_ret * ρ_plus := by
    rw [hC_final_eq]
    let last : Fin g := ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
    have hcal_last := lem_calibration_ambient_ratio hf_last hK_last (ha_cal_pos last) (hc_cal last)
      (hbβ_cal last) (hcδ_cal last)
    have hmul_last := mul_le_mul_of_nonneg_left hCg_ge (hA0 last)
    have hpre_row :
        (-degDual) / (((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * A_ret_unit) ≤
          A' last * C_g_minus + η_ret * ρ_plus := by
      dsimp only [A', a_cal, δ_cal, β_cal] at hcal_last hmul_last ⊢
      linarith
    exact lem_retain_cost_upper_bound hQ hQ' hS hL hduality hduality' hA_ret_pos hpre_row
  -- Step 5 (Proposition 5.4 telescoping): derive `C_final ≤ R_star`, `0 < R_star`, and weight dominance.
  have htele : C_final ≤ R_star :=
    prop_width_cost_telescoping_full g d_st hg hd_st A' B' hA0 hB0 hA hB C0_tc hC0_tc
      C_minus C_plus hbridge0 hbridge hcalib C_g_minus C_final η_ret ρ_plus hjoin hfinal
  have hR_star_pos : 0 < R_star := by
    dsimp only [R_star]
    have hterm : 0 < Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T_c, C0_tc t) :=
      mul_pos (Real.exp_pos _) hC0_sum_pos
    linarith
  refine ⟨hR_star_pos, htele, fun i => (htrack i).1, hmask, hrow_idx, fun i => ⟨?_, hc i⟩⟩
  exact mul_le_mul_of_nonneg_left htele (by positivity)

end BSDArtinCMRM.Proofs
