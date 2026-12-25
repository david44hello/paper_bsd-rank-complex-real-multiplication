-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.BlockEnergyDefs
public import BSDArtinCMRM.Defs.CalibrationDefs
public import BSDArtinCMRM.Defs.Block5BundleDefs
public import BSDArtinCMRM.Proofs.Block5Sec45DeepDeductions
public import BSDArtinCMRM.Proofs.CalibrationRetention
public import BSDArtinCMRM.Proofs.Block5Sec5CalibRetention
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace BSDArtinCMRM.Inputs

open BSDArtinCMRM BSDArtinCMRM.Proofs
open scoped BigOperators Matrix Classical

/-! ### Separated Outside-Input Interfaces for Section 4.3–4.5 & Section 5 (`Inputs/OutsideSec45Defs.lean`)

States ONLY the cited outside theorems (`Shimizu`, `ChenRM`, `OAIBSD`, `OAIRH`, `ChandlerGL`,
`Chandler`) in their actual printed scope, with zero own-paper deductions smuggled in:
1. **Section 5 (`OutsideSec5CalibData`, Lemmas 5.1–5.3 & Proposition 5.4, `TeX 2892–3402`):**
   - `[Shimizu Thm. 2.1]` Moret–Bailly over `ℚ` + formal-group log + Galois compositum `L_aux`,
   - Concrete `MaskedSimplexMeasure` (`[ChenRM Prop. D.4]`) verifying positivity, off-support
     `N_0` lower bound, and `(8.5)` null-direction domination on the actual coset mask `D_t`,
   - `[ChandlerGL Prop. 8.4]` calibration guarded by the proved coset direction `v_t`, `(8.5)`
     rank-1 form, and strict Lemma 5.2 width inequality,
   - `[OAIBSD Thm. 11.16]` + `[OAIRH (5.3)]` chart-replacement retention & saturated integral
     bridges with `i.val + 1` stage indexing covering terminal `Q = 1, a = W, c = A_*`,
   - `[ChandlerGL §8.5]` translated return bound parameterized by ANY positive integer `m > 0`
     (`((∑ a_c t_c²) / (4 m)) * ρ_plus`) — `Step4eC` chooses `m_ret > 0` explicitly!
2. **Section 4.3–4.5 (`OutsideSec4BlockData`, Lemmas 4.3–4.7 & §4.5, `TeX 2115–2829`):**
   - `[OAIBSD (8.32), (8.35)–(8.38), (8.45), Lemma 8.48]` volume variation & Grönwall differential
     propagation deriving `V(D) = F(D)` and `0 ≤ fallingFact (b/q) m` (NOT assumed!),
   - `[Chandler Lemma 7.2]` two identity placements deriving `Q = I` (zero conditional variance),
   - `[OAIBSD Props. 9.28, 9.30, Thm. 10.14, 12.6, Lemmas 12.17–12.18]` joint positive-semidefinite
     right-`U`-invariant block Gram kernel `M_joint` across ALL blocks `s : ι_blk` with commuting
     left `U`-action `T_free` and two-sided parallelogram tests FOR ALL `s : ι_blk` and ALL `a : U`,
   - Real group-algebra central idempotents `centIdemp s` in `ℝ[U]` — ZERO `hblock_realization`
     black box! `Step4eB` CONSTRUCTS the common radical quotient `W`, `R_U`, `L_i`, `L_j`, `V_S s`,
     `P_cent s`, `W_S s`, `W₁`, `W₂` and PROVES orthogonality, `Tr = 4 b_s`, and `4 r ≤ dim(W₁ ⊔ W₂)`!
-/

/-! ### 1. Section 5 Outside Data (`OutsideSec5CalibData`, Lemmas 5.1–5.3 & Prop. 5.4) -/

/-- Concrete masked simplex measure (`TeX 3025–3098`, `[ChenRM Prop. D.4]`): ambient finite
parameter space `Ω_m` with base measure `dθ ≥ 0`, passive density `B_pass ≥ 0`, squared-norm
function `ϱ ≥ N_0`, and coset mask indicator `in_mask : Ω_m → Bool`. -/
structure MaskedSimplexMeasure (N_0 : ℝ) where
  Ω_m : Type
  [instFinOm : Fintype Ω_m]
  dθ : Ω_m → ℝ
  B_pass : Ω_m → ℝ
  ϱ : Ω_m → ℝ
  in_mask : Ω_m → Bool
  hdθ_nn : ∀ ω : Ω_m, 0 ≤ dθ ω
  hB_nn : ∀ ω : Ω_m, 0 ≤ B_pass ω
  hϱ_ge : ∀ ω : Ω_m, N_0 ≤ ϱ ω

/-- Masked upper measure weight `1_{D_t}(ω) * B_pass(ω) * dθ(ω)` (`TeX 3046`). -/
def MaskedSimplexMeasure.maskedWeight {N_0 : ℝ} (μ : MaskedSimplexMeasure N_0) (ω : μ.Ω_m) : ℝ :=
  if μ.in_mask ω then μ.B_pass ω * μ.dθ ω else 0

/-- Outside inputs for Section 5 (Lemmas 5.1–5.3 and Proposition 5.4):
- Causally links Lemma 5.1 Moret–Bailly nontorsion & abelian eligible tower through the coset
  unit direction `v_t`, concrete `MaskedSimplexMeasure`, `(8.5)` rank-1 domination, and strict
  Lemma 5.2 width condition into `[ChandlerGL Prop. 8.4]`,
- Uses `i.val + 1` stage indexing covering terminal `Q = 1, a = W, c = A_*`,
- Links `[OAIBSD Thm. 11.16]` retention & `[OAIRH (5.3)]` bridges through the same retained cuts,
- Parameterizes `[ChandlerGL §8.5]` by ANY `m : ℕ` (`0 < m`) so `m_ret` enters the bound directly! -/
structure OutsideSec5CalibData
    {J H : Type} [Group J] [Group H] [Fintype J] [Fintype H] [DecidableEq H]
    (π : J →* H) (hsurj : Function.Surjective π) (γ : J →* ℂˣ) (g : ℕ) (hg : 1 ≤ g) where
  -- (A) Lemma 5.1: `[Shimizu Thm. 2.1]` Moret–Bailly point & formal-group logarithm + eligible compositum
  A_Laux : Type
  W_Q : Type
  ι_p : Type
  [instAddA : AddCommGroup A_Laux]
  [instAddWQ : AddCommGroup W_Q]
  [instModWQ : Module ℚ W_Q]
  [instFinWQ : FiniteDimensional ℚ W_Q]
  [instNonemptyIp : Nonempty ι_p]
  A_v : ι_p → Type
  [instAddAv : ∀ v, AddCommGroup (A_v v)]
  V_v : ι_p → Type
  [instAddVv : ∀ v, AddCommGroup (V_v v)]
  [instModVv : ∀ v, Module ℚ (V_v v)]
  loc : ∀ v, A_Laux →+ A_v v
  U_v : ∀ v, AddSubgroup (A_v v)
  log_v : ∀ v, U_v v →+ V_v v
  hlog_inj : ∀ v, Function.Injective (log_v v)
  P_glob : A_Laux
  hP_mem : ∀ v, loc v P_glob ∈ U_v v
  hP_ne : ∀ v, loc v P_glob ≠ 0
  toVec : A_Laux →+ W_Q
  hker_tors : ∀ x : A_Laux, toVec x = 0 → ∃ n : ℕ, 0 < n ∧ n • x = 0
  R_fld : Type
  RF₁ : Type
  P₀ : Type
  L_aux : Type
  [instFieldR : Field R_fld]
  [instFieldRF1 : Field RF₁]
  [instFieldP0 : Field P₀]
  [instFieldLaux : Field L_aux]
  [instAlgRRF1 : Algebra R_fld RF₁]
  [instAlgRF1L : Algebra RF₁ L_aux]
  [instAlgRP0 : Algebra R_fld P₀]
  [instAlgP0L : Algebra P₀ L_aux]
  [instAlgRL : Algebra R_fld L_aux]
  [instTower1 : IsScalarTower R_fld RF₁ L_aux]
  [instTower2 : IsScalarTower R_fld P₀ L_aux]
  [instNormP0 : Normal R_fld P₀]
  hcomp : Algebra.adjoin RF₁ (Set.range (algebraMap P₀ L_aux)) = ⊤
  habP0 : IsMulCommutative (P₀ ≃ₐ[R_fld] P₀)
  -- (B) Upper comparison link from Lemma 5.1 to untwisted unit field direction `v_dir`
  J' : Subgroup J
  hJ' : J' ≤ π.ker
  a_row : H
  W_dir : Type
  [instNormWdir : NormedAddCommGroup W_dir]
  [instInnerWdir : InnerProductSpace ℂ W_dir]
  R_act : J → (W_dir →ₗ[ℂ] W_dir)
  hR_mul : ∀ (a b : J) (w : W_dir), R_act (a * b) w = R_act b (R_act a w)
  hR_isom : ∀ (k : J) (w : W_dir), ‖R_act k w‖ = ‖w‖
  hupper_dir : 1 ≤ Module.finrank ℚ W_Q → IsMulCommutative (L_aux ≃ₐ[RF₁] L_aux) →
    ∃ v_dir : W_dir, ‖v_dir‖ = 1 ∧ ∀ y : J', R_act (y : J) v_dir = (γ (y : J) : ℂ) • v_dir
  -- Coset partition index `T_c` in bijection with `π.ker ⧸ J'`
  T_c : Type
  [instFinTc : Fintype T_c]
  rep_t : T_c → J
  hrep_mem : ∀ t : T_c, π (rep_t t) = a_row⁻¹
  e_coset : T_c ≃ (↥π.ker ⧸ J'.subgroupOf π.ker)
  hrep_coset : ∀ t₁ t₂ : T_c, t₁ ≠ t₂ → ∀ y : J', (y : J) * rep_t t₁ ≠ rep_t t₂
  -- (C) Prop. 5.4 stage parameters (`TeX 3317–3355`, `i.val + 1` covering terminal `Q = 1, a = W, c = A_*`)
  d_st : ℕ
  hd_st : g ≤ d_st
  A_star : ℝ
  N_0 : ℝ
  W_st : ℝ
  s_st : ℝ
  T_0_st : ℝ
  U_star_st : ℝ
  hA_star : 0 < A_star
  hN0_pos : 0 < N_0
  hs_def : s_st = 1 / (100 * (g : ℝ) * (d_st : ℝ))
  hT0_def : T_0_st = 40 * (1 + (g : ℝ)) * (d_st : ℝ) * A_star / N_0
  hU_def : U_star_st = 1000 * (1 + (g : ℝ)) * (d_st : ℝ) ^ 2 * A_star / N_0
  hW_ge : 100 * U_star_st / s_st ≤ W_st
  Q_st : Fin g → ℝ
  a_st : Fin g → ℝ
  b_cal : Fin g → ℝ
  c_cal : Fin g → ℝ
  W_i_st : Fin g → ℝ
  U_i_st : Fin g → ℝ
  A_i_st : Fin g → ℝ
  hQ_st : ∀ i : Fin g, 0 < Q_st i
  ha_st : ∀ i : Fin g, 0 < a_st i
  hb_cal : ∀ i : Fin g, 0 < b_cal i
  hc_cal : ∀ i : Fin g, 0 < c_cal i
  hWi_def : ∀ i : Fin g, W_i_st i = W_st * (1 + 4 * ((g - (i.val + 1) : ℕ) : ℝ) * s_st)
  hUi_def : ∀ i : Fin g, U_i_st i = U_star_st * (1 - 4 * ((i.val + 1 : ℕ) : ℝ) * s_st)
  hAi_def : ∀ i : Fin g, A_i_st i = A_star * (1 + ((g - (i.val + 1) : ℕ) : ℝ) / (d_st : ℝ))
  /-- Exact terminal stage endpoint (`TeX 3337–3345`): at stage `g` (`i = g - 1`), `Q = 1, a = W, c = A_*`. -/
  hQ_last : Q_st ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ = 1
  ha_last : a_st ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ = W_st
  hc_last : c_cal ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ = A_star
  hb_lo : ∀ i : Fin g, (1 - s_st / 10) * T_0_st ≤ Q_st i * b_cal i
  hb_hi : ∀ i : Fin g, Q_st i * b_cal i ≤ (1 + s_st / 10) * T_0_st
  ha_lo : ∀ i : Fin g, (1 - s_st / 10) * W_i_st i ≤ Q_st i * a_st i
  hc_hi : ∀ i : Fin g, Q_st i * c_cal i ≤ (1 + s_st / 10) * A_i_st i
  n_st : Fin g → ℕ
  hn_round : ∀ i : Fin g,
    |(n_st i : ℝ) - (Q_st i * a_st i - Q_st i * b_cal i) / (U_i_st i - Q_st i * b_cal i)| ≤ 1 / 2
  r_phys : Fin g → Fin (2 * g) → ℝ
  hr_phys : ∀ (i : Fin g) (k : Fin (2 * g)), 0 ≤ r_phys i k ∧ r_phys i k ≤ 1 + 2 / (d_st : ℝ)
  p_cal : Fin g → ℕ
  R_cal : Fin g → ℝ
  hR_cal : ∀ i : Fin g, 0 < R_cal i
  n_cal : Fin g → ℝ
  hn_cal : ∀ i : Fin g, 0 ≤ n_cal i
  hA_step_le : ∀ i : Fin g,
    let δ_i : ℝ := c_cal i / (4 * (d_st : ℝ))
    let β_i : ℝ := (a_st i - b_cal i) / (n_st i : ℝ)
    n_cal i * (b_cal i + β_i) * (c_cal i + δ_i) /
      (((R_cal i) ^ (g * (p_cal i + 1)) / (Nat.factorial (g * (p_cal i + 1)) : ℝ)) * c_cal i) ≤
    ((1 + b_cal i / β_i) * (1 + δ_i / c_cal i)) ^ d_st
  -- (D) Concrete masked simplex measures `[ChenRM Prop. D.4]` & `[ChandlerGL Prop. 8.4]` calibration
  mask_meas : Fin g → T_c → MaskedSimplexMeasure N_0
  f_old : Fin g → T_c → ℝ
  f_new : Fin g → T_c → ℝ
  K_pass : Fin g → T_c → ℝ
  hK_pass : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c, 0 < K_pass i t
  /-- `[ChandlerGL Prop. 8.4]` at stage `i < g - 1` on mask `t`, guarded by the PROVED coset
  direction `v_t`, strict Lemma 5.2 width inequality, `(8.5)` rank-1 form, and nonnegativity +
  off-support `N_0` lower bound on `mask_meas i t`! -/
  hprop84_stage : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c,
    (∃ v_dir v_t : W_dir, ‖v_t‖ = 1 ∧
      (∀ y : J', R_act ((y : J) * rep_t t) v_dir = (γ ((y : J) * rep_t t) : ℂ) • v_t)) →
    (∀ ω : (mask_meas i t).Ω_m, 0 ≤ (mask_meas i t).maskedWeight ω ∧ N_0 ≤ (mask_meas i t).ϱ ω) →
    (1 / b_cal i - 1 / a_st i < N_0 * (1 / c_cal i - 1 / (c_cal i + c_cal i / (4 * (d_st : ℝ))))) →
    (∀ ϱ : ℝ, ∀ P : Matrix (Fin 2) (Fin 2) ℝ,
      Pᵀ = P → (∀ u : Fin 2 → ℝ, 0 ≤ u ⬝ᵥ P.mulVec u) →
      (∀ u : Fin 2 → ℝ, u ⬝ᵥ P.mulVec u ≤ u ⬝ᵥ (!![ϱ ^ 2, ϱ; ϱ, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec u) →
      P = P 1 1 • (!![ϱ ^ 2, ϱ; ϱ, 1] : Matrix (Fin 2) (Fin 2) ℝ)) →
    f_new i t ≤ n_cal i * f_old i t
  -- (E) `[OAIRH (5.3)]` saturated integral image bridges + submodular lattice join + `[OAIBSD Thm. 11.16]` retention
  L_lat : Type
  [instLat : Lattice L_lat]
  [instOrderBot : OrderBot L_lat]
  B' : Fin g → ℝ
  hB0 : ∀ i : Fin g, 0 ≤ B' i
  hB_phys : ∀ i : Fin g, B' i ≤ (∏ k : Fin (2 * g), r_phys i k) ^ d_st
  C0_tc : T_c → ℝ
  hC0_tc : ∀ t : T_c, 0 ≤ C0_tc t
  hC0_sum_pos : 0 < ∑ t : T_c, C0_tc t
  C_minus : Fin g → T_c → ℝ
  C_plus : Fin g → T_c → ℝ
  hC_plus_nn : ∀ (i : Fin g) (t : T_c), 0 ≤ C_plus i t
  hC_minus_eq : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c,
    let δ_i : ℝ := c_cal i / (4 * (d_st : ℝ))
    let β_i : ℝ := (a_st i - b_cal i) / (n_st i : ℝ)
    C_minus i t = f_old i t / (K_pass i t * ((b_cal i + β_i) * (c_cal i + δ_i)))
  hC_plus_eq : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c,
    C_plus i t = f_new i t /
      (K_pass i t *
        ((∫ x in (0 : ℝ)..R_cal i,
            (x ^ (g - 1) / (Nat.factorial (g - 1) : ℝ)) *
              ((R_cal i - x) ^ (g * p_cal i) / (Nat.factorial (g * p_cal i) : ℝ))) * c_cal i))
  degH0 : T_c → ℝ
  degH0' : T_c → ℝ
  degK0 : T_c → ℝ
  Aold0 : T_c → ℝ
  Anew0 : T_c → ℝ
  hdeg0 : ∀ t : T_c, degH0 t - degK0 t ≤ degH0' t
  hker0 : ∀ t : T_c, degK0 t ≤ 0
  hAold0 : ∀ t : T_c, 0 < Aold0 t
  hAnew0 : ∀ t : T_c, 0 < Anew0 t
  hAratio0 : ∀ t : T_c, Aold0 t / Anew0 t ≤ B' ⟨0, hg⟩
  hC0_eq : ∀ t : T_c, C0_tc t = (-degH0 t) / Aold0 t
  hCm0_eq : ∀ t : T_c, C_minus ⟨0, hg⟩ t = (-degH0' t) / Anew0 t
  degHbr : Fin g → T_c → ℝ
  degHbr' : Fin g → T_c → ℝ
  degKbr : Fin g → T_c → ℝ
  Aoldbr : Fin g → T_c → ℝ
  Anewbr : Fin g → T_c → ℝ
  hdegbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c, degHbr i t - degKbr i t ≤ degHbr' i t
  hkerbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c, degKbr i t ≤ 0
  hAoldbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c, 0 < Aoldbr i t
  hAnewbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c, 0 < Anewbr i t
  hAratiobr : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
    Aoldbr i t / Anewbr i t ≤ B' ⟨i.val + 1, hi⟩
  hCp_eq : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c, C_plus i t = (-degHbr i t) / Aoldbr i t
  hCm_eq : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
    C_minus ⟨i.val + 1, hi⟩ t = (-degHbr' i t) / Anewbr i t
  f_lat : L_lat → ℝ
  hf_bot : f_lat ⊥ = 0
  hf_nn : ∀ X : L_lat, 0 ≤ f_lat X
  hf_sub : ∀ X Y : L_lat, f_lat (X ⊔ Y) + f_lat (X ⊓ Y) ≤ f_lat X + f_lat Y
  A_join : ℝ
  hA_join : 0 < A_join
  X_last : T_c → L_lat
  hX_last_le : ∀ t : T_c, f_lat (X_last t) / A_join ≤ C_minus ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ t
  C_g_minus : ℝ
  hC_g_minus : C_g_minus ≤ f_lat (Finset.univ.sup X_last) / A_join
  -- (F) `[OAIBSD Thm. 11.16]` retention & `[ChandlerGL §8.5]` translated return parameterized by ANY `m > 0`!
  A_ret_unit : ℝ
  hA_ret_unit : 0 < A_ret_unit
  degS : ℝ
  degS' : ℝ
  degL : ℝ
  degL' : ℝ
  degQ : ℝ
  degQ' : ℝ
  degDual : ℝ
  degDual' : ℝ
  hQ_deg : degQ = degS - degL
  hQ'_deg : degQ' = degS' - degL'
  hS_deg : degS' = degS
  hL_deg : degL ≤ degL'
  hduality : -degDual = degQ
  hduality' : -degDual' = degQ'
  C_final : ℝ
  η_ret : ℝ
  ρ_plus : ℝ
  hη_pos : 0 < η_ret
  hρ_nn : 0 ≤ ρ_plus
  hC_final_eq : C_final =
    (-degDual') / (((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * A_ret_unit)
  f_old_last : ℝ
  f_new_last : ℝ
  K_last : ℝ
  hK_last : 0 < K_last
  hprop84_last :
    (1 / b_cal ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ - 1 / a_st ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ <
      N_0 * (1 / c_cal ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ -
        1 / (c_cal ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ +
          c_cal ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ / (4 * (d_st : ℝ))))) →
    f_new_last ≤ n_cal ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ * f_old_last
  hCg_ge :
    let last : Fin g := ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
    let δ_last : ℝ := c_cal last / (4 * (d_st : ℝ))
    let β_last : ℝ := (a_st last - b_cal last) / (n_st last : ℝ)
    f_old_last / (K_last * ((b_cal last + β_last) * (c_cal last + δ_last))) ≤ C_g_minus
  /-- Finite list of centres `(a_cent, t_cent)` and `[ChandlerGL §8.5]` translated return bound
  holding for EVERY positive return integer `m > 0` (`TeX 3383–3387`); `Step4eC` chooses `m_ret`! -/
  ι_cent : Type
  [instFinCent : Fintype ι_cent]
  a_cent : ι_cent → ℝ
  t_cent : ι_cent → ℝ
  ha_cent : ∀ c : ι_cent, 0 ≤ a_cent c
  hret_for_any_m : ∀ (m : ℕ), 0 < m →
    let last : Fin g := ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
    let a_last : ℝ :=
      ∫ x in (0 : ℝ)..R_cal last,
        (x ^ (g - 1) / (Nat.factorial (g - 1) : ℝ)) *
          ((R_cal last - x) ^ (g * p_cal last) / (Nat.factorial (g * p_cal last) : ℝ))
    (Finset.univ.filter fun k : J => π k = a_row⁻¹).card =
      (J'.subgroupOf π.ker).index * Fintype.card J' →
    (-degDual) / (((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * A_ret_unit) ≤
      f_new_last / (K_last * (a_last * c_cal last)) +
        ((∑ c : ι_cent, a_cent c * (t_cent c) ^ 2) / (4 * (m : ℝ))) * ρ_plus

/-! ### 2. Section 4.3–4.5 Outside Data (`OutsideSec4BlockData`, ZERO `hblock_realization` black box!) -/

/-- Joint symmetric bilinear Gram form on `F_free := (s : ι_blk) → U → (Fin (4 * b_blk s) → ℝ)`
for a multi-block kernel `M_joint` (`OAIBSD Lemmas 12.17–12.18`). -/
def jointBlockGramForm {U ι_blk : Type} [Fintype U] [Fintype ι_blk] {b_blk : ι_blk → ℕ}
    (M_joint : ∀ (s₁ : ι_blk), U → ∀ (s₂ : ι_blk), U →
      Matrix (Fin (4 * b_blk s₁)) (Fin (4 * b_blk s₂)) ℝ)
    (f g : ∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) : ℝ :=
  ∑ s₁ : ι_blk, ∑ u : U, ∑ s₂ : ι_blk, ∑ v : U,
    dotProduct (f s₁ u) ((M_joint s₁ u s₂ v).mulVec (g s₂ v))

/-- Outside inputs for Section 4.3–4.5 (`Lemmas 4.3–4.7` & `§4.5`, `TeX 2115–2829`):
- **Part (A) Lemma 4.3:** Volume `V_vol` and germ `F_vol` with Grönwall differential propagation
  (`OAIBSD (8.32), (8.45), Lemma 8.48`) — `Step4eB` PROVES `V_vol = F_vol`, `0 ≤ fallingFact (b/q) m`,
  and `b/q ∈ ℕ₊`!
- **Part (B) Lemma 4.6:** Two-placement `Q = I` comparison (`Chandler Lemma 7.2`) + joint PSD
  right-`U`-invariant block Gram kernel `M_joint` across ALL blocks `s : ι_blk` (`OAIBSD Lemmas 12.17–12.18`)
  with two-sided parallelogram tests FOR ALL `s : ι_blk` and ALL `a : U`!
- **Part (C) Lemma 4.7 + §4.5 (ZERO `hblock_realization` black box!):** Commuting left `U`-action
  `T_free` on `F_free` (representing the left quaternionic structure of `OAIBSD Lemma 12.18`) +
  real group-algebra central idempotents `centIdemp s : U → ℝ` — `Step4eB` CONSTRUCTS the common
  radical quotient `W`, `R_U`, `L_i`, `L_j`, `V_S s`, `P_cent s`, `W_S s`, `W₁`, `W₂` and PROVES
  orthogonality, `Tr(P_{V_S s} P_cent s) = 4 b_s`, and `4 r ≤ finrank W₁ + finrank W₂`! -/
structure OutsideSec4BlockData
    {U J ι_blk : Type} [Group U] [Fintype U] [Group J] [Fintype J] [Fintype ι_blk]
    (T : Subgroup U) [T.Normal] (lam : T →* ℂˣ) (t_T : T) (c_U : U)
    (φ_J : J →* U) (t_i : J)
    (b_blk : ι_blk → ℕ) where
  -- (A) Lemma 4.3: Volume variation, germ `F_vol`, and `[OAIBSD (8.32)/(8.45)]` Grönwall propagation
  V_k : ℝ → ℝ
  V_del : ℝ
  b_val : ℝ
  q_dim : ℕ
  hV_mono : ∀ s : ℝ, 0 ≤ s → V_k 0 ≤ V_k s
  hV_del : ∀ s : ℝ, 0 ≤ s → V_k s - V_k 0 ≤ s * V_del
  hb_pos : 0 < b_val
  hq_pos : 0 < q_dim
  V_vol : ∀ m : ℕ, Matrix (Fin m) (Fin m) ℝ → ℝ
  F_vol : ∀ m : ℕ, Matrix (Fin m) (Fin m) ℝ → ℝ
  hV_vol_nn : ∀ (m : ℕ) (D : Matrix (Fin m) (Fin m) ℝ), D.PosSemidef → 0 ≤ V_vol m D
  hF_rank1 : ∀ m : ℕ,
    F_vol m (Matrix.of (fun _ _ : Fin m => (1 : ℝ))) = fallingFact (b_val / (q_dim : ℝ)) m
  /-- `[OAIBSD (8.32), (8.45), Lemma 8.48]` differential inequality along a positive-definite segment
  `D_seg` from split start (`V = F` at `0`) to the rank-1 matrix `1_{m×m}` at `1`: `Step4eB` proves
  `g(1) = 0` by Grönwall (`e^{-Cs} g(s)` decreasing) and hence `0 ≤ fallingFact (b_val / q_dim) m`! -/
  hvol_gronwall : ∀ m : ℕ,
    ∃ (g_diff g_diff' : ℝ → ℝ) (C_gron : ℝ),
      g_diff 0 = 0 ∧
      g_diff 1 = V_vol m (Matrix.of (fun _ _ : Fin m => (1 : ℝ))) -
        F_vol m (Matrix.of (fun _ _ : Fin m => (1 : ℝ))) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g_diff s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g_diff (g_diff' s) s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, g_diff' s ≤ C_gron * g_diff s) ∧
      -- Also symmetric bound for `F - V` (or `g_diff = |V - F|²`):
      V_vol m (Matrix.of (fun _ _ : Fin m => (1 : ℝ))) ≥
        F_vol m (Matrix.of (fun _ _ : Fin m => (1 : ℝ))) - g_diff 1
  -- (B) Lemma 4.6: Two-placement `Q = I` (`Chandler Lemma 7.2`) & joint PSD block Gram kernel `M_joint`
  M_joint : ∀ (s₁ : ι_blk), U → ∀ (s₂ : ι_blk), U →
    Matrix (Fin (4 * b_blk s₁)) (Fin (4 * b_blk s₂)) ℝ
  hM_symm : ∀ s₁ u s₂ v, (M_joint s₁ u s₂ v)ᵀ = M_joint s₂ v s₁ u
  hM_psd : ∀ f : (∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)),
    0 ≤ jointBlockGramForm M_joint f f
  hM_trans : ∀ (s₁ : ι_blk) (u : U) (s₂ : ι_blk) (v g : U),
    M_joint s₁ (u * g) s₂ (v * g) = M_joint s₁ u s₂ v
  hM_one : ∀ s : ι_blk, M_joint s 1 s 1 = 1
  /-- Two-placement `[Chandler Lemma 7.2]` variance-collapse test confirming `Q = I` (`TeX 2669–2686`). -/
  α_pl : Type
  Ω_pl : Finset α_pl
  p_pl : α_pl → ℝ
  X_pl : α_pl → ℝ
  Y_pl : α_pl → ℝ
  hp_pl_nn : ∀ ω ∈ Ω_pl, 0 ≤ p_pl ω
  hX_pl_nn : ∀ ω ∈ Ω_pl, 0 ≤ X_pl ω
  hY_pl_nn : ∀ ω ∈ Ω_pl, 0 ≤ Y_pl ω
  hpl_mean : ∑ ω ∈ Ω_pl, p_pl ω * X_pl ω = ∑ ω ∈ Ω_pl, p_pl ω * Y_pl ω
  hpl_sq_le : ∑ ω ∈ Ω_pl, p_pl ω * (X_pl ω) ^ 2 ≤ ∑ ω ∈ Ω_pl, p_pl ω * (Y_pl ω) ^ 2
  hpl_cond_mean : ∑ ω ∈ Ω_pl, p_pl ω * (X_pl ω * Y_pl ω) = ∑ ω ∈ Ω_pl, p_pl ω * (Y_pl ω) ^ 2
  /-- Representatives of `U ⧸ T` and real simple algebra traces `τ_blk s : U → ℝ` with central
  idempotents `centIdemp s : U → ℝ` (`TeX 2786–2815`). -/
  rep : U ⧸ T → U
  hrep : ∀ q : U ⧸ T, (rep q : U ⧸ T) = q
  τ_blk : ι_blk → U → ℝ
  centIdemp : ι_blk → U → ℝ
  hcent_symm : ∀ (s : ι_blk) (u : U), centIdemp s u⁻¹ = centIdemp s u
  hcent_conj : ∀ (s : ι_blk) (g u : U), centIdemp s (g * u * g⁻¹) = centIdemp s u
  hcent_idem : ∀ (s : ι_blk) (u : U),
    ((Fintype.card U : ℝ)⁻¹) * ∑ v : U, centIdemp s v * centIdemp s (v⁻¹ * u) = centIdemp s u
  hcent_orth : ∀ (s t : ι_blk), s ≠ t → ∀ u : U,
    ((Fintype.card U : ℝ)⁻¹) * ∑ v : U, centIdemp s v * centIdemp t (v⁻¹ * u) = 0
  hcent_norm : ∀ s : ι_blk,
    ((Fintype.card U : ℝ)⁻¹) * ∑ a : U, centIdemp s a * τ_blk s a = 1
  /-- Two-sided conditional-expectation parallelogram test inequalities (`OAIBSD (4.4)`) for EVERY
  block `s : ι_blk` and EVERY test element `a : U` (`TeX 2652–2704`)! -/
  hpara_all : ∀ (s : ι_blk) (a : U),
    let M_bar : Matrix (Fin (4 * b_blk s)) (Fin (4 * b_blk s)) ℝ :=
      ((2 * (T.index : ℝ))⁻¹) •
        ∑ q : U ⧸ T,
          (M_joint s 1 s (rep q * a * (rep q)⁻¹) + M_joint s 1 s (rep q * a⁻¹ * (rep q)⁻¹))
    ∃ (α_ev : Type) (Ω_ev : Finset α_ev) (p_ev : α_ev → ℝ)
      (Y₁ Y₂ R₁₂ : Matrix (Fin (4 * b_blk s)) (Fin (4 * b_blk s)) ℝ)
      (U₁ U₂ : α_ev → Matrix (Fin (4 * b_blk s)) (Fin (4 * b_blk s)) ℝ),
      (∑ ω ∈ Ω_ev, p_ev ω = 1) ∧
      IsUnit Y₁.det ∧ IsUnit Y₂.det ∧ IsUnit R₁₂.det ∧
      (∀ ω ∈ Ω_ev, U₁ ω * (U₁ ω)ᵀ = 1) ∧ (∀ ω ∈ Ω_ev, U₂ ω * (U₂ ω)ᵀ = 1) ∧
      (∀ ω ∈ Ω_ev, (U₁ ω)ᵀ * U₁ ω = 1) ∧ (∀ ω ∈ Ω_ev, (U₂ ω)ᵀ * U₂ ω = 1) ∧
      (∀ ω ∈ Ω_ev, (U₁ ω)ᵀ * U₂ ω = R₁₂) ∧
      (∀ z₁ z₂ : Fin (4 * b_blk s) → ℝ,
        let C₁ := fun ω => U₁ ω * Y₁
        let C₂ := fun ω => U₂ ω * Y₂
        ∑ ω ∈ Ω_ev, p_ev ω *
            (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) +
              2 * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * M_bar * C₂ ω).mulVec z₂)) ≤
          ∑ ω ∈ Ω_ev, p_ev ω *
            (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) +
              2 * τ_blk s a * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * C₂ ω).mulVec z₂))) ∧
      (∀ z₁ z₂ : Fin (4 * b_blk s) → ℝ,
        let C₁ := fun ω => U₁ ω * Y₁
        let C₂ := fun ω => U₂ ω * Y₂
        ∑ ω ∈ Ω_ev, p_ev ω *
            (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) -
              2 * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * M_bar * C₂ ω).mulVec z₂)) ≤
          ∑ ω ∈ Ω_ev, p_ev ω *
            (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) -
              2 * τ_blk s a * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * C₂ ω).mulVec z₂)))
  -- (C) Left `U`-action `T_free` on `F_free` (`OAIBSD Lemma 12.18`) commuting with right `U`-translation
  --     and preserving `jointBlockGramForm M_joint` (NO `hblock_realization` black box!)
  T_free : U → ((∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) →ₗ[ℝ]
                (∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)))
  hT_free_one : T_free 1 = LinearMap.id
  hT_free_mul : ∀ u v : U, T_free (u * v) = (T_free u).comp (T_free v)
  hT_free_gram : ∀ (u : U) (f g : ∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)),
    jointBlockGramForm M_joint (T_free u f) g = jointBlockGramForm M_joint f (T_free u⁻¹ g)
  hT_free_commR : ∀ (u g : U) (f : ∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) (s : ι_blk) (v : U),
    T_free u (fun s' v' => f s' (v' * g)) s v = T_free u f s (v * g)
  hT_free_wt : ∀ (t' : T) (f : ∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)),
    T_free (t' : U) f = (lam t' : ℂ).re • f + (lam t' : ℂ).im • T_free (t_T : U) f
  /-- On the radical quotient `W = F_free ⧸ rad(M_joint)`, `R_U(φ_J t_i)² = -1` (since `t_i² = -1`
  acts by `-1` on every positive block), and Wedderburn simple-algebra trace uniqueness
  (`TeX 2808–2811`): on any finite-dimensional real `U`-space `W_S` fixed pointwise by the central
  idempotent `centIdemp s`, the trace of `R_S u` equals `(finrank ℝ W_S) * τ_blk s u`! -/
  hI_sq_gram : ∀ (f g : ∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)),
    jointBlockGramForm M_joint (fun s v => f s (v * (φ_J t_i * φ_J t_i))) g =
      -(jointBlockGramForm M_joint f g)
  hwedderburn_trace : ∀ (s : ι_blk) (W_S : Type)
    [NormedAddCommGroup W_S] [InnerProductSpace ℝ W_S] [FiniteDimensional ℝ W_S]
    (R_S : U → (W_S ≃ₗᵢ[ℝ] W_S)),
    R_S 1 = LinearIsometryEquiv.refl ℝ W_S →
    (∀ g₁ g₂ : U, R_S (g₁ * g₂) = (R_S g₁).trans (R_S g₂)) →
    (∀ w : W_S, ((Fintype.card U : ℝ)⁻¹) • ∑ u : U, (centIdemp s u) • (R_S u w) = w) →
    ∀ u : U, LinearMap.trace ℝ W_S (R_S u).toLinearMap = (Module.finrank ℝ W_S : ℝ) * τ_blk s u

/-- Normalized block character weight `τ_S(e_{γ · ψ})` (`TeX 2812–2818`) computed directly from
`τ_blk s : U → ℝ`, `φ_J : J →* U`, `t_i : J`, `π : J →* H`, `γ : J →* ℂˣ`, and `ψ : H →* ℂˣ`. -/
noncomputable def blockCharWeight {U J H ι_blk : Type} [Group U] [Group J] [Fintype J] [Group H]
    (τ_blk : ι_blk → U → ℝ) (φ_J : J →* U) (t_i : J)
    (π : J →* H) (γ : J →* ℂˣ) (ψ : H →* ℂˣ) (s : ι_blk) : ℝ :=
  ((Fintype.card J : ℝ)⁻¹) *
    ∑ k : J,
      ((((γ k : ℂ) * (ψ (π k) : ℂ))⁻¹).re * τ_blk s (φ_J k) +
       (((γ k : ℂ) * (ψ (π k) : ℂ))⁻¹).im * τ_blk s (φ_J (k * t_i)))

end BSDArtinCMRM.Inputs
