-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.BlockEnergyDefs
public import BSDArtinCMRM.Defs.CalibrationDefs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Algebra.Quaternion

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators Matrix Classical
open Filter Topology

/-! ### Pure Definitions for Block 5 (`Block5BundleDefs.lean`, `TeX 1835–3895`)

Zero `Proofs/` imports. Packages the unified, causally-wired Section 4–6 geometric bundle
(`Prop64GeometricBundleNonreal`, `Prop64GeometricBundleReal`, `Prop64GeometricBundle`) wiring ALL
plain-algebra, linear-algebra, finite-field, real-constants, and duration-restriction steps
(`Steps 1a, 1b, 2a, 2b, 3a, 4a, 4b, 4c, 4d`) on one point family `Q`, one dimension `g`, one
surjection `π : J →* H`, and the Section 5-defined strictly positive
`R_star = exp(g/2 + 4g²) * ∑ C0_tc + η_ret * ρ_plus`.
-/

/-- Displayed scalar parameter and eventual prime-error inequalities of Proposition 6.3
(`TeX 3657–3715`) for fixed positive `g, l₀, n, N, κ, a₀, a₁, D₁, p`, with
`Φ(x) = x ^ g / (g! * κ)` (not presupposing the final minor-gap bound). -/
def Prop63BracketParams (g l₀ n N : ℕ) (κ a₀ a₁ D₁ p : ℝ)
    (c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ : ℝ) : Prop :=
  let Φ : ℝ → ℝ := fun x => x ^ g / ((Nat.factorial g : ℝ) * κ)
  0 < c_star ∧ 0 < ξ ∧ 0 < t ∧ 0 < γ ∧ 0 < δ' ∧ δ' < 1 / 20 ∧
  0 < β ∧ 0 < α ∧ 0 < ε ∧ 0 < ℓ ∧ 0 < h' ∧ h' < ℓ ∧ 0 < ρ ∧ 1 < Q₀ ∧
  t < c_star / 12 ∧
  (l₀ : ℝ) * a₁ * c_star < 1 ∧
  (l₀ : ℝ) ^ 2 * c_star + 2 * ξ + 2 * t < 1 / 10 ∧
  a₁ * ((l₀ : ℝ) ^ 2 * c_star + t) < 1 / 4 ∧
  (1 - γ) * Φ t ≤ Φ ((1 - δ') * t) ∧
  ((1 + γ) / (1 - γ)) * Φ ((1 + 5 * δ') * t) ≤ (1 + 5 * γ) * Φ t ∧
  2 * β / a₀ < δ' * t / 4 ∧
  α < γ ^ 2 * Φ t / 100 ∧
  ε * (1 + 4 / β) < min (α / 100) (β / 4) ∧
  Real.exp ℓ - 1 < α * ((1 / 2) * Φ (β / a₀)) / 100 ∧
  h' * Real.log p < 1 / 4 ∧
  ρ < min t (γ * h') ∧
  (∀ q : ℝ, Q₀ < q → 2 * (n : ℝ) * (N : ℝ) * D₁ / (ρ * Real.log q) < γ * Φ t)

/-- Complex scalar action `z •_i w = (Re z) • w + (Im z) • L_i w` induced by a real linear
isometry `L_i` of square `-1`. -/
def cSmulOfIsom {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L_i : W →ₗᵢ[ℝ] W) (z : ℂ) (w : W) : W :=
  z.re • w + z.im • L_i w

/-- The `E`-linear point combination map `v ↦ ∑_{i, a} v(i, a) • Q(i, a)` built directly from `Q`. -/
def pointMapNonreal {E H W_mw : Type} [Field E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw] {r : ℕ} (Q : Fin r × H → W_mw) :
    (Fin r × H → E) →ₗ[E] W_mw where
  toFun := fun v => ∑ i : Fin r, ∑ a : H, v (i, a) • Q (i, a)
  map_add' := fun v₁ v₂ => by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := fun c v => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum]

/-- The real-character `E`-linear point combination map `w ↦ ∑_i w i • Q i` built directly from `Q`. -/
def pointMapReal {E W_mw : Type} [Field E] [AddCommGroup W_mw] [Module E W_mw]
    {r : ℕ} (Q : Fin r → W_mw) : (Fin r → E) →ₗ[E] W_mw where
  toFun := fun w => ∑ i : Fin r, w i • Q i
  map_add' := fun w₁ w₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := fun c w => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum]

/-- **Unified Causal Nonreal Prop. 6.4 Geometric Bundle (`Prop64GeometricBundleNonreal`):**
Causally integrates ALL 9 plain-algebra/LA/finite-field/real-constants/duration-restriction steps
(`1a, 1b, 2a, 2b, 3a, 4a, 4b, 4c, 4d`) across Sections 4–6 on one point family `Q`, one dimension
`g`, one surjection `π : J →* H`, and the Section 5-defined strictly positive `R_star > 0`. -/
structure Prop64GeometricBundleNonreal
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ) where
  -- Shared types and point family `Q`
  U : Type
  G_fin : Type
  J : Type
  ι_blk : Type
  T_c : Type
  L_lat : Type
  α_supp : Type
  γ_pl : Type
  β_pl : Type
  ι_arch : Type
  ι_bad : Type
  [instGroupU : Group U]
  [instFinU : Fintype U]
  [instGroupGfin : Group G_fin]
  [instGroupJ : Group J]
  [instFinJ : Fintype J]
  [instFinBlk : Fintype ι_blk]
  [instFinTc : Fintype T_c]
  [instLat : Lattice L_lat]
  [instOrderBot : OrderBot L_lat]
  [instFinArch : Fintype ι_arch]
  Q : Fin r × H → W_mw
  -- Section 4 + Steps 4a, 4b, 4e-A, 4e-B: Gram kernel `M`, faithful coordinates deriving `hconj`/`hlam_c2`, orthogonal subspaces constructing projections
  d_blk : ℕ
  M : U → U → Matrix (Fin d_blk) (Fin d_blk) ℝ
  hM_symm : ∀ u v, (M u v)ᵀ = M v u
  hM_psd : ∀ f : U → (Fin d_blk → ℝ), 0 ≤ blockGramForm M f f
  hM_trans : ∀ u v g_u : U, M (u * g_u) (v * g_u) = M u v
  hM_one : M 1 1 = 1
  T_sub : Subgroup U
  lam_T : T_sub →* ℂˣ
  t_T : T_sub
  t_neg1 : T_sub
  hlam_t : (lam_T t_T : ℂ) = Complex.I
  hlam_neg1 : (lam_T t_neg1 : ℂ) = -1
  c_U : U
  coord : U →* (ι_blk → (Quaternion ℝ)ˣ) × G_fin
  hcoord_inj : Function.Injective coord
  hcoord_T_fin : ∀ t : T_sub, (coord (t : U)).2 = 1
  hcoord_T_blk : ∀ (t : T_sub) (k : ι_blk),
    (((coord (t : U)).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
      ⟨(lam_T t : ℂ).re, (lam_T t : ℂ).im, 0, 0⟩
  hcoord_c_fin : (coord c_U).2 * (coord c_U).2 = 1
  hcoord_c_blk : ∀ k : ι_blk,
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      (((coord c_U).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
        (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨a, b, 0, 0⟩
  φ_J : J → U
  t_i : J
  π : J →* H
  hπ_surj : Function.Surjective π
  γ : J →* ℂˣ
  b_blk : ι_blk → ℕ
  τe : ι_blk → ℝ
  hτ : ∀ s, 0 ≤ τe s ∧ τe s ≤ 1
  hsum : ∑ s, (b_blk s : ℝ) * τe s = (r : ℝ)
  hstruct : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (V_S : Submodule ℝ W) (e₀ : EuclideanSpace ℝ (Fin d_blk) ≃ₗᵢ[ℝ] V_S)
    (R_U : U → (W ≃ₗᵢ[ℝ] W)),
    (R_U 1 = LinearIsometryEquiv.refl ℝ W) →
    (∀ g₁ g₂ : U, R_U (g₁ * g₂) = (R_U g₁).trans (R_U g₂)) →
    (⨆ u : U, V_S.map (R_U u).toLinearMap) = ⊤ →
    (∀ (u : U) (x y : EuclideanSpace ℝ (Fin d_blk)),
      inner ℝ (e₀ x : W) (R_U u (e₀ y : W)) = dotProduct x.ofLp ((M 1 u).mulVec y.ofLp)) →
    ∃ (T_S : U →* (W →L[ℝ] W)ˣ) (W₁ W₂ : Submodule ℝ W)
      (V_blk : ι_blk → Submodule ℝ W)
      (_e_blk : ∀ s : ι_blk, EuclideanSpace ℝ (Fin (4 * b_blk s)) ≃ₗᵢ[ℝ] V_blk s),
      (∀ u : U, star ((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) =
        ((T_S u⁻¹ : (W →L[ℝ] W)ˣ) : W →L[ℝ] W)) ∧
      (∀ t' : T_sub, ((T_S (t' : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) =
        (lam_T t' : ℂ).re • (1 : W →L[ℝ] W) +
        (lam_T t' : ℂ).im • ((T_S (t_T : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W)) ∧
      (∀ w, R_U (φ_J t_i) (R_U (φ_J t_i) w) = -w) ∧
      (∀ (u : U) (w : W), ((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) (R_U (φ_J t_i) w) =
        R_U (φ_J t_i) (((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) w)) ∧
      (∀ u ∈ W₁, ∀ v ∈ W₂, inner ℝ u v = 0) ∧
      (∀ u ∈ W₁, ((T_S (t_T : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u ∈ W₁) ∧
      (∀ u ∈ W₁, ((T_S c_U : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u ∈ W₁) ∧
      (∀ u ∈ W₁, R_U (φ_J t_i) u ∈ W₁) ∧
      (∀ v ∈ W₂, ((T_S (t_T : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) v ∈ W₂) ∧
      (∀ v ∈ W₂, ((T_S c_U : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) v ∈ W₂) ∧
      (∀ v ∈ W₂, R_U (φ_J t_i) v ∈ W₂) ∧
      (∀ u ∈ W₁, R_U (φ_J t_i) u = ((T_S (t_T : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u →
        ∀ k : J, R_U (φ_J k) u =
          ((γ k : ℂ) * (χ (π k) : ℂ)).re • u +
          ((γ k : ℂ) * (χ (π k) : ℂ)).im • ((T_S (t_T : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u) ∧
      (∀ v ∈ W₂, R_U (φ_J t_i) v = ((T_S (t_T : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) v →
        ∀ k : J, R_U (φ_J k) v =
          ((γ k : ℂ) * ((χ⁻¹) (π k) : ℂ)).re • v +
          ((γ k : ℂ) * ((χ⁻¹) (π k) : ℂ)).im • ((T_S (t_T : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) v) ∧
      (∀ s t : ι_blk, s ≠ t → ∀ x ∈ V_blk s, ∀ y ∈ V_blk t, inner ℝ x y = 0) ∧
      (⨆ s : ι_blk, V_blk s) = W₁ ⊔ W₂
  -- Section 5 + Steps 4c & 4d: Prop. 5.4 constant tracking, simplex calibration, cosets, retention, `R_star > 0`
  g : ℕ
  hg_eq : g = Module.finrank ℚ E
  d_st : ℕ
  hg : 1 ≤ g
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
  hQ_st : ∀ i, 0 < Q_st i
  ha_st : ∀ i, 0 < a_st i
  hb_cal : ∀ i, 0 < b_cal i
  hc_cal : ∀ i, 0 < c_cal i
  hWi_def : ∀ i : Fin g, W_i_st i = W_st * (1 + 4 * ((g - (i.val + 1) : ℕ) : ℝ) * s_st)
  hUi_def : ∀ i : Fin g, U_i_st i = U_star_st * (1 - 4 * ((i.val + 1 : ℕ) : ℝ) * s_st)
  hAi_def : ∀ i : Fin g, A_i_st i = A_star * (1 + ((g - (i.val + 1) : ℕ) : ℝ) / (d_st : ℝ))
  hb_lo : ∀ i, (1 - s_st / 10) * T_0_st ≤ Q_st i * b_cal i
  hb_hi : ∀ i, Q_st i * b_cal i ≤ (1 + s_st / 10) * T_0_st
  ha_lo : ∀ i, (1 - s_st / 10) * W_i_st i ≤ Q_st i * a_st i
  hc_hi : ∀ i, Q_st i * c_cal i ≤ (1 + s_st / 10) * A_i_st i
  n_st : Fin g → ℕ
  hn_round : ∀ i : Fin g,
    |(n_st i : ℝ) - (Q_st i * a_st i - Q_st i * b_cal i) / (U_i_st i - Q_st i * b_cal i)| ≤ 1 / 2
  r_phys : Fin g → Fin (2 * g) → ℝ
  hr_phys : ∀ (i : Fin g) (k : Fin (2 * g)), 0 ≤ r_phys i k ∧ r_phys i k ≤ 1 + 2 / (d_st : ℝ)
  p_cal : Fin g → ℕ
  R_cal : Fin g → ℝ
  hR_cal : ∀ i, 0 < R_cal i
  n_cal : Fin g → ℝ
  hn_cal : ∀ i, 0 ≤ n_cal i
  hA_step_le : ∀ i : Fin g,
    let δ_i : ℝ := c_cal i / (4 * (d_st : ℝ))
    let β_i : ℝ := (a_st i - b_cal i) / (n_st i : ℝ)
    n_cal i * (b_cal i + β_i) * (c_cal i + δ_i) /
      (((R_cal i) ^ (g * (p_cal i + 1)) / (Nat.factorial (g * (p_cal i + 1)) : ℝ)) * c_cal i) ≤
    ((1 + b_cal i / β_i) * (1 + δ_i / c_cal i)) ^ d_st
  f_old : Fin g → T_c → ℝ
  f_new : Fin g → T_c → ℝ
  K_pass : Fin g → T_c → ℝ
  hf_stage : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c, f_new i t ≤ n_cal i * f_old i t
  hK_pass : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c, 0 < K_pass i t
  B' : Fin g → ℝ
  hB0 : ∀ i, 0 ≤ B' i
  hB_phys : ∀ i : Fin g, B' i ≤ (∏ k : Fin (2 * g), r_phys i k) ^ d_st
  C0_tc : T_c → ℝ
  hC0_tc : ∀ t, 0 ≤ C0_tc t
  hC0_sum_pos : 0 < ∑ t : T_c, C0_tc t
  C_minus : Fin g → T_c → ℝ
  C_plus : Fin g → T_c → ℝ
  hC_plus_nn : ∀ i t, 0 ≤ C_plus i t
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
  -- Step 4e-C: `[OAIRH (5.3)]` saturated integral image bridge inputs (deriving `hbridge0` & `hbridge`!)
  degH0 : T_c → ℝ
  degH0' : T_c → ℝ
  degK0 : T_c → ℝ
  Aold0 : T_c → ℝ
  Anew0 : T_c → ℝ
  hdeg0 : ∀ t, degH0 t - degK0 t ≤ degH0' t
  hker0 : ∀ t, degK0 t ≤ 0
  hAold0 : ∀ t, 0 < Aold0 t
  hAnew0 : ∀ t, 0 < Anew0 t
  hAratio0 : ∀ t, Aold0 t / Anew0 t ≤ B' ⟨0, hg⟩
  hC0_eq : ∀ t, C0_tc t = (-degH0 t) / Aold0 t
  hCm0_eq : ∀ t, C_minus ⟨0, hg⟩ t = (-degH0' t) / Anew0 t
  degHbr : Fin g → T_c → ℝ
  degHbr' : Fin g → T_c → ℝ
  degKbr : Fin g → T_c → ℝ
  Aoldbr : Fin g → T_c → ℝ
  Anewbr : Fin g → T_c → ℝ
  hdegbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, degHbr i t - degKbr i t ≤ degHbr' i t
  hkerbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, degKbr i t ≤ 0
  hAoldbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, 0 < Aoldbr i t
  hAnewbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, 0 < Anewbr i t
  hAratiobr : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
    Aoldbr i t / Anewbr i t ≤ B' ⟨i.val + 1, hi⟩
  hCp_eq : ∀ (i : Fin g), i.val + 1 < g → ∀ t, C_plus i t = (-degHbr i t) / Aoldbr i t
  hCm_eq : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
    C_minus ⟨i.val + 1, hi⟩ t = (-degHbr' i t) / Anewbr i t
  f_lat : L_lat → ℝ
  hf_bot : f_lat ⊥ = 0
  hf_nn : ∀ X, 0 ≤ f_lat X
  hf_sub : ∀ X Y, f_lat (X ⊔ Y) + f_lat (X ⊓ Y) ≤ f_lat X + f_lat Y
  A_join : ℝ
  hA_join : 0 < A_join
  X_last : T_c → L_lat
  hX_last_le : ∀ t : T_c, f_lat (X_last t) / A_join ≤ C_minus ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ t
  C_g_minus : ℝ
  hC_g_minus : C_g_minus ≤ f_lat (Finset.univ.sup X_last) / A_join
  J' : Subgroup J
  hJ' : J' ≤ π.ker
  a_row : H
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
  hηρ_nn : 0 ≤ η_ret * ρ_plus
  hC_final_eq : C_final =
    (-degDual') / (((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * A_ret_unit)
  -- Step 4e-C: `[ChandlerGL Prop. 8.4 & §8.5]` final-stage inputs (deriving `hpre_retain`!)
  f_old_last : ℝ
  f_new_last : ℝ
  K_last : ℝ
  hK_last : 0 < K_last
  hf_last : f_new_last ≤ n_cal ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ * f_old_last
  hCg_ge :
    let last : Fin g := ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
    let δ_last : ℝ := c_cal last / (4 * (d_st : ℝ))
    let β_last : ℝ := (a_st last - b_cal last) / (n_st last : ℝ)
    f_old_last / (K_last * ((b_cal last + β_last) * (c_cal last + δ_last))) ≤ C_g_minus
  hret_row :
    let last : Fin g := ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
    let a_last : ℝ :=
      ∫ x in (0 : ℝ)..R_cal last,
        (x ^ (g - 1) / (Nat.factorial (g - 1) : ℝ)) *
          ((R_cal last - x) ^ (g * p_cal last) / (Nat.factorial (g * p_cal last) : ℝ))
    (-degDual) / (((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * A_ret_unit) ≤
      f_new_last / (K_last * (a_last * c_cal last)) + η_ret * ρ_plus
  -- Section 6.3–6.4 + Steps 1a, 1b, 1c-3: `B`-rational projective coordinates, separated outside jet/length facts
  l₀ : ℕ
  n_B : ℕ
  N_cut : ℕ
  hl₀ : 0 < l₀
  hn_B : 0 < n_B
  hN_cut : 0 < N_cut
  P_base : Type
  K_alg : Type
  [instFieldP : Field P_base]
  [instFieldK : Field K_alg]
  [instAlgPK : Algebra P_base K_alg]
  Y_coord : W_mw → (Fin l₀ → K_alg)
  hY_nz : ∀ x : W_mw, Y_coord x ≠ 0
  hY_sep : ∀ x y : W_mw, x ≠ y → ∀ c : K_alg, Y_coord x ≠ c • Y_coord y
  κ_euler : ℝ
  a₀ : ℝ
  a₁ : ℝ
  D₁ : ℝ
  p_ret : ℝ
  hκ_euler : 0 < κ_euler
  ha₀ : 0 < a₀
  ha₁ : 0 < a₁
  hD₁ : 0 < D₁
  hp_ret : 1 < p_ret
  hsep : ∀ (i : Fin r) (a : H), Q (i, 1) ≠ ρE a⁻¹ (Q (i, a)) →
    ∀ (c_star ξ t γ_p δ' β α ε ℓ h' ρ Q₀ : ℝ),
      Prop63BracketParams g l₀ n_B N_cut κ_euler a₀ a₁ D₁ p_ret c_star ξ t γ_p δ' β α ε ℓ h' ρ Q₀ →
      let v : ℝ := t ^ g / ((Nat.factorial g : ℝ) * κ_euler)
      ∃ (α₁ α₂ 𝕜 R_jet V_cut M_jet : Type) (_ : Field 𝕜)
        (_ : CommRing R_jet) (_ : Algebra 𝕜 R_jet)
        (_ : AddCommGroup V_cut) (_ : Module 𝕜 V_cut) (_ : FiniteDimensional 𝕜 V_cut)
        (_ : AddCommGroup M_jet) (_ : Module 𝕜 M_jet) (_ : Module R_jet M_jet)
        (_ : IsScalarTower 𝕜 R_jet M_jet)
        (red_w : K_alg → 𝕜) (n_jet : R_jet) (k_pow : ℕ)
        (ι_jet : V_cut →ₗ[𝕜] M_jet) (W_out : Submodule 𝕜 M_jet) (_ : FiniteDimensional 𝕜 W_out)
        (T₁ : Finset α₁) (T₂ : Finset α₂) (s₁ : α₁ → ℝ) (s₂ : α₂ → ℝ)
        (b₁ b₂ dur μ_amb len_out_T len_out_S : ℝ)
        (μ_low μ_high err₂ μ_surv len_out_m : Fin l₀ × Fin l₀ → ℝ),
        let x_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord (Q (i, 1)) j)
        let y_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord (ρE a⁻¹ (Q (i, a))) j)
        y_pt ≠ 0 ∧ (∀ c : 𝕜, x_pt ≠ c • y_pt) ∧ IsNilpotent n_jet ∧ Function.Injective ι_jet ∧
        T₁.Nonempty ∧ T₂.Nonempty ∧ (∀ x ∈ T₁, s₁ x ≤ 0) ∧ (∀ x ∈ T₂, s₂ x ≤ 0) ∧
        0 < b₁ ∧ 0 < b₂ ∧ 0 < dur ∧
        -(2 * β + ε + 4 * ε / β) * D₁ * b₁ ≤ ((T₁.card : ℝ)⁻¹) * ∑ x ∈ T₁, s₁ x ∧
        -(2 * β + ε + 4 * ε / β) * D₁ * b₂ ≤ ((T₂.card : ℝ)⁻¹) * ∑ x ∈ T₂, s₂ x ∧
        0 < μ_amb ∧ μ_amb ≤ (1 + 5 * γ_p) * v ∧
        (∀ m, (1 - 2 * γ_p) * v ≤ μ_low m) ∧
        (∀ m, (1 - γ_p) * (1 - 2 * γ_p) * v - γ_p * v ≤ μ_high m) ∧
        (∀ m, err₂ m ≤ α / 10) ∧
        (∀ m, μ_low m + μ_high m - μ_amb - err₂ m ≤ μ_surv m) ∧
        (∀ m, len_out_m m / (dur * ((T₁.card : ℝ) * (T₂.card : ℝ))) ≤ 1 - μ_surv m / μ_amb) ∧
        len_out_T ≤ ∑ m : Fin l₀ × Fin l₀, len_out_m m ∧
        0 ≤ len_out_S ∧ len_out_S ≤ len_out_T ∧
        let S₁ := T₁.filter (fun x => -(4 * β * D₁ * b₁) ≤ s₁ x)
        let S₂ := T₂.filter (fun x => -(4 * β * D₁ * b₂) ≤ s₂ x)
        Module.finrank 𝕜 V_cut = S₁.card * S₂.card ∧
        dur * (Module.finrank 𝕜 W_out : ℝ) ≤ len_out_S ∧
        (∀ (r_c s_c : Fin l₀) (v_cut : V_cut),
          ((algebraMap 𝕜 R_jet (x_pt r_c * y_pt s_c - x_pt s_c * y_pt r_c) + n_jet) ^ k_pow) •
            ι_jet v_cut ∈ W_out)
  -- Section 6.4 + Steps 2a, 2b, 2c-2: Guarded support & actual coordinate-ratio field descent for `Q`
  T_supp : Finset α_supp
  hT_supp : T_supp.Nonempty
  s_supp : α_supp → ℝ
  hs_supp : ∀ x ∈ T_supp, s_supp x ≤ 0
  β_supp : ℝ
  D1_supp : ℝ
  b_supp : ℝ
  ε_supp : ℝ
  hβ_supp : 0 < β_supp
  hD1_supp : 0 < D1_supp
  hb_supp : 0 < b_supp
  hε_supp : 0 ≤ ε_supp
  hε_supp_small : ε_supp + 4 * ε_supp / β_supp ≤ β_supp / 4
  havg_supp : -(2 * β_supp + ε_supp + 4 * ε_supp / β_supp) * D1_supp * b_supp ≤
    ((T_supp.card : ℝ)⁻¹) * ∑ x ∈ T_supp, s_supp x
  a1_dr : ℝ
  N_dr : ℝ
  ρ_dr : ℝ
  ha1_dr : 0 < a1_dr
  hN_dr : 1 ≤ N_dr
  hρ_dr : 0 < ρ_dr
  Q_dr_seq : ℕ → Finset ℕ
  hQ_dr_top : Filter.Tendsto (fun n => ∑ q ∈ Q_dr_seq n, Real.log (q : ℝ) / (q : ℝ))
    Filter.atTop Filter.atTop
  h_deg : ℕ
  hh_deg : 1 ≤ h_deg
  j₀ : Fin r × H → Fin l₀
  hj₀ : ∀ p, Y_coord (Q p) (j₀ p) ≠ 0
  hfin_ratio : ∀ (p : Fin r × H) (j : Fin l₀),
    FiniteDimensional P_base
      (IntermediateField.adjoin P_base ({Y_coord (Q p) j / Y_coord (Q p) (j₀ p)} : Set K_alg))
  π_P : ℝ → ℝ
  π_Pa : Fin r × H → Fin l₀ → ℝ → ℝ
  C_excl : Fin r × H → Fin l₀ → ℝ
  hC_excl : ∀ p j, 0 ≤ C_excl p j
  hπ_top : Filter.Tendsto π_P Filter.atTop Filter.atTop
  hratio : ∀ p j, Filter.Tendsto (fun x => π_Pa p j x / π_P x) Filter.atTop (nhds 1)
  hlocal_guarded : ∀ (p : Fin r × H) (j : Fin l₀), j ≠ j₀ p →
    let d_pj : ℕ :=
      Module.finrank P_base
        (IntermediateField.adjoin P_base ({Y_coord (Q p) j / Y_coord (Q p) (j₀ p)} : Set K_alg))
    let S_pref := T_supp.filter (fun x => -(4 * β_supp * D1_supp * b_supp) ≤ s_supp x)
    let b' : ℝ := (Nat.ceil (10 * N_dr / ρ_dr) : ℝ)
    let drift : ℝ := (98 / 100 : ℝ) * ρ_dr / (a1_dr * b' * N_dr) - 2 / (a1_dr * b' ^ 2)
    ((7 / 16 : ℝ) * (T_supp.card : ℝ) ≤ (S_pref.card : ℝ) ∧
     0 < drift ∧
     (∀ Thr : ℝ, ∃ n : ℕ, Thr < drift * ∑ q ∈ Q_dr_seq n, Real.log (q : ℝ) / (q : ℝ))) →
    ∀ᶠ x : ℝ in Filter.atTop,
      ∃ (W_x : Finset γ_pl) (P_w : γ_pl → Finset β_pl) (f : γ_pl → β_pl → ℕ) (κ : γ_pl → β_pl → ℝ),
        (∀ w ∈ W_x,
          (∀ v ∈ P_w w, 1 ≤ f w v) ∧ (∑ v ∈ P_w w, f w v = h_deg * d_pj) ∧
          (∀ v ∈ P_w w, 0 ≤ κ w v ∧ κ w v ≤ 1) ∧
          (∀ v ∈ P_w w, 1 < f w v →
            ∃ (k_res K_res V_loc M_v : Type) (_ : Field k_res) (_ : Fintype k_res)
              (_ : Field K_res) (_ : Algebra k_res K_res) (_ : FiniteDimensional k_res K_res)
              (_ : AddCommGroup V_loc) (_ : Module K_res V_loc) (_ : FiniteDimensional K_res V_loc)
              (_ : AddCommGroup M_v) (_ : Module K_res M_v)
              (α_bar : K_res) (ι_v : V_loc →ₗ[K_res] M_v),
              Module.finrank k_res K_res = f w v ∧
              Algebra.adjoin k_res ({α_bar} : Set K_res) = ⊤ ∧
              Function.Injective ι_v ∧
              κ w v = (Module.finrank K_res
                (LinearMap.ker ((LinearMap.lsmul K_res M_v
                  (α_bar ^ Fintype.card k_res - α_bar)).comp ι_v)) : ℝ) /
                (Module.finrank K_res V_loc : ℝ)) ∧
          (98 / 100 : ℝ) ≤ (((h_deg * d_pj : ℕ) : ℝ)⁻¹) * ∑ v ∈ P_w w, (f w v : ℝ) * κ w v) ∧
        π_P x ≤ (h_deg : ℝ) * (W_x.card : ℝ) + C_excl p j ∧
        (∑ w ∈ W_x, (((P_w w).filter (fun v => f w v = 1)).card : ℝ)) ≤ π_Pa p j x
  -- Section 6.4 + Steps 3a & 3b-1: Separated normed section-module division & generic-injection estimates
  𝒪 : Subring E
  h𝒪_clear : HasIntDenominators 𝒪
  a2 : ℝ
  eN : ℝ
  ha2 : 0 < a2
  heN : 0 < eN
  C_arch : ι_arch → ℝ
  S_bad : Finset ι_bad
  p_bad : ι_bad → ℕ
  hp_bad : ∀ i ∈ S_bad, 2 ≤ p_bad i
  C_fin : ℝ
  c : Fin r → ℝ
  hc : ∀ i,
    8 * ((r * Fintype.card H : ℕ) : ℝ) * ((4 * (g + 1) * (g + 2) : ℕ) : ℝ) *
      (Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T_c, C0_tc t) + η_ret * ρ_plus) <
    (c i) ^ 2
  hslope_guarded :
    let R_star : ℝ :=
      Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T_c, C0_tc t) + η_ret * ρ_plus
    let s0 : ℕ := r * Fintype.card H
    let C0 : ℕ := 4 * (g + 1) * (g + 2)
    ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (L_i : W →ₗᵢ[ℝ] W) (R_U : U → (W ≃ₗᵢ[ℝ] W)) (ξ : Fin r → W) (χ_i : Fin r → (H →* ℂˣ)),
      let I_op : W →ₗᵢ[ℝ] W := (R_U (φ_J t_i)).toLinearIsometry
      (∀ w, L_i (L_i w) = -w) →
      (∀ i, χ_i i = χ ∨ χ_i i = χ⁻¹) →
      (∀ i, I_op (ξ i) = L_i (ξ i)) →
      let ζ : Fin r × H → W := fun p => cSmulOfIsom L_i ((χ_i p.1 p.2 : ℂ)⁻¹) (ξ p.1)
      (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ →
        R_U (φ_J k) (ξ i) = cSmulOfIsom L_i (γ k : ℂ) (ζ (i, a))) →
      (∀ (i j : Fin r) (a b : H),
        inner ℝ (ζ (i, a)) (ζ (j, b)) = if i = j then (χ (a⁻¹ * b) : ℂ).re else 0) →
      ∀ (v : Fin r × H → 𝒪), pointMapNonreal Q (fun p => (v p : E)) = 0 →
        let V := ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2
        let normSq := ‖∑ i : Fin r, ∑ a : H, (c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2
        0 < V →
        ∀ k : ℕ, 1 ≤ k →
          ∃ M_seq : ℕ → ℝ, Filter.Tendsto M_seq Filter.atTop Filter.atTop ∧
            ∀ᶠ n : ℕ in Filter.atTop,
              let h_rel : ℝ := 2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ)
              (4 * (s0 : ℝ) * eN < h_rel ∧
               h_rel * (2 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V)) ≤ M_seq n ∧
               (∀ τ : E →+* ℝ,
                 ∑ i : Fin r, ∑ a : H, |τ ((k : E) * (v (i, a) : E))| ≤
                   Real.sqrt (s0 : ℝ) * Real.sqrt ((k : ℝ) ^ 2 * V))) →
              ∃ (e_bad : ι_bad → ℕ) (σ₀ : ι_arch) (X_pull deg_left deg_right : ℝ),
                (∑ i ∈ S_bad, (e_bad i : ℝ) * Real.log (p_bad i : ℝ)) ≤ C_fin * h_rel ∧
                0 < X_pull ∧ Real.log X_pull ≤ C_arch σ₀ * h_rel ∧
                -2 * (s0 : ℝ) * R_star * M_seq n ≤ deg_left ∧
                deg_right ≤ -(1 / 2 : ℝ) * a2 * h_rel * ((k : ℝ) ^ 2 * normSq) ∧
                deg_left ≤ deg_right +
                  Real.log (((∏ i ∈ S_bad, (p_bad i) ^ (e_bad i) : ℕ) : ℝ) * X_pull)

/-- **Unified Causal Real-Character Prop. 6.4 Geometric Bundle (`Prop64GeometricBundleReal`):**
Real-character counterpart of `Prop64GeometricBundleNonreal` (`∀ a, χ a = ±1`, `s0 = r`,
`C0 = 4 * (g + 1) * (g + 2)`, causal Section 5 `R_star > 0`). -/
structure Prop64GeometricBundleReal
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ) where
  hreal : ∀ a : H, (χ a : ℂ) = 1 ∨ (χ a : ℂ) = -1
  U : Type
  G_fin : Type
  J : Type
  ι_blk : Type
  T_c : Type
  L_lat : Type
  α_supp : Type
  γ_pl : Type
  β_pl : Type
  ι_arch : Type
  ι_bad : Type
  [instGroupU : Group U]
  [instFinU : Fintype U]
  [instGroupGfin : Group G_fin]
  [instGroupJ : Group J]
  [instFinJ : Fintype J]
  [instFinBlk : Fintype ι_blk]
  [instFinTc : Fintype T_c]
  [instLat : Lattice L_lat]
  [instOrderBot : OrderBot L_lat]
  [instFinArch : Fintype ι_arch]
  Q : Fin r → W_mw
  d_blk : ℕ
  M : U → U → Matrix (Fin d_blk) (Fin d_blk) ℝ
  hM_symm : ∀ u v, (M u v)ᵀ = M v u
  hM_psd : ∀ f : U → (Fin d_blk → ℝ), 0 ≤ blockGramForm M f f
  hM_trans : ∀ u v g_u : U, M (u * g_u) (v * g_u) = M u v
  hM_one : M 1 1 = 1
  T_sub : Subgroup U
  lam_T : T_sub →* ℂˣ
  t_T : T_sub
  t_neg1 : T_sub
  hlam_t : (lam_T t_T : ℂ) = Complex.I
  hlam_neg1 : (lam_T t_neg1 : ℂ) = -1
  c_U : U
  coord : U →* (ι_blk → (Quaternion ℝ)ˣ) × G_fin
  hcoord_inj : Function.Injective coord
  hcoord_T_fin : ∀ t : T_sub, (coord (t : U)).2 = 1
  hcoord_T_blk : ∀ (t : T_sub) (k : ι_blk),
    (((coord (t : U)).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
      ⟨(lam_T t : ℂ).re, (lam_T t : ℂ).im, 0, 0⟩
  hcoord_c_fin : (coord c_U).2 * (coord c_U).2 = 1
  hcoord_c_blk : ∀ k : ι_blk,
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      (((coord c_U).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
        (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨a, b, 0, 0⟩
  φ_J : J → U
  t_i : J
  π : J →* H
  hπ_surj : Function.Surjective π
  γ : J →* ℂˣ
  b_blk : ι_blk → ℕ
  τe : ι_blk → ℝ
  hτ : ∀ s, 0 ≤ τe s ∧ τe s ≤ 1
  hsum : ∑ s, (b_blk s : ℝ) * τe s = (1 / 2 : ℝ) * (r : ℝ)
  hstruct : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (V_S : Submodule ℝ W) (e₀ : EuclideanSpace ℝ (Fin d_blk) ≃ₗᵢ[ℝ] V_S)
    (R_U : U → (W ≃ₗᵢ[ℝ] W)),
    (R_U 1 = LinearIsometryEquiv.refl ℝ W) →
    (∀ g₁ g₂ : U, R_U (g₁ * g₂) = (R_U g₁).trans (R_U g₂)) →
    (⨆ u : U, V_S.map (R_U u).toLinearMap) = ⊤ →
    (∀ (u : U) (x y : EuclideanSpace ℝ (Fin d_blk)),
      inner ℝ (e₀ x : W) (R_U u (e₀ y : W)) = dotProduct x.ofLp ((M 1 u).mulVec y.ofLp)) →
    ∃ (T_S : U →* (W →L[ℝ] W)ˣ) (W₁ : Submodule ℝ W)
      (V_blk : ι_blk → Submodule ℝ W)
      (_e_blk : ∀ s : ι_blk, EuclideanSpace ℝ (Fin (4 * b_blk s)) ≃ₗᵢ[ℝ] V_blk s),
      (∀ u : U, star ((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) =
        ((T_S u⁻¹ : (W →L[ℝ] W)ˣ) : W →L[ℝ] W)) ∧
      (∀ t' : T_sub, ((T_S (t' : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) =
        (lam_T t' : ℂ).re • (1 : W →L[ℝ] W) +
        (lam_T t' : ℂ).im • ((T_S (t_T : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W)) ∧
      (∀ w, R_U (φ_J t_i) (R_U (φ_J t_i) w) = -w) ∧
      (∀ (u : U) (w : W), ((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) (R_U (φ_J t_i) w) =
        R_U (φ_J t_i) (((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) w)) ∧
      (∀ u ∈ W₁, ((T_S (t_T : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u ∈ W₁) ∧
      (∀ u ∈ W₁, ((T_S c_U : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u ∈ W₁) ∧
      (∀ u ∈ W₁, R_U (φ_J t_i) u ∈ W₁) ∧
      (∀ u ∈ W₁, R_U (φ_J t_i) u = ((T_S (t_T : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u →
        ∀ k : J, R_U (φ_J k) u =
          ((γ k : ℂ) * (χ (π k) : ℂ)).re • u +
          ((γ k : ℂ) * (χ (π k) : ℂ)).im • ((T_S (t_T : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u) ∧
      (∀ s t : ι_blk, s ≠ t → ∀ x ∈ V_blk s, ∀ y ∈ V_blk t, inner ℝ x y = 0) ∧
      (⨆ s : ι_blk, V_blk s) = W₁
  g : ℕ
  hg_eq : g = Module.finrank ℚ E
  d_st : ℕ
  hg : 1 ≤ g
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
  hQ_st : ∀ i, 0 < Q_st i
  ha_st : ∀ i, 0 < a_st i
  hb_cal : ∀ i, 0 < b_cal i
  hc_cal : ∀ i, 0 < c_cal i
  hWi_def : ∀ i : Fin g, W_i_st i = W_st * (1 + 4 * ((g - (i.val + 1) : ℕ) : ℝ) * s_st)
  hUi_def : ∀ i : Fin g, U_i_st i = U_star_st * (1 - 4 * ((i.val + 1 : ℕ) : ℝ) * s_st)
  hAi_def : ∀ i : Fin g, A_i_st i = A_star * (1 + ((g - (i.val + 1) : ℕ) : ℝ) / (d_st : ℝ))
  hb_lo : ∀ i, (1 - s_st / 10) * T_0_st ≤ Q_st i * b_cal i
  hb_hi : ∀ i, Q_st i * b_cal i ≤ (1 + s_st / 10) * T_0_st
  ha_lo : ∀ i, (1 - s_st / 10) * W_i_st i ≤ Q_st i * a_st i
  hc_hi : ∀ i, Q_st i * c_cal i ≤ (1 + s_st / 10) * A_i_st i
  n_st : Fin g → ℕ
  hn_round : ∀ i : Fin g,
    |(n_st i : ℝ) - (Q_st i * a_st i - Q_st i * b_cal i) / (U_i_st i - Q_st i * b_cal i)| ≤ 1 / 2
  r_phys : Fin g → Fin (2 * g) → ℝ
  hr_phys : ∀ (i : Fin g) (k : Fin (2 * g)), 0 ≤ r_phys i k ∧ r_phys i k ≤ 1 + 2 / (d_st : ℝ)
  p_cal : Fin g → ℕ
  R_cal : Fin g → ℝ
  hR_cal : ∀ i, 0 < R_cal i
  n_cal : Fin g → ℝ
  hn_cal : ∀ i, 0 ≤ n_cal i
  hA_step_le : ∀ i : Fin g,
    let δ_i : ℝ := c_cal i / (4 * (d_st : ℝ))
    let β_i : ℝ := (a_st i - b_cal i) / (n_st i : ℝ)
    n_cal i * (b_cal i + β_i) * (c_cal i + δ_i) /
      (((R_cal i) ^ (g * (p_cal i + 1)) / (Nat.factorial (g * (p_cal i + 1)) : ℝ)) * c_cal i) ≤
    ((1 + b_cal i / β_i) * (1 + δ_i / c_cal i)) ^ d_st
  f_old : Fin g → T_c → ℝ
  f_new : Fin g → T_c → ℝ
  K_pass : Fin g → T_c → ℝ
  hf_stage : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c, f_new i t ≤ n_cal i * f_old i t
  hK_pass : ∀ (i : Fin g), i.val + 1 < g → ∀ t : T_c, 0 < K_pass i t
  B' : Fin g → ℝ
  hB0 : ∀ i, 0 ≤ B' i
  hB_phys : ∀ i : Fin g, B' i ≤ (∏ k : Fin (2 * g), r_phys i k) ^ d_st
  C0_tc : T_c → ℝ
  hC0_tc : ∀ t, 0 ≤ C0_tc t
  hC0_sum_pos : 0 < ∑ t : T_c, C0_tc t
  C_minus : Fin g → T_c → ℝ
  C_plus : Fin g → T_c → ℝ
  hC_plus_nn : ∀ i t, 0 ≤ C_plus i t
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
  hdeg0 : ∀ t, degH0 t - degK0 t ≤ degH0' t
  hker0 : ∀ t, degK0 t ≤ 0
  hAold0 : ∀ t, 0 < Aold0 t
  hAnew0 : ∀ t, 0 < Anew0 t
  hAratio0 : ∀ t, Aold0 t / Anew0 t ≤ B' ⟨0, hg⟩
  hC0_eq : ∀ t, C0_tc t = (-degH0 t) / Aold0 t
  hCm0_eq : ∀ t, C_minus ⟨0, hg⟩ t = (-degH0' t) / Anew0 t
  degHbr : Fin g → T_c → ℝ
  degHbr' : Fin g → T_c → ℝ
  degKbr : Fin g → T_c → ℝ
  Aoldbr : Fin g → T_c → ℝ
  Anewbr : Fin g → T_c → ℝ
  hdegbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, degHbr i t - degKbr i t ≤ degHbr' i t
  hkerbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, degKbr i t ≤ 0
  hAoldbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, 0 < Aoldbr i t
  hAnewbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, 0 < Anewbr i t
  hAratiobr : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
    Aoldbr i t / Anewbr i t ≤ B' ⟨i.val + 1, hi⟩
  hCp_eq : ∀ (i : Fin g), i.val + 1 < g → ∀ t, C_plus i t = (-degHbr i t) / Aoldbr i t
  hCm_eq : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
    C_minus ⟨i.val + 1, hi⟩ t = (-degHbr' i t) / Anewbr i t
  f_lat : L_lat → ℝ
  hf_bot : f_lat ⊥ = 0
  hf_nn : ∀ X, 0 ≤ f_lat X
  hf_sub : ∀ X Y, f_lat (X ⊔ Y) + f_lat (X ⊓ Y) ≤ f_lat X + f_lat Y
  A_join : ℝ
  hA_join : 0 < A_join
  X_last : T_c → L_lat
  hX_last_le : ∀ t : T_c, f_lat (X_last t) / A_join ≤ C_minus ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ t
  C_g_minus : ℝ
  hC_g_minus : C_g_minus ≤ f_lat (Finset.univ.sup X_last) / A_join
  J' : Subgroup J
  hJ' : J' ≤ π.ker
  a_row : H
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
  hηρ_nn : 0 ≤ η_ret * ρ_plus
  hC_final_eq : C_final =
    (-degDual') / (((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * A_ret_unit)
  f_old_last : ℝ
  f_new_last : ℝ
  K_last : ℝ
  hK_last : 0 < K_last
  hf_last : f_new_last ≤ n_cal ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ * f_old_last
  hCg_ge :
    let last : Fin g := ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
    let δ_last : ℝ := c_cal last / (4 * (d_st : ℝ))
    let β_last : ℝ := (a_st last - b_cal last) / (n_st last : ℝ)
    f_old_last / (K_last * ((b_cal last + β_last) * (c_cal last + δ_last))) ≤ C_g_minus
  hret_row :
    let last : Fin g := ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
    let a_last : ℝ :=
      ∫ x in (0 : ℝ)..R_cal last,
        (x ^ (g - 1) / (Nat.factorial (g - 1) : ℝ)) *
          ((R_cal last - x) ^ (g * p_cal last) / (Nat.factorial (g * p_cal last) : ℝ))
    (-degDual) / (((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * A_ret_unit) ≤
      f_new_last / (K_last * (a_last * c_cal last)) + η_ret * ρ_plus
  l₀ : ℕ
  n_B : ℕ
  N_cut : ℕ
  hl₀ : 0 < l₀
  hn_B : 0 < n_B
  hN_cut : 0 < N_cut
  P_base : Type
  K_alg : Type
  [instFieldP : Field P_base]
  [instFieldK : Field K_alg]
  [instAlgPK : Algebra P_base K_alg]
  Y_coord : W_mw → (Fin l₀ → K_alg)
  hY_nz : ∀ x : W_mw, Y_coord x ≠ 0
  hY_sep : ∀ x y : W_mw, x ≠ y → ∀ c : K_alg, Y_coord x ≠ c • Y_coord y
  κ_euler : ℝ
  a₀ : ℝ
  a₁ : ℝ
  D₁ : ℝ
  p_ret : ℝ
  hκ_euler : 0 < κ_euler
  ha₀ : 0 < a₀
  ha₁ : 0 < a₁
  hD₁ : 0 < D₁
  hp_ret : 1 < p_ret
  hsep_pos : ∀ (i : Fin r) (a : H), (χ a : ℂ) = 1 → ρE a (Q i) ≠ Q i →
    ∀ (c_star ξ t γ_p δ' β α ε ℓ h' ρ Q₀ : ℝ),
      Prop63BracketParams g l₀ n_B N_cut κ_euler a₀ a₁ D₁ p_ret c_star ξ t γ_p δ' β α ε ℓ h' ρ Q₀ →
      let v : ℝ := t ^ g / ((Nat.factorial g : ℝ) * κ_euler)
      ∃ (α₁ α₂ 𝕜 R_jet V_cut M_jet : Type) (_ : Field 𝕜)
        (_ : CommRing R_jet) (_ : Algebra 𝕜 R_jet)
        (_ : AddCommGroup V_cut) (_ : Module 𝕜 V_cut) (_ : FiniteDimensional 𝕜 V_cut)
        (_ : AddCommGroup M_jet) (_ : Module 𝕜 M_jet) (_ : Module R_jet M_jet)
        (_ : IsScalarTower 𝕜 R_jet M_jet)
        (red_w : K_alg → 𝕜) (n_jet : R_jet) (k_pow : ℕ)
        (ι_jet : V_cut →ₗ[𝕜] M_jet) (W_out : Submodule 𝕜 M_jet) (_ : FiniteDimensional 𝕜 W_out)
        (T₁ : Finset α₁) (T₂ : Finset α₂) (s₁ : α₁ → ℝ) (s₂ : α₂ → ℝ)
        (b₁ b₂ dur μ_amb len_out_T len_out_S : ℝ)
        (μ_low μ_high err₂ μ_surv len_out_m : Fin l₀ × Fin l₀ → ℝ),
        let x_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord (ρE a (Q i)) j)
        let y_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord (Q i) j)
        y_pt ≠ 0 ∧ (∀ c : 𝕜, x_pt ≠ c • y_pt) ∧ IsNilpotent n_jet ∧ Function.Injective ι_jet ∧
        T₁.Nonempty ∧ T₂.Nonempty ∧ (∀ x ∈ T₁, s₁ x ≤ 0) ∧ (∀ x ∈ T₂, s₂ x ≤ 0) ∧
        0 < b₁ ∧ 0 < b₂ ∧ 0 < dur ∧
        -(2 * β + ε + 4 * ε / β) * D₁ * b₁ ≤ ((T₁.card : ℝ)⁻¹) * ∑ x ∈ T₁, s₁ x ∧
        -(2 * β + ε + 4 * ε / β) * D₁ * b₂ ≤ ((T₂.card : ℝ)⁻¹) * ∑ x ∈ T₂, s₂ x ∧
        0 < μ_amb ∧ μ_amb ≤ (1 + 5 * γ_p) * v ∧
        (∀ m, (1 - 2 * γ_p) * v ≤ μ_low m) ∧
        (∀ m, (1 - γ_p) * (1 - 2 * γ_p) * v - γ_p * v ≤ μ_high m) ∧
        (∀ m, err₂ m ≤ α / 10) ∧
        (∀ m, μ_low m + μ_high m - μ_amb - err₂ m ≤ μ_surv m) ∧
        (∀ m, len_out_m m / (dur * ((T₁.card : ℝ) * (T₂.card : ℝ))) ≤ 1 - μ_surv m / μ_amb) ∧
        len_out_T ≤ ∑ m : Fin l₀ × Fin l₀, len_out_m m ∧
        0 ≤ len_out_S ∧ len_out_S ≤ len_out_T ∧
        let S₁ := T₁.filter (fun x => -(4 * β * D₁ * b₁) ≤ s₁ x)
        let S₂ := T₂.filter (fun x => -(4 * β * D₁ * b₂) ≤ s₂ x)
        Module.finrank 𝕜 V_cut = S₁.card * S₂.card ∧
        dur * (Module.finrank 𝕜 W_out : ℝ) ≤ len_out_S ∧
        (∀ (r_c s_c : Fin l₀) (v_cut : V_cut),
          ((algebraMap 𝕜 R_jet (x_pt r_c * y_pt s_c - x_pt s_c * y_pt r_c) + n_jet) ^ k_pow) •
            ι_jet v_cut ∈ W_out)
  hsep_neg : ∀ (i : Fin r) (a : H), (χ a : ℂ) = -1 → ρE a (Q i) ≠ -(Q i) →
    ∀ (c_star ξ t γ_p δ' β α ε ℓ h' ρ Q₀ : ℝ),
      Prop63BracketParams g l₀ n_B N_cut κ_euler a₀ a₁ D₁ p_ret c_star ξ t γ_p δ' β α ε ℓ h' ρ Q₀ →
      let v : ℝ := t ^ g / ((Nat.factorial g : ℝ) * κ_euler)
      ∃ (α₁ α₂ 𝕜 R_jet V_cut M_jet : Type) (_ : Field 𝕜)
        (_ : CommRing R_jet) (_ : Algebra 𝕜 R_jet)
        (_ : AddCommGroup V_cut) (_ : Module 𝕜 V_cut) (_ : FiniteDimensional 𝕜 V_cut)
        (_ : AddCommGroup M_jet) (_ : Module 𝕜 M_jet) (_ : Module R_jet M_jet)
        (_ : IsScalarTower 𝕜 R_jet M_jet)
        (red_w : K_alg → 𝕜) (n_jet : R_jet) (k_pow : ℕ)
        (ι_jet : V_cut →ₗ[𝕜] M_jet) (W_out : Submodule 𝕜 M_jet) (_ : FiniteDimensional 𝕜 W_out)
        (T₁ : Finset α₁) (T₂ : Finset α₂) (s₁ : α₁ → ℝ) (s₂ : α₂ → ℝ)
        (b₁ b₂ dur μ_amb len_out_T len_out_S : ℝ)
        (μ_low μ_high err₂ μ_surv len_out_m : Fin l₀ × Fin l₀ → ℝ),
        let x_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord (ρE a (Q i)) j)
        let y_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord (-(Q i)) j)
        y_pt ≠ 0 ∧ (∀ c : 𝕜, x_pt ≠ c • y_pt) ∧ IsNilpotent n_jet ∧ Function.Injective ι_jet ∧
        T₁.Nonempty ∧ T₂.Nonempty ∧ (∀ x ∈ T₁, s₁ x ≤ 0) ∧ (∀ x ∈ T₂, s₂ x ≤ 0) ∧
        0 < b₁ ∧ 0 < b₂ ∧ 0 < dur ∧
        -(2 * β + ε + 4 * ε / β) * D₁ * b₁ ≤ ((T₁.card : ℝ)⁻¹) * ∑ x ∈ T₁, s₁ x ∧
        -(2 * β + ε + 4 * ε / β) * D₁ * b₂ ≤ ((T₂.card : ℝ)⁻¹) * ∑ x ∈ T₂, s₂ x ∧
        0 < μ_amb ∧ μ_amb ≤ (1 + 5 * γ_p) * v ∧
        (∀ m, (1 - 2 * γ_p) * v ≤ μ_low m) ∧
        (∀ m, (1 - γ_p) * (1 - 2 * γ_p) * v - γ_p * v ≤ μ_high m) ∧
        (∀ m, err₂ m ≤ α / 10) ∧
        (∀ m, μ_low m + μ_high m - μ_amb - err₂ m ≤ μ_surv m) ∧
        (∀ m, len_out_m m / (dur * ((T₁.card : ℝ) * (T₂.card : ℝ))) ≤ 1 - μ_surv m / μ_amb) ∧
        len_out_T ≤ ∑ m : Fin l₀ × Fin l₀, len_out_m m ∧
        0 ≤ len_out_S ∧ len_out_S ≤ len_out_T ∧
        let S₁ := T₁.filter (fun x => -(4 * β * D₁ * b₁) ≤ s₁ x)
        let S₂ := T₂.filter (fun x => -(4 * β * D₁ * b₂) ≤ s₂ x)
        Module.finrank 𝕜 V_cut = S₁.card * S₂.card ∧
        dur * (Module.finrank 𝕜 W_out : ℝ) ≤ len_out_S ∧
        (∀ (r_c s_c : Fin l₀) (v_cut : V_cut),
          ((algebraMap 𝕜 R_jet (x_pt r_c * y_pt s_c - x_pt s_c * y_pt r_c) + n_jet) ^ k_pow) •
            ι_jet v_cut ∈ W_out)
  T_supp : Finset α_supp
  hT_supp : T_supp.Nonempty
  s_supp : α_supp → ℝ
  hs_supp : ∀ x ∈ T_supp, s_supp x ≤ 0
  β_supp : ℝ
  D1_supp : ℝ
  b_supp : ℝ
  ε_supp : ℝ
  hβ_supp : 0 < β_supp
  hD1_supp : 0 < D1_supp
  hb_supp : 0 < b_supp
  hε_supp : 0 ≤ ε_supp
  hε_supp_small : ε_supp + 4 * ε_supp / β_supp ≤ β_supp / 4
  havg_supp : -(2 * β_supp + ε_supp + 4 * ε_supp / β_supp) * D1_supp * b_supp ≤
    ((T_supp.card : ℝ)⁻¹) * ∑ x ∈ T_supp, s_supp x
  a1_dr : ℝ
  N_dr : ℝ
  ρ_dr : ℝ
  ha1_dr : 0 < a1_dr
  hN_dr : 1 ≤ N_dr
  hρ_dr : 0 < ρ_dr
  Q_dr_seq : ℕ → Finset ℕ
  hQ_dr_top : Filter.Tendsto (fun n => ∑ q ∈ Q_dr_seq n, Real.log (q : ℝ) / (q : ℝ))
    Filter.atTop Filter.atTop
  h_deg : ℕ
  hh_deg : 1 ≤ h_deg
  j₀ : Fin r → Fin l₀
  hj₀ : ∀ i, Y_coord (Q i) (j₀ i) ≠ 0
  hfin_ratio : ∀ (i : Fin r) (j : Fin l₀),
    FiniteDimensional P_base
      (IntermediateField.adjoin P_base ({Y_coord (Q i) j / Y_coord (Q i) (j₀ i)} : Set K_alg))
  π_P : ℝ → ℝ
  π_Pa : Fin r → Fin l₀ → ℝ → ℝ
  C_excl : Fin r → Fin l₀ → ℝ
  hC_excl : ∀ i j, 0 ≤ C_excl i j
  hπ_top : Filter.Tendsto π_P Filter.atTop Filter.atTop
  hratio : ∀ i j, Filter.Tendsto (fun x => π_Pa i j x / π_P x) Filter.atTop (nhds 1)
  hlocal_guarded : ∀ (i : Fin r) (j : Fin l₀), j ≠ j₀ i →
    let d_ij : ℕ :=
      Module.finrank P_base
        (IntermediateField.adjoin P_base ({Y_coord (Q i) j / Y_coord (Q i) (j₀ i)} : Set K_alg))
    let S_pref := T_supp.filter (fun x => -(4 * β_supp * D1_supp * b_supp) ≤ s_supp x)
    let b' : ℝ := (Nat.ceil (10 * N_dr / ρ_dr) : ℝ)
    let drift : ℝ := (98 / 100 : ℝ) * ρ_dr / (a1_dr * b' * N_dr) - 2 / (a1_dr * b' ^ 2)
    ((7 / 16 : ℝ) * (T_supp.card : ℝ) ≤ (S_pref.card : ℝ) ∧
     0 < drift ∧
     (∀ Thr : ℝ, ∃ n : ℕ, Thr < drift * ∑ q ∈ Q_dr_seq n, Real.log (q : ℝ) / (q : ℝ))) →
    ∀ᶠ x : ℝ in Filter.atTop,
      ∃ (W_x : Finset γ_pl) (P_w : γ_pl → Finset β_pl) (f : γ_pl → β_pl → ℕ) (κ : γ_pl → β_pl → ℝ),
        (∀ w ∈ W_x,
          (∀ v ∈ P_w w, 1 ≤ f w v) ∧ (∑ v ∈ P_w w, f w v = h_deg * d_ij) ∧
          (∀ v ∈ P_w w, 0 ≤ κ w v ∧ κ w v ≤ 1) ∧
          (∀ v ∈ P_w w, 1 < f w v →
            ∃ (k_res K_res V_loc M_v : Type) (_ : Field k_res) (_ : Fintype k_res)
              (_ : Field K_res) (_ : Algebra k_res K_res) (_ : FiniteDimensional k_res K_res)
              (_ : AddCommGroup V_loc) (_ : Module K_res V_loc) (_ : FiniteDimensional K_res V_loc)
              (_ : AddCommGroup M_v) (_ : Module K_res M_v)
              (α_bar : K_res) (ι_v : V_loc →ₗ[K_res] M_v),
              Module.finrank k_res K_res = f w v ∧
              Algebra.adjoin k_res ({α_bar} : Set K_res) = ⊤ ∧
              Function.Injective ι_v ∧
              κ w v = (Module.finrank K_res
                (LinearMap.ker ((LinearMap.lsmul K_res M_v
                  (α_bar ^ Fintype.card k_res - α_bar)).comp ι_v)) : ℝ) /
                (Module.finrank K_res V_loc : ℝ)) ∧
          (98 / 100 : ℝ) ≤ (((h_deg * d_ij : ℕ) : ℝ)⁻¹) * ∑ v ∈ P_w w, (f w v : ℝ) * κ w v) ∧
        π_P x ≤ (h_deg : ℝ) * (W_x.card : ℝ) + C_excl i j ∧
        (∑ w ∈ W_x, (((P_w w).filter (fun v => f w v = 1)).card : ℝ)) ≤ π_Pa i j x
  𝒪 : Subring E
  h𝒪_clear : HasIntDenominators 𝒪
  a2 : ℝ
  eN : ℝ
  ha2 : 0 < a2
  heN : 0 < eN
  C_arch : ι_arch → ℝ
  S_bad : Finset ι_bad
  p_bad : ι_bad → ℕ
  hp_bad : ∀ i ∈ S_bad, 2 ≤ p_bad i
  C_fin : ℝ
  c : Fin r → ℝ
  hc : ∀ i,
    8 * (r : ℝ) * ((4 * (g + 1) * (g + 2) : ℕ) : ℝ) *
      (Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T_c, C0_tc t) + η_ret * ρ_plus) <
    (c i) ^ 2
  hslope_guarded :
    let R_star : ℝ :=
      Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T_c, C0_tc t) + η_ret * ρ_plus
    let C0 : ℕ := 4 * (g + 1) * (g + 2)
    ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (L_i : W →ₗᵢ[ℝ] W) (R_U : U → (W ≃ₗᵢ[ℝ] W)) (ζ : Fin r → W),
      let I_op : W →ₗᵢ[ℝ] W := (R_U (φ_J t_i)).toLinearIsometry
      (∀ w, L_i (L_i w) = -w) →
      (∀ i, I_op (ζ i) = L_i (ζ i)) →
      (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ →
        R_U (φ_J k) (ζ i) = cSmulOfIsom L_i ((γ k : ℂ) * (χ a : ℂ)⁻¹) (ζ i)) →
      (∀ i j : Fin r, inner ℝ (ζ i) (ζ j) = if i = j then 1 else 0) →
      ∀ (v : Fin r → 𝒪), pointMapReal Q (fun i => (v i : E)) = 0 →
        let V := ∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i : E)| ^ 2
        let normSq := ‖∑ i : Fin r, (c i * ν (v i : E)) • ζ i‖ ^ 2
        0 < V →
        ∀ k : ℕ, 1 ≤ k →
          ∃ M_seq : ℕ → ℝ, Filter.Tendsto M_seq Filter.atTop Filter.atTop ∧
            ∀ᶠ n : ℕ in Filter.atTop,
              let h_rel : ℝ := 2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ)
              (4 * (r : ℝ) * eN < h_rel ∧
               h_rel * (2 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V)) ≤ M_seq n ∧
               (∀ τ : E →+* ℝ,
                 ∑ i : Fin r, |τ ((k : E) * (v i : E))| ≤
                   Real.sqrt (r : ℝ) * Real.sqrt ((k : ℝ) ^ 2 * V))) →
              ∃ (e_bad : ι_bad → ℕ) (σ₀ : ι_arch) (X_pull deg_left deg_right : ℝ),
                (∑ i ∈ S_bad, (e_bad i : ℝ) * Real.log (p_bad i : ℝ)) ≤ C_fin * h_rel ∧
                0 < X_pull ∧ Real.log X_pull ≤ C_arch σ₀ * h_rel ∧
                -2 * (r : ℝ) * R_star * M_seq n ≤ deg_left ∧
                deg_right ≤ -(1 / 2 : ℝ) * a2 * h_rel * ((k : ℝ) ^ 2 * normSq) ∧
                deg_left ≤ deg_right +
                  Real.log (((∏ i ∈ S_bad, (p_bad i) ^ (e_bad i) : ℕ) : ℝ) * X_pull)

/-- Unified Prop. 6.4 Geometric Bundle (`r = 0`, real-character bundle, or nonreal-character bundle),
wired directly into `PotentiallyCMSystem`, `SelfAdjointRMSystem`, and `thm_cm_cyclic_reduction`. -/
def Prop64GeometricBundle
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Finite H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ) : Prop :=
  letI : Fintype H := Fintype.ofFinite H
  r = 0 ∨
  Nonempty (Prop64GeometricBundleReal ρE ν χ r) ∨
  Nonempty (Prop64GeometricBundleNonreal ρE ν χ r)

end BSDArtinCMRM
