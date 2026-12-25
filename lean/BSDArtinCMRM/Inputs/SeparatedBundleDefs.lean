-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.Blocks345Defs
public import BSDArtinCMRM.Inputs.OutsideDefs
public import BSDArtinCMRM.Inputs.OutsideSec45Defs

@[expose] public section

namespace BSDArtinCMRM.Inputs

open BSDArtinCMRM
open scoped BigOperators Matrix Classical

/-! ### Separated-Inputs Prop. 6.4 Bundle Definitions (`Inputs/SeparatedBundleDefs.lean`)

Defines `Prop64SeparatedInputsNonreal`, `Prop64SeparatedInputsReal`, and `Prop64SeparatedInputs`
separately from `Inputs/Assembly.lean` so `Defs/PaperInterfaces.lean` can use
`Inputs.Prop64SeparatedInputs` directly in `PotentiallyCMSystem.split_cm_prop64`,
`SelfAdjointRMSystem.prop64_on_centralizer_ker`, and `thm_cm_cyclic_reduction` without import
cycles.
-/

/-- Nonreal Prop. 6.4 bundle with all six steps separated into their cited outside-input interfaces
(`OutsideSec4LiftData`, `OutsideSec4BlockData`, `OutsideSec5CalibData`, `OutsideDescentData`,
`OutsidePairEquivData`, `OutsideSlopeData`). -/
structure Prop64SeparatedInputsNonreal
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ) where
  hnonreal : χ ≠ χ⁻¹
  -- Separated outside inputs for Section 4.1–4.2 (`Step4eA`, non-finite `K_grp` & `J_full`)
  lift : OutsideSec4LiftData (H := H)
  b_blk : lift.ι_blk → ℕ
  -- Separated outside inputs for Section 4.3–4.5 (`Step4eB`, ZERO `hblock_realization` black box)
  sec4b : ∀ (U_fin : Type) [Group U_fin] [Fintype U_fin]
    (T_fin : Subgroup U_fin) [T_fin.Normal] (lam_fin : T_fin →* ℂˣ)
    (t_T t_neg1 : T_fin) (c_fin : U_fin)
    (J_fin : Subgroup U_fin) [Fintype J_fin]
    (π_fin : J_fin →* H) (γ_fin : J_fin →* ℂˣ) (t_i_fin : J_fin),
    Function.Surjective π_fin →
    (lam_fin t_T : ℂ) = Complex.I →
    (lam_fin t_neg1 : ℂ) = -1 →
    t_T * t_T = t_neg1 →
    c_fin * (t_T : U_fin) * c_fin⁻¹ = ((t_T⁻¹ : T_fin) : U_fin) →
    c_fin * c_fin = (t_neg1 : U_fin) →
    (∀ k : J_fin, k * t_i_fin = t_i_fin * k) →
    letI := lift.instFinBlk
    ∃ D4b : OutsideSec4BlockData T_fin lam_fin t_T c_fin J_fin.subtype t_i_fin b_blk,
      ∑ s : lift.ι_blk, (b_blk s : ℝ) *
        (blockCharWeight D4b.τ_blk J_fin.subtype t_i_fin π_fin γ_fin χ s +
         blockCharWeight D4b.τ_blk J_fin.subtype t_i_fin π_fin γ_fin χ⁻¹ s) = (r : ℝ)
  -- Separated outside inputs for Section 5 (`Step4eC`)
  g : ℕ
  hg_eq : g = Module.finrank ℚ E
  hg : 1 ≤ g
  C0_sum : ℝ
  η_ret : ℝ
  ρ_plus : ℝ
  sec5c : ∀ (J_fin : Type) [Group J_fin] [Fintype J_fin]
    (π_fin : J_fin →* H) (hsurj : Function.Surjective π_fin) (γ_fin : J_fin →* ℂˣ),
    ∃ D5c : OutsideSec5CalibData π_fin hsurj γ_fin g hg,
      (letI := D5c.instFinTc; ∑ t : D5c.T_c, D5c.C0_tc t) = C0_sum ∧
      D5c.η_ret = η_ret ∧
      D5c.ρ_plus = ρ_plus
  -- Separated outside inputs for Section 6.4 Field Descent (`Step2c2`)
  desc : OutsideDescentData ρE (Fin r × H)
  -- Separated UNCONDITIONAL outside inputs for Section 6.3–6.4 Equivariance (`Step1c3`)
  n_B : ℕ
  N_cut : ℕ
  hn_B : 0 < n_B
  hN_cut : 0 < N_cut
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
  𝒪_loc : letI := desc.instFieldK; Subring desc.K_alg
  hequiv_pair : ∀ (i : Fin r) (a : H),
    @OutsidePairEquivData desc.K_alg desc.instFieldK g desc.l₀ n_B N_cut (Fintype.card H)
      κ_euler a₀ a₁ D₁ p_ret 𝒪_loc
      (desc.Y_coord_alg (desc.Q_bar (i, 1)))
      (desc.Y_coord_alg (desc.ρ_alg a⁻¹ (desc.Q_bar (i, a))))
      (desc.Y_coord_alg (desc.Q_bar (i, a)))
  -- Separated outside inputs for Section 6.4 Relations (`Step3b1`)
  𝒪 : Subring E
  h𝒪_clear : HasIntDenominators 𝒪
  a2 : ℝ
  eN : ℝ
  ha2 : 0 < a2
  heN : 0 < eN
  c : Fin r → ℝ
  hc :
    ∀ i : Fin r,
      8 * ((r * Fintype.card H : ℕ) : ℝ) * ((4 * (g + 1) * (g + 2) : ℕ) : ℝ) *
        (Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * C0_sum + η_ret * ρ_plus) <
      (c i) ^ 2
  hslope :
    let R_star : ℝ := Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * C0_sum + η_ret * ρ_plus
    ∀ (U_fin : Type) [Group U_fin] [Fintype U_fin]
      (J_fin : Subgroup U_fin) [Fintype J_fin]
      (π_fin : J_fin →* H) (hπ_surj : Function.Surjective π_fin)
      (γ_fin : J_fin →* ℂˣ) (t_i_fin : J_fin)
      (D5c : OutsideSec5CalibData π_fin hπ_surj γ_fin g hg),
      0 < R_star →
      D5c.C_final ≤ R_star →
      ∀ (Q : Fin r × H → W_mw),
        (∀ p, desc.embedMW (Q p) = desc.Q_bar p) →
        (∀ i a, Q (i, a) = ρE a (Q (i, 1))) →
        ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
          (L_i : W →ₗᵢ[ℝ] W) (R_U : U_fin → (W ≃ₗᵢ[ℝ] W))
          (ξ : Fin r → W) (χ_i : Fin r → (H →* ℂˣ)),
          (∀ w, L_i (L_i w) = -w) →
          (∀ i, χ_i i = χ ∨ χ_i i = χ⁻¹) →
          (∀ i, R_U (J_fin.subtype t_i_fin) (ξ i) = L_i (ξ i)) →
          let ζ : Fin r × H → W := fun p => cSmulOfIsom L_i ((χ_i p.1 p.2 : ℂ)⁻¹) (ξ p.1)
          (∀ (i : Fin r) (k : J_fin) (a : H), π_fin k = a⁻¹ →
            R_U (J_fin.subtype k) (ξ i) = cSmulOfIsom L_i (γ_fin k : ℂ) (ζ (i, a))) →
          (∀ (i j : Fin r) (a b : H),
            inner ℝ (ζ (i, a)) (ζ (j, b)) = if i = j then (χ (a⁻¹ * b) : ℂ).re else 0) →
          ∀ (eIdx : Fin (r * Fintype.card H) ≃ Fin r × H),
          OutsideSlopeData ν (r * Fintype.card H) g a2 R_star eN
            (fun v_flat normSq =>
              (∃ v_int : Fin r × H → 𝒪,
                (∀ idx, v_flat idx = (v_int (eIdx idx) : E)) ∧
                pointMapNonreal Q (fun p => (v_int p : E)) = 0 ∧
                normSq = ‖∑ i : Fin r, ∑ a : H, (c i * ν (v_int (i, a) : E)) • ζ (i, a)‖ ^ 2))

/-- Real-character Prop. 6.4 bundle with all six steps separated into their cited outside-input
interfaces (`OutsideSec4LiftData`, `OutsideSec4BlockData`, `OutsideSec5CalibData`,
`OutsideDescentData`, `OutsidePairEquivData`, `OutsideSlopeData`). -/
structure Prop64SeparatedInputsReal
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ) where
  hreal : ∀ a : H, (χ a : ℂ) = 1 ∨ (χ a : ℂ) = -1
  -- Separated outside inputs for Section 4.1–4.2 (`Step4eA`)
  lift : OutsideSec4LiftData (H := H)
  b_blk : lift.ι_blk → ℕ
  -- Separated outside inputs for Section 4.3–4.5 (`Step4eB`, ZERO `hblock_realization` black box)
  sec4b : ∀ (U_fin : Type) [Group U_fin] [Fintype U_fin]
    (T_fin : Subgroup U_fin) [T_fin.Normal] (lam_fin : T_fin →* ℂˣ)
    (t_T t_neg1 : T_fin) (c_fin : U_fin)
    (J_fin : Subgroup U_fin) [Fintype J_fin]
    (π_fin : J_fin →* H) (γ_fin : J_fin →* ℂˣ) (t_i_fin : J_fin),
    Function.Surjective π_fin →
    (lam_fin t_T : ℂ) = Complex.I →
    (lam_fin t_neg1 : ℂ) = -1 →
    t_T * t_T = t_neg1 →
    c_fin * (t_T : U_fin) * c_fin⁻¹ = ((t_T⁻¹ : T_fin) : U_fin) →
    c_fin * c_fin = (t_neg1 : U_fin) →
    (∀ k : J_fin, k * t_i_fin = t_i_fin * k) →
    letI := lift.instFinBlk
    ∃ D4b : OutsideSec4BlockData T_fin lam_fin t_T c_fin J_fin.subtype t_i_fin b_blk,
      ∑ s : lift.ι_blk, (b_blk s : ℝ) *
        blockCharWeight D4b.τ_blk J_fin.subtype t_i_fin π_fin γ_fin χ s = (1 / 2 : ℝ) * (r : ℝ)
  -- Separated outside inputs for Section 5 (`Step4eC`)
  g : ℕ
  hg_eq : g = Module.finrank ℚ E
  hg : 1 ≤ g
  C0_sum : ℝ
  η_ret : ℝ
  ρ_plus : ℝ
  sec5c : ∀ (J_fin : Type) [Group J_fin] [Fintype J_fin]
    (π_fin : J_fin →* H) (hsurj : Function.Surjective π_fin) (γ_fin : J_fin →* ℂˣ),
    ∃ D5c : OutsideSec5CalibData π_fin hsurj γ_fin g hg,
      (letI := D5c.instFinTc; ∑ t : D5c.T_c, D5c.C0_tc t) = C0_sum ∧
      D5c.η_ret = η_ret ∧
      D5c.ρ_plus = ρ_plus
  -- Separated outside inputs for Section 6.4 Field Descent (`Step2c2`)
  desc : OutsideDescentData ρE (Fin r)
  -- Separated UNCONDITIONAL outside inputs for Section 6.3–6.4 Equivariance (`Step1c3`)
  n_B : ℕ
  N_cut : ℕ
  hn_B : 0 < n_B
  hN_cut : 0 < N_cut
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
  𝒪_loc : letI := desc.instFieldK; Subring desc.K_alg
  hequiv_pos : ∀ (i : Fin r) (a : H), (χ a : ℂ) = 1 →
    @OutsidePairEquivData desc.K_alg desc.instFieldK g desc.l₀ n_B N_cut (Fintype.card H)
      κ_euler a₀ a₁ D₁ p_ret 𝒪_loc
      (desc.Y_coord_alg (desc.Q_bar i))
      (desc.Y_coord_alg (desc.ρ_alg a (desc.Q_bar i)))
      (desc.Y_coord_alg (desc.Q_bar i))
  hequiv_neg : ∀ (i : Fin r) (a : H), (χ a : ℂ) = -1 →
    @OutsidePairEquivData desc.K_alg desc.instFieldK g desc.l₀ n_B N_cut (Fintype.card H)
      κ_euler a₀ a₁ D₁ p_ret 𝒪_loc
      (desc.Y_coord_alg (@Neg.neg desc.W_alg desc.instAddWalg.toNeg (desc.Q_bar i)))
      (desc.Y_coord_alg (desc.ρ_alg a (desc.Q_bar i)))
      (desc.Y_coord_alg (desc.Q_bar i))
  -- Separated outside inputs for Section 6.4 Relations (`Step3b1`)
  𝒪 : Subring E
  h𝒪_clear : HasIntDenominators 𝒪
  a2 : ℝ
  eN : ℝ
  ha2 : 0 < a2
  heN : 0 < eN
  c : Fin r → ℝ
  hc :
    ∀ i : Fin r,
      8 * (r : ℝ) * ((4 * (g + 1) * (g + 2) : ℕ) : ℝ) *
        (Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * C0_sum + η_ret * ρ_plus) <
      (c i) ^ 2
  hslope :
    let R_star : ℝ := Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * C0_sum + η_ret * ρ_plus
    ∀ (U_fin : Type) [Group U_fin] [Fintype U_fin]
      (J_fin : Subgroup U_fin) [Fintype J_fin]
      (π_fin : J_fin →* H) (hπ_surj : Function.Surjective π_fin)
      (γ_fin : J_fin →* ℂˣ) (t_i_fin : J_fin)
      (D5c : OutsideSec5CalibData π_fin hπ_surj γ_fin g hg),
      0 < R_star →
      D5c.C_final ≤ R_star →
      ∀ (Q : Fin r → W_mw),
        (∀ i, desc.embedMW (Q i) = desc.Q_bar i) →
        (∀ i a, ((χ a : ℂ) = 1 → ρE a (Q i) = Q i) ∧ ((χ a : ℂ) = -1 → ρE a (Q i) = -(Q i))) →
        ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
          (L_i : W →ₗᵢ[ℝ] W) (R_U : U_fin → (W ≃ₗᵢ[ℝ] W)) (ζ : Fin r → W),
          (∀ w, L_i (L_i w) = -w) →
          (∀ i, R_U (J_fin.subtype t_i_fin) (ζ i) = L_i (ζ i)) →
          (∀ (i : Fin r) (k : J_fin) (a : H), π_fin k = a⁻¹ →
            R_U (J_fin.subtype k) (ζ i) =
              cSmulOfIsom L_i (γ_fin k : ℂ) (cSmulOfIsom L_i ((χ a : ℂ)⁻¹) (ζ i))) →
          (∀ i j : Fin r, inner ℝ (ζ i) (ζ j) = if i = j then 1 else 0) →
          OutsideSlopeData ν r g a2 R_star eN
            (fun v_flat normSq =>
              (∃ v_int : Fin r → 𝒪,
                (∀ i, v_flat i = (v_int i : E)) ∧
                pointMapReal Q (fun i => (v_int i : E)) = 0 ∧
                normSq = ‖∑ i : Fin r, (c i * ν (v_int i : E)) • ζ i‖ ^ 2))

/-- Unified Separated-Inputs Prop. 6.4 Bundle (`r = 0`, real-character, or nonreal-character). -/
def Prop64SeparatedInputs
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Finite H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ) : Prop :=
  letI : Fintype H := Fintype.ofFinite H
  r = 0 ∨
  Nonempty (Prop64SeparatedInputsReal ρE ν χ r) ∨
  Nonempty (Prop64SeparatedInputsNonreal ρE ν χ r)

end BSDArtinCMRM.Inputs
