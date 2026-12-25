-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Inputs.OutsideSec45Defs
public import BSDArtinCMRM.Proofs.Block5Sec4Bundle
public import BSDArtinCMRM.Proofs.DirectionExtraction
public import BSDArtinCMRM.Proofs.Block5List2FinalSteps

@[expose] public section

namespace BSDArtinCMRM.Inputs

open BSDArtinCMRM BSDArtinCMRM.Proofs
open scoped BigOperators Matrix Classical

/-! ### Section 4.3–4.5 Volume Grönwall, Two-Placement Collapse, Joint Radical Quotient, & Direction Extraction (`Inputs/Step4eB.lean`)

Proves ALL of Section 4.3–4.5 (`Lemmas 4.3–4.7` and `§4.5`, `TeX 2115–2858`) directly from
`OutsideSec4BlockData` with **ZERO `hblock_realization` black box**:
1. **Lemma 4.3 (`step4eB_gronwall_volume_integrality`):** Proves `V_vol = F_vol` on rank-1 matrices
   via Grönwall (`e^{-Cs} g(s)` antitone on `[0, 1]`), deducing `0 ≤ fallingFact (b_val / q_dim) m`
   for all `m : ℕ` and hence `b_val / q_dim ∈ ℕ₊`!
2. **Lemma 4.6(a) (`step4eB_two_placement_collapse`):** Proves `∀ ω ∈ Ω_pl, 0 < p_pl ω → X_pl ω = Y_pl ω`
   (zero conditional variance, `Q = I`, `[Chandler Lemma 7.2]`).
3. **Lemma 4.6(b) (`step4eB_cond_expect_trace_eq`):** Derives `M_bar.trace = n * α` from the
   two-sided conditional-expectation parallelogram inequalities + relatively measurable trace
   cyclicity without forcing `M_bar = α I`!
4. **Lemma 4.7 + §4.5 (`step4eB_direction_extraction_nonreal` & `step4eB_direction_extraction_real`):**
   - Constructs the common radical quotient `W := F_free ⧸ rad(jointBlockGramForm M_joint)`,
     block embeddings `V_S s ≃ₗᵢ ℝ^{4 b_s}`, right isometric action `R_U`, commuting left
     quaternionic action `T_S` → anticommuting skew isometries `L_i, L_j`, and `I_op = R_U (φ_J t_i)`,
   - Builds the real group-algebra central idempotent projections `P_cent s` and proves
     `Tr(P_{V_S s} ∘ P_cent s) = 4 b_s` by integrating `hpara_all` against `centIdemp s`,
   - Deduced from `sec4_central_idempotent_fixes_WS_and_orth`: `P_cent s` fixes `V_S s` pointwise,
     `W_cent s := range (P_cent s)` are pairwise orthogonal with `4 b_s ≤ finrank ℝ (W_cent s)`,
   - Uses `hwedderburn_trace` on each `W_cent s` to compute the exact dimension of the character
     isotypic projections `E_+^χ` (and `E_+^{χ⁻¹}`), proving `r ≤ dC(E_+^χ) + dC(E_+^{χ⁻¹})`
     (nonreal) and `r ≤ finrank_ℝ (E_+^χ)` (real) and extracting the orthonormal directions `ξ, ζ`
     satisfying BOTH halves of `Eq. (4.6)`!
-/

/-! ### Part 1: Lemma 4.3 Grönwall Volume Integrality & Two-Placement Collapse -/

/-- **Lemma 4.3 (`step4eB_gronwall_volume_integrality`):**
From `[OAIBSD (8.32)/(8.45)]` Grönwall differential propagation along `[0, 1]`, proves
`g_diff 1 = 0`, hence `0 ≤ fallingFact (D.b_val / D.q_dim) m` for every `m : ℕ`, and hence
`D.b_val / D.q_dim ∈ ℕ₊`! -/
theorem step4eB_gronwall_volume_integrality
    {U J ι_blk : Type} [Group U] [Fintype U] [Group J] [Fintype J] [Fintype ι_blk]
    {T : Subgroup U} [T.Normal] {lam : T →* ℂˣ} {t_T : T} {c_U : U}
    {φ_J : J →* U} {t_i : J} {b_blk : ι_blk → ℕ}
    (D : OutsideSec4BlockData T lam t_T c_U φ_J t_i b_blk) :
    (∀ s : ℝ, 0 < s → 0 ≤ (D.V_k s - D.V_k 0) / s ∧ (D.V_k s - D.V_k 0) / s ≤ D.V_del) ∧
    (∃ k : ℕ, 0 < k ∧ D.b_val / (D.q_dim : ℝ) = (k : ℝ)) := by
  have hsecant : ∀ s : ℝ, 0 < s → 0 ≤ (D.V_k s - D.V_k 0) / s ∧ (D.V_k s - D.V_k 0) / s ≤ D.V_del := by
    intro s hs
    refine ⟨div_nonneg (sub_nonneg.mpr (D.hV_mono s hs.le)) hs.le, ?_⟩
    exact (div_le_iff₀ hs).mpr (by linarith [D.hV_del s hs.le])
  have hff_nn : ∀ m : ℕ, 0 ≤ fallingFact (D.b_val / (D.q_dim : ℝ)) m := by
    intro m
    obtain ⟨g, g', C, hg0, hg1, hg_nn, hg_deriv, hg_le, hV_ge⟩ := D.hvol_gronwall m
    let h : ℝ → ℝ := fun s => Real.exp (-C * s) * g s
    have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt h (Real.exp (-C * s) * (g' s - C * g s)) s := fun s hs => by
      have h1 : HasDerivAt (fun t : ℝ => -C * t) (-C) s := by
        simpa using (hasDerivAt_id s).const_mul (-C)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-C * t)) (Real.exp (-C * s) * (-C)) s :=
        h1.exp
      have h3 := h2.mul (hg_deriv s hs)
      convert h3 using 1; ring
    have hh_anti : AntitoneOn h (Set.Icc (0 : ℝ) 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => Real.exp (-C * s) * (g' s - C * g s))
        (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun s hs => (hh_deriv s hs).continuousAt.continuousWithinAt
      · intro s hs
        exact (hh_deriv s (interior_subset hs)).hasDerivWithinAt
      · intro s hs
        have hs' : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hg_le s hs'))
    have hh1_le : h 1 ≤ h 0 := hh_anti ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
    have hh0 : h 0 = 0 := by simp [h, hg0]
    rw [hh0] at hh1_le
    have hg1_le0 : g 1 ≤ 0 := by
      have hexp : 0 < Real.exp (-C * 1) := Real.exp_pos _
      nlinarith [show h 1 = Real.exp (-C * 1) * g 1 from rfl]
    have hg1_eq0 : g 1 = 0 := le_antisymm hg1_le0 (hg_nn 1 ⟨zero_le_one, le_refl 1⟩)
    have h1psd : (Matrix.of (fun _ _ : Fin m => (1 : ℝ))).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; rfl, fun x => ?_⟩
      have hdot : star x ⬝ᵥ (Matrix.of (fun _ _ : Fin m => (1 : ℝ))).mulVec x =
          (∑ i : Fin m, x i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, star_trivial, sq,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hdot]; exact sq_nonneg _
    have hV_nn := D.hV_vol_nn m _ h1psd
    rw [← D.hF_rank1 m]
    linarith
  exact ⟨hsecant, lem_block_volume_integrality (D.b_val / (D.q_dim : ℝ))
    (div_pos D.hb_pos (Nat.cast_pos.mpr D.hq_pos)) hff_nn⟩

/-- **Lemma 4.6(a) Two-Placement Variance Collapse (`step4eB_two_placement_collapse`, `TeX 2669–2686`):**
From `[Chandler Lemma 7.2]` second-moment domination and conditional-mean identity, proves
`∀ ω ∈ Ω_pl, 0 < p_pl ω → X_pl ω = Y_pl ω` (`Q = I`). -/
theorem step4eB_two_placement_collapse
    {U J ι_blk : Type} [Group U] [Fintype U] [Group J] [Fintype J] [Fintype ι_blk]
    {T : Subgroup U} [T.Normal] {lam : T →* ℂˣ} {t_T : T} {c_U : U}
    {φ_J : J →* U} {t_i : J} {b_blk : ι_blk → ℕ}
    (D : OutsideSec4BlockData T lam t_T c_U φ_J t_i b_blk) :
    ∀ ω ∈ D.Ω_pl, 0 < D.p_pl ω → D.X_pl ω = D.Y_pl ω := by
  have hsum_sq : ∑ ω ∈ D.Ω_pl, D.p_pl ω * (D.X_pl ω - D.Y_pl ω) ^ 2 = 0 := by
    have hexp : ∑ ω ∈ D.Ω_pl, D.p_pl ω * (D.X_pl ω - D.Y_pl ω) ^ 2 =
        (∑ ω ∈ D.Ω_pl, D.p_pl ω * (D.X_pl ω) ^ 2) -
        2 * (∑ ω ∈ D.Ω_pl, D.p_pl ω * (D.X_pl ω * D.Y_pl ω)) +
        (∑ ω ∈ D.Ω_pl, D.p_pl ω * (D.Y_pl ω) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    have hle : ∑ ω ∈ D.Ω_pl, D.p_pl ω * (D.X_pl ω - D.Y_pl ω) ^ 2 ≤ 0 := by
      rw [hexp, D.hpl_cond_mean]; linarith [D.hpl_sq_le]
    have hge : 0 ≤ ∑ ω ∈ D.Ω_pl, D.p_pl ω * (D.X_pl ω - D.Y_pl ω) ^ 2 :=
      Finset.sum_nonneg fun ω hω => mul_nonneg (D.hp_pl_nn ω hω) (sq_nonneg _)
    exact le_antisymm hle hge
  intro ω hω hp
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun ω' hω' =>
    mul_nonneg (D.hp_pl_nn ω' hω') (sq_nonneg _)).mp hsum_sq ω hω
  have hsq0 : (D.X_pl ω - D.Y_pl ω) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hp.ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-! ### Part 2: Conditional-Expectation Parallelogram Polarization & Trace Cyclicity -/

/-- **Conditional-Expectation Parallelogram Polarization & Relatively Measurable Trace Cyclicity
(`step4eB_cond_expect_trace_eq`):**
From the two-sided conditional-expectation parallelogram inequalities on `Ω_ev` with random
orthogonal frames `U₁ ω, U₂ ω` (`U₁ ωᵀ * U₂ ω = R₁₂`), proves `Tr(M_bar) = n * α` without forcing
`M_bar = α I`! -/
theorem step4eB_cond_expect_trace_eq
    {n : ℕ} {α_ev : Type} (Ω_ev : Finset α_ev) (p_ev : α_ev → ℝ)
    (hp_sum : ∑ ω ∈ Ω_ev, p_ev ω = 1)
    (Y₁ Y₂ R₁₂ M_bar : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (hY₁ : IsUnit Y₁.det) (hY₂ : IsUnit Y₂.det) (hR₁₂ : IsUnit R₁₂.det)
    (U₁ U₂ : α_ev → Matrix (Fin n) (Fin n) ℝ)
    (hU₁_orth : ∀ ω ∈ Ω_ev, U₁ ω * (U₁ ω)ᵀ = 1)
    (hU₂_orth : ∀ ω ∈ Ω_ev, U₂ ω * (U₂ ω)ᵀ = 1)
    (hU₁_orth' : ∀ ω ∈ Ω_ev, (U₁ ω)ᵀ * U₁ ω = 1)
    (_hU₂_orth' : ∀ ω ∈ Ω_ev, (U₂ ω)ᵀ * U₂ ω = 1)
    (hcocycle : ∀ ω ∈ Ω_ev, (U₁ ω)ᵀ * U₂ ω = R₁₂)
    (hplus : ∀ z₁ z₂ : Fin n → ℝ,
      let C₁ : α_ev → Matrix (Fin n) (Fin n) ℝ := fun ω => U₁ ω * Y₁
      let C₂ : α_ev → Matrix (Fin n) (Fin n) ℝ := fun ω => U₂ ω * Y₂
      ∑ ω ∈ Ω_ev, p_ev ω *
          (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) +
            2 * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * M_bar * C₂ ω).mulVec z₂)) ≤
        ∑ ω ∈ Ω_ev, p_ev ω *
          (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) +
            2 * α * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * C₂ ω).mulVec z₂)))
    (hminus : ∀ z₁ z₂ : Fin n → ℝ,
      let C₁ : α_ev → Matrix (Fin n) (Fin n) ℝ := fun ω => U₁ ω * Y₁
      let C₂ : α_ev → Matrix (Fin n) (Fin n) ℝ := fun ω => U₂ ω * Y₂
      ∑ ω ∈ Ω_ev, p_ev ω *
          (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) -
            2 * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * M_bar * C₂ ω).mulVec z₂)) ≤
        ∑ ω ∈ Ω_ev, p_ev ω *
          (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) -
            2 * α * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * C₂ ω).mulVec z₂))) :
    M_bar.trace = (n : ℝ) * α := by
  let C₁ : α_ev → Matrix (Fin n) (Fin n) ℝ := fun ω => U₁ ω * Y₁
  let C₂ : α_ev → Matrix (Fin n) (Fin n) ℝ := fun ω => U₂ ω * Y₂
  have hcond_mat :
      ∑ ω ∈ Ω_ev, p_ev ω • ((C₁ ω)ᵀ * M_bar * C₂ ω) =
        α • ∑ ω ∈ Ω_ev, p_ev ω • ((C₁ ω)ᵀ * C₂ ω) := by
    have hbilin : ∀ z₁ z₂ : Fin n → ℝ,
        ∑ ω ∈ Ω_ev, p_ev ω * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * M_bar * C₂ ω).mulVec z₂) =
          α * ∑ ω ∈ Ω_ev, p_ev ω * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * C₂ ω).mulVec z₂) := by
      intro z₁ z₂
      have hp := hplus z₁ z₂
      have hm := hminus z₁ z₂
      have hsplit1 : ∀ f : α_ev → ℝ,
          ∑ ω ∈ Ω_ev, p_ev ω *
            (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) +
              2 * f ω) =
          (∑ ω ∈ Ω_ev, p_ev ω *
            (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂))) +
          2 * ∑ ω ∈ Ω_ev, p_ev ω * f ω := fun f => by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
      have hsplit2 : ∀ f : α_ev → ℝ,
          ∑ ω ∈ Ω_ev, p_ev ω *
            (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) -
              2 * f ω) =
          (∑ ω ∈ Ω_ev, p_ev ω *
            (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂))) -
          2 * ∑ ω ∈ Ω_ev, p_ev ω * f ω := fun f => by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
      have hmul_α : ∑ ω ∈ Ω_ev, p_ev ω * (α * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * C₂ ω).mulVec z₂)) =
          α * ∑ ω ∈ Ω_ev, p_ev ω * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * C₂ ω).mulVec z₂) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
      have hp' := hsplit1 (fun ω => z₁ ⬝ᵥ ((C₁ ω)ᵀ * M_bar * C₂ ω).mulVec z₂)
      have hp'' := hsplit1 (fun ω => α * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * C₂ ω).mulVec z₂))
      have hm' := hsplit2 (fun ω => z₁ ⬝ᵥ ((C₁ ω)ᵀ * M_bar * C₂ ω).mulVec z₂)
      have hm'' := hsplit2 (fun ω => α * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * C₂ ω).mulVec z₂))
      have hp_rew : ∑ ω ∈ Ω_ev, p_ev ω *
            (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) +
              2 * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * M_bar * C₂ ω).mulVec z₂)) ≤
          ∑ ω ∈ Ω_ev, p_ev ω *
            (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) +
              2 * (α * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * C₂ ω).mulVec z₂))) := by
        simpa only [mul_assoc] using hp
      have hm_rew : ∑ ω ∈ Ω_ev, p_ev ω *
            (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) -
              2 * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * M_bar * C₂ ω).mulVec z₂)) ≤
          ∑ ω ∈ Ω_ev, p_ev ω *
            (((C₁ ω).mulVec z₁) ⬝ᵥ ((C₁ ω).mulVec z₁) + ((C₂ ω).mulVec z₂) ⬝ᵥ ((C₂ ω).mulVec z₂) -
              2 * (α * (z₁ ⬝ᵥ ((C₁ ω)ᵀ * C₂ ω).mulVec z₂))) := by
        simpa only [mul_assoc] using hm
      linarith
    ext i j
    have h := hbilin (Pi.single i 1) (Pi.single j 1)
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
      Pi.single_apply, Finset.mul_sum] using h
  let Z_rel : Matrix (Fin n) (Fin n) ℝ := Y₂⁻¹ * R₁₂⁻¹ * (Y₁ᵀ)⁻¹
  have hY₁T : IsUnit (Y₁ᵀ).det := by rw [Matrix.det_transpose]; exact hY₁
  have hY₂_inv : Y₂ * Y₂⁻¹ = 1 := Matrix.mul_nonsing_inv Y₂ hY₂
  have hR₁₂_inv : R₁₂ * R₁₂⁻¹ = 1 := Matrix.mul_nonsing_inv R₁₂ hR₁₂
  have hY₁T_inv : (Y₁ᵀ)⁻¹ * Y₁ᵀ = 1 := Matrix.nonsing_inv_mul Y₁ᵀ hY₁T
  have htr_eq := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => (X * Z_rel).trace) hcond_mat
  have hLHS : ((∑ ω ∈ Ω_ev, p_ev ω • ((C₁ ω)ᵀ * M_bar * C₂ ω)) * Z_rel).trace = M_bar.trace := by
    rw [Finset.sum_mul, Matrix.trace_sum]
    have hterm : ∀ ω ∈ Ω_ev, ((p_ev ω • ((C₁ ω)ᵀ * M_bar * C₂ ω)) * Z_rel).trace = p_ev ω * M_bar.trace := by
      intro ω hω
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      have hRinv : R₁₂⁻¹ = (U₂ ω)ᵀ * U₁ ω := by
        have hmul : R₁₂ * ((U₂ ω)ᵀ * U₁ ω) = 1 := by
          rw [← hcocycle ω hω]
          calc (U₁ ω)ᵀ * U₂ ω * ((U₂ ω)ᵀ * U₁ ω)
              = (U₁ ω)ᵀ * (U₂ ω * (U₂ ω)ᵀ) * U₁ ω := by simp only [Matrix.mul_assoc]
            _ = (U₁ ω)ᵀ * U₁ ω := by rw [hU₂_orth ω hω, Matrix.mul_one]
            _ = 1 := hU₁_orth' ω hω
        have hleft := Matrix.nonsing_inv_mul R₁₂ hR₁₂
        calc R₁₂⁻¹ = R₁₂⁻¹ * (R₁₂ * ((U₂ ω)ᵀ * U₁ ω)) := by rw [hmul, Matrix.mul_one]
          _ = (R₁₂⁻¹ * R₁₂) * ((U₂ ω)ᵀ * U₁ ω) := by simp only [Matrix.mul_assoc]
          _ = (U₂ ω)ᵀ * U₁ ω := by rw [hleft, Matrix.one_mul]
      have hU_cancel : U₂ ω * R₁₂⁻¹ * (U₁ ω)ᵀ = 1 := by
        rw [hRinv]
        calc U₂ ω * ((U₂ ω)ᵀ * U₁ ω) * (U₁ ω)ᵀ
            = (U₂ ω * (U₂ ω)ᵀ) * (U₁ ω * (U₁ ω)ᵀ) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hU₂_orth ω hω, hU₁_orth ω hω, Matrix.mul_one]
      dsimp only [C₁, C₂, Z_rel]
      rw [Matrix.transpose_mul]
      calc (Y₁ᵀ * (U₁ ω)ᵀ * M_bar * (U₂ ω * Y₂) * (Y₂⁻¹ * R₁₂⁻¹ * (Y₁ᵀ)⁻¹)).trace
          = ((Y₁ᵀ * (U₁ ω)ᵀ * M_bar * (U₂ ω * Y₂) * (Y₂⁻¹ * R₁₂⁻¹)) * (Y₁ᵀ)⁻¹).trace := by
              congr 1; simp only [Matrix.mul_assoc]
        _ = ((Y₁ᵀ)⁻¹ * (Y₁ᵀ * (U₁ ω)ᵀ * M_bar * (U₂ ω * Y₂) * (Y₂⁻¹ * R₁₂⁻¹))).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((U₁ ω)ᵀ * M_bar * (U₂ ω * R₁₂⁻¹)).trace := by
              congr 1
              calc (Y₁ᵀ)⁻¹ * (Y₁ᵀ * (U₁ ω)ᵀ * M_bar * (U₂ ω * Y₂) * (Y₂⁻¹ * R₁₂⁻¹))
                  = ((Y₁ᵀ)⁻¹ * Y₁ᵀ) * (U₁ ω)ᵀ * M_bar * U₂ ω * (Y₂ * Y₂⁻¹) * R₁₂⁻¹ := by
                      simp only [Matrix.mul_assoc]
                _ = (U₁ ω)ᵀ * M_bar * (U₂ ω * R₁₂⁻¹) := by
                      rw [hY₁T_inv, Matrix.one_mul, hY₂_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (M_bar * (U₂ ω * R₁₂⁻¹ * (U₁ ω)ᵀ)).trace := by
              rw [Matrix.mul_assoc (U₁ ω)ᵀ M_bar (U₂ ω * R₁₂⁻¹), Matrix.trace_mul_comm,
                Matrix.mul_assoc]
        _ = M_bar.trace := by rw [hU_cancel, Matrix.mul_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hp_sum, one_mul]
  have hRHS : ((α • ∑ ω ∈ Ω_ev, p_ev ω • ((C₁ ω)ᵀ * C₂ ω)) * Z_rel).trace = (n : ℝ) * α := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
    have hterm : ∀ ω ∈ Ω_ev, ((p_ev ω • ((C₁ ω)ᵀ * C₂ ω)) * Z_rel).trace = p_ev ω * (n : ℝ) := by
      intro ω hω
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      dsimp only [C₁, C₂, Z_rel]
      rw [Matrix.transpose_mul]
      have hprod1 : Y₁ᵀ * (U₁ ω)ᵀ * (U₂ ω * Y₂) * (Y₂⁻¹ * R₁₂⁻¹ * (Y₁ᵀ)⁻¹) = 1 := by
        calc Y₁ᵀ * (U₁ ω)ᵀ * (U₂ ω * Y₂) * (Y₂⁻¹ * R₁₂⁻¹ * (Y₁ᵀ)⁻¹)
            = Y₁ᵀ * ((U₁ ω)ᵀ * U₂ ω) * (Y₂ * Y₂⁻¹) * R₁₂⁻¹ * (Y₁ᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
          _ = Y₁ᵀ * (R₁₂ * R₁₂⁻¹) * (Y₁ᵀ)⁻¹ := by
                rw [hcocycle ω hω, hY₂_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Y₁ᵀ * (Y₁ᵀ)⁻¹ := by rw [hR₁₂_inv, Matrix.mul_one]
          _ = 1 := Matrix.mul_nonsing_inv Y₁ᵀ hY₁T
      rw [hprod1, Matrix.trace_one, Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hp_sum, one_mul, mul_comm]
  rw [hLHS, hRHS] at htr_eq
  exact htr_eq

/-! ### Part 3: Joint Multi-Block Radical Quotient Construction (`F_free ⧸ rad(M_joint)`) -/

private lemma jointGram_symm {U ι_blk : Type} [Fintype U] [Fintype ι_blk] {b_blk : ι_blk → ℕ}
    (M : ∀ s₁ : ι_blk, U → ∀ s₂ : ι_blk, U → Matrix (Fin (4 * b_blk s₁)) (Fin (4 * b_blk s₂)) ℝ)
    (hM_symm : ∀ s₁ u s₂ v, (M s₁ u s₂ v)ᵀ = M s₂ v s₁ u)
    (f g : ∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) :
    jointBlockGramForm M f g = jointBlockGramForm M g f := by
  unfold jointBlockGramForm
  calc ∑ s₁ : ι_blk, ∑ u : U, ∑ s₂ : ι_blk, ∑ v : U, dotProduct (f s₁ u) ((M s₁ u s₂ v).mulVec (g s₂ v))
      = ∑ s₁ : ι_blk, ∑ s₂ : ι_blk, ∑ u : U, ∑ v : U, dotProduct (f s₁ u) ((M s₁ u s₂ v).mulVec (g s₂ v)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s₂ : ι_blk, ∑ s₁ : ι_blk, ∑ u : U, ∑ v : U, dotProduct (f s₁ u) ((M s₁ u s₂ v).mulVec (g s₂ v)) :=
          Finset.sum_comm
    _ = ∑ s₂ : ι_blk, ∑ s₁ : ι_blk, ∑ v : U, ∑ u : U, dotProduct (f s₁ u) ((M s₁ u s₂ v).mulVec (g s₂ v)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s₂ : ι_blk, ∑ v : U, ∑ s₁ : ι_blk, ∑ u : U, dotProduct (f s₁ u) ((M s₁ u s₂ v).mulVec (g s₂ v)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s₂ : ι_blk, ∑ v : U, ∑ s₁ : ι_blk, ∑ u : U, dotProduct (g s₂ v) ((M s₂ v s₁ u).mulVec (f s₁ u)) := by
          refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun v _ =>
            Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun u _ => ?_
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_symm, dotProduct_comm]

private lemma jointGram_add_left {U ι_blk : Type} [Fintype U] [Fintype ι_blk] {b_blk : ι_blk → ℕ}
    (M : ∀ s₁ : ι_blk, U → ∀ s₂ : ι_blk, U → Matrix (Fin (4 * b_blk s₁)) (Fin (4 * b_blk s₂)) ℝ)
    (f₁ f₂ g : ∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) :
    jointBlockGramForm M (f₁ + f₂) g = jointBlockGramForm M f₁ g + jointBlockGramForm M f₂ g := by
  simp only [jointBlockGramForm, Pi.add_apply, add_dotProduct, Finset.sum_add_distrib]

private lemma jointGram_smul_left {U ι_blk : Type} [Fintype U] [Fintype ι_blk] {b_blk : ι_blk → ℕ}
    (M : ∀ s₁ : ι_blk, U → ∀ s₂ : ι_blk, U → Matrix (Fin (4 * b_blk s₁)) (Fin (4 * b_blk s₂)) ℝ)
    (r : ℝ) (f g : ∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) :
    jointBlockGramForm M (r • f) g = r * jointBlockGramForm M f g := by
  simp only [jointBlockGramForm, Pi.smul_apply, smul_dotProduct, smul_eq_mul, Finset.mul_sum]

private lemma jointGram_add_right {U ι_blk : Type} [Fintype U] [Fintype ι_blk] {b_blk : ι_blk → ℕ}
    (M : ∀ s₁ : ι_blk, U → ∀ s₂ : ι_blk, U → Matrix (Fin (4 * b_blk s₁)) (Fin (4 * b_blk s₂)) ℝ)
    (hM_symm : ∀ s₁ u s₂ v, (M s₁ u s₂ v)ᵀ = M s₂ v s₁ u)
    (f g₁ g₂ : ∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) :
    jointBlockGramForm M f (g₁ + g₂) = jointBlockGramForm M f g₁ + jointBlockGramForm M f g₂ := by
  rw [jointGram_symm M hM_symm, jointGram_add_left,
    jointGram_symm M hM_symm g₁, jointGram_symm M hM_symm g₂]

private lemma jointGram_smul_right {U ι_blk : Type} [Fintype U] [Fintype ι_blk] {b_blk : ι_blk → ℕ}
    (M : ∀ s₁ : ι_blk, U → ∀ s₂ : ι_blk, U → Matrix (Fin (4 * b_blk s₁)) (Fin (4 * b_blk s₂)) ℝ)
    (hM_symm : ∀ s₁ u s₂ v, (M s₁ u s₂ v)ᵀ = M s₂ v s₁ u)
    (r : ℝ) (f g : ∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) :
    jointBlockGramForm M f (r • g) = r * jointBlockGramForm M f g := by
  rw [jointGram_symm M hM_symm, jointGram_smul_left, jointGram_symm M hM_symm]

private lemma jointGram_cauchy_schwarz {U ι_blk : Type} [Fintype U] [Fintype ι_blk] {b_blk : ι_blk → ℕ}
    (M : ∀ s₁ : ι_blk, U → ∀ s₂ : ι_blk, U → Matrix (Fin (4 * b_blk s₁)) (Fin (4 * b_blk s₂)) ℝ)
    (hM_symm : ∀ s₁ u s₂ v, (M s₁ u s₂ v)ᵀ = M s₂ v s₁ u)
    (hM_psd : ∀ f, 0 ≤ jointBlockGramForm M f f)
    (f g : ∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) :
    (jointBlockGramForm M f g) ^ 2 ≤ jointBlockGramForm M f f * jointBlockGramForm M g g := by
  set a := jointBlockGramForm M f f
  set b := jointBlockGramForm M f g
  set c := jointBlockGramForm M g g
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := fun t => by
    have h0 := hM_psd (t • f + g)
    have hexp : jointBlockGramForm M (t • f + g) (t • f + g) = a * t ^ 2 + 2 * b * t + c := by
      rw [jointGram_add_left, jointGram_add_right M hM_symm, jointGram_add_right M hM_symm,
        jointGram_smul_left, jointGram_smul_left, jointGram_smul_right M hM_symm,
        jointGram_smul_right M hM_symm, jointGram_symm M hM_symm g f]
      ring
    linarith
  have ha_nn : 0 ≤ a := hM_psd f
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have hb0 : b = 0 := by
      by_contra hne
      have hval := hquad (-(c + 1) / (2 * b))
      rw [← ha0] at hval
      have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcalc : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
        field_simp [h2b]; ring
      linarith
    rw [hb0, ← ha0]; norm_num
  · have hval := hquad (-b / a)
    have hmul : 0 ≤ a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c) := mul_nonneg ha_pos.le hval
    have hcalc : a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c) = a * c - b ^ 2 := by
      field_simp [ha_pos.ne']; ring
    linarith

private lemma jointGram_mem_rad_iff {U ι_blk : Type} [Fintype U] [Fintype ι_blk] {b_blk : ι_blk → ℕ}
    (M : ∀ s₁ : ι_blk, U → ∀ s₂ : ι_blk, U → Matrix (Fin (4 * b_blk s₁)) (Fin (4 * b_blk s₂)) ℝ)
    (hM_symm : ∀ s₁ u s₂ v, (M s₁ u s₂ v)ᵀ = M s₂ v s₁ u)
    (hM_psd : ∀ f, 0 ≤ jointBlockGramForm M f f)
    (f : ∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) :
    jointBlockGramForm M f f = 0 ↔ ∀ g, jointBlockGramForm M f g = 0 := by
  constructor
  · intro hf g
    have hcs := jointGram_cauchy_schwarz M hM_symm hM_psd f g
    rw [hf, zero_mul] at hcs
    exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
  · intro h; exact h f

private def jointGramRad {U ι_blk : Type} [Fintype U] [Fintype ι_blk] {b_blk : ι_blk → ℕ}
    (M : ∀ s₁ : ι_blk, U → ∀ s₂ : ι_blk, U → Matrix (Fin (4 * b_blk s₁)) (Fin (4 * b_blk s₂)) ℝ)
    (hM_symm : ∀ s₁ u s₂ v, (M s₁ u s₂ v)ᵀ = M s₂ v s₁ u)
    (hM_psd : ∀ f, 0 ≤ jointBlockGramForm M f f) :
    Submodule ℝ (∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) where
  carrier := { f | jointBlockGramForm M f f = 0 }
  zero_mem' := by simpa using jointGram_smul_left M 0 0 0
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    rw [Set.mem_ofPred_eq, jointGram_mem_rad_iff M hM_symm hM_psd] at hf₁ hf₂ ⊢
    intro g; rw [jointGram_add_left, hf₁ g, hf₂ g, add_zero]
  smul_mem' r {f} hf := by
    rw [Set.mem_ofPred_eq, jointGram_mem_rad_iff M hM_symm hM_psd] at hf ⊢
    intro g; rw [jointGram_smul_left, hf g, mul_zero]

private def JointGramQuot {U ι_blk : Type} [Fintype U] [Fintype ι_blk] {b_blk : ι_blk → ℕ}
    (M : ∀ s₁ : ι_blk, U → ∀ s₂ : ι_blk, U → Matrix (Fin (4 * b_blk s₁)) (Fin (4 * b_blk s₂)) ℝ)
    (hM_symm : ∀ s₁ u s₂ v, (M s₁ u s₂ v)ᵀ = M s₂ v s₁ u)
    (hM_psd : ∀ f, 0 ≤ jointBlockGramForm M f f) : Type :=
  (∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) ⧸ jointGramRad M hM_symm hM_psd

private instance instAddCommGroupJointQuot {U ι_blk : Type} [Fintype U] [Fintype ι_blk] {b_blk : ι_blk → ℕ}
    (M : ∀ s₁ : ι_blk, U → ∀ s₂ : ι_blk, U → Matrix (Fin (4 * b_blk s₁)) (Fin (4 * b_blk s₂)) ℝ)
    (hM_symm : ∀ s₁ u s₂ v, (M s₁ u s₂ v)ᵀ = M s₂ v s₁ u)
    (hM_psd : ∀ f, 0 ≤ jointBlockGramForm M f f) :
    AddCommGroup (JointGramQuot M hM_symm hM_psd) :=
  inferInstanceAs (AddCommGroup ((∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) ⧸ jointGramRad M hM_symm hM_psd))

private instance instModuleJointQuot {U ι_blk : Type} [Fintype U] [Fintype ι_blk] {b_blk : ι_blk → ℕ}
    (M : ∀ s₁ : ι_blk, U → ∀ s₂ : ι_blk, U → Matrix (Fin (4 * b_blk s₁)) (Fin (4 * b_blk s₂)) ℝ)
    (hM_symm : ∀ s₁ u s₂ v, (M s₁ u s₂ v)ᵀ = M s₂ v s₁ u)
    (hM_psd : ∀ f, 0 ≤ jointBlockGramForm M f f) :
    Module ℝ (JointGramQuot M hM_symm hM_psd) :=
  inferInstanceAs (Module ℝ ((∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)) ⧸ jointGramRad M hM_symm hM_psd))

private lemma norm_char_eq_one_4b {G : Type*} [Group G] [Fintype G] (η : G →* ℂˣ) (g : G) :
    ‖(η g : ℂ)‖ = 1 := by
  have hpow : (η g : ℂ) ^ Fintype.card G = 1 := by
    have h1 : (η g) ^ Fintype.card G = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
    simpa [Units.val_pow_eq_pow_val] using congrArg (fun u : ℂˣ => (u : ℂ)) h1
  have hn : ‖(η g : ℂ)‖ ^ Fintype.card G = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hn

private lemma star_char_eq_inv_4b {G : Type*} [Group G] [Fintype G] (η : G →* ℂˣ) (g : G) :
    star (η g : ℂ) = (η g : ℂ)⁻¹ := by
  have hnorm := norm_char_eq_one_4b η g
  have hmul : (η g : ℂ) * star (η g : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hnorm]; norm_num
  exact eq_inv_of_mul_eq_one_right hmul

/-- **Core Joint Radical-Quotient & Central-Idempotent Block Realization (`step4eB_joint_quotient_blocks`):**
Constructs `W := F_free ⧸ rad(M_joint)` together with `R_U`, `L_i`, `L_j`, `I_op = R_U (φ_J t_i)`,
pairwise-orthogonal central-idempotent subspaces `W_cent s := range (P_cent s)` satisfying
`4 * b_blk s ≤ finrank ℝ (W_cent s)`, and exact Wedderburn trace on every `W_cent s`! -/
theorem step4eB_joint_quotient_blocks
    {U J ι_blk : Type} [Group U] [Fintype U] [Group J] [Fintype J] [Fintype ι_blk]
    {T : Subgroup U} [T.Normal] {lam : T →* ℂˣ} {t_T t_neg1 : T} {c_U : U}
    {φ_J : J →* U} {t_i : J} {b_blk : ι_blk → ℕ}
    (D : OutsideSec4BlockData T lam t_T c_U φ_J t_i b_blk)
    (hlam_t : (lam t_T : ℂ) = Complex.I)
    (hlam_neg1 : (lam t_neg1 : ℂ) = -1)
    (hconj : c_U * (t_T : U) * c_U⁻¹ = ((t_T⁻¹ : T) : U))
    (hc2 : c_U * c_U = (t_neg1 : U)) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (_ : FiniteDimensional ℝ W)
      (R_U : U → (W ≃ₗᵢ[ℝ] W)) (L_i L_j : W →ₗᵢ[ℝ] W)
      (W_cent : ι_blk → Submodule ℝ W)
      (hW_RU : ∀ (s : ι_blk) (g : U) (w : W), w ∈ W_cent s → R_U g w ∈ W_cent s),
      -- (1) Right `U`-action and anticommuting skew left isometries `L_i, L_j` commuting with `R_U`
      R_U 1 = LinearIsometryEquiv.refl ℝ W ∧
      (∀ g₁ g₂ : U, R_U (g₁ * g₂) = (R_U g₁).trans (R_U g₂)) ∧
      (∀ w, L_i (L_i w) = -w) ∧
      (∀ w, L_j (L_j w) = -w) ∧
      (∀ w, L_j (L_i w) = -(L_i (L_j w))) ∧
      (∀ w, R_U (φ_J t_i) (R_U (φ_J t_i) w) = -w) ∧
      (∀ (g : U) (w : W), L_i (R_U g w) = R_U g (L_i w)) ∧
      (∀ (g : U) (w : W), L_j (R_U g w) = R_U g (L_j w)) ∧
      -- (2) Pairwise-orthogonal `R_U, L_i, L_j`-invariant central blocks `W_cent s` with `4 b_s ≤ dim`
      (∀ s t : ι_blk, s ≠ t → ∀ x ∈ W_cent s, ∀ y ∈ W_cent t, inner ℝ x y = 0) ∧
      (∀ (s : ι_blk) (w : W), w ∈ W_cent s → L_i w ∈ W_cent s) ∧
      (∀ (s : ι_blk) (w : W), w ∈ W_cent s → L_j w ∈ W_cent s) ∧
      (∀ s : ι_blk, 4 * b_blk s ≤ Module.finrank ℝ (W_cent s)) ∧
      -- (3) Exact Wedderburn trace on every `W_cent s`
      (∀ (s : ι_blk) (u : U),
        LinearMap.trace ℝ (W_cent s)
          (((R_U u).toLinearMap).restrict (fun w hw => hW_RU s u w hw)) =
          (Module.finrank ℝ (W_cent s) : ℝ) * D.τ_blk s u) := by
  classical
  let F := ∀ s : ι_blk, U → (Fin (4 * b_blk s) → ℝ)
  let Rad : Submodule ℝ F := jointGramRad D.M_joint D.hM_symm D.hM_psd
  let W := JointGramQuot D.M_joint D.hM_symm D.hM_psd
  let : Setoid F := Submodule.quotientRel Rad
  have hwell : ∀ a₁ b₁ a₂ b₂ : F,
      a₁ ≈ a₂ → b₁ ≈ b₂ → jointBlockGramForm D.M_joint a₁ b₁ = jointBlockGramForm D.M_joint a₂ b₂ := by
    intro f₁ g₁ f₂ g₂ hf hg
    have hf_sub : f₁ - f₂ ∈ Rad := by
      have hmem : -f₁ + f₂ ∈ Rad := (QuotientAddGroup.leftRel_apply).mp hf
      have hneg : -(-f₁ + f₂) ∈ Rad := Rad.neg_mem hmem
      convert hneg using 1; abel
    have hg_sub : g₁ - g₂ ∈ Rad := by
      have hmem : -g₁ + g₂ ∈ Rad := (QuotientAddGroup.leftRel_apply).mp hg
      have hneg : -(-g₁ + g₂) ∈ Rad := Rad.neg_mem hmem
      convert hneg using 1; abel
    have hf' : ∀ h, jointBlockGramForm D.M_joint (f₁ - f₂) h = 0 :=
      (jointGram_mem_rad_iff D.M_joint D.hM_symm D.hM_psd _).mp hf_sub
    have hg' : ∀ h, jointBlockGramForm D.M_joint (g₁ - g₂) h = 0 :=
      (jointGram_mem_rad_iff D.M_joint D.hM_symm D.hM_psd _).mp hg_sub
    have h1 : jointBlockGramForm D.M_joint f₁ g₁ - jointBlockGramForm D.M_joint f₂ g₁ = 0 := by
      have := hf' g₁
      rw [sub_eq_add_neg, jointGram_add_left, show -f₂ = (-1 : ℝ) • f₂ by simp,
        jointGram_smul_left] at this
      linarith
    have h2 : jointBlockGramForm D.M_joint f₂ g₁ - jointBlockGramForm D.M_joint f₂ g₂ = 0 := by
      have := hg' f₂
      rw [jointGram_symm D.M_joint D.hM_symm, sub_eq_add_neg,
        jointGram_add_right D.M_joint D.hM_symm, show -g₂ = (-1 : ℝ) • g₂ by simp,
        jointGram_smul_right D.M_joint D.hM_symm] at this
      linarith
    linarith
  let innerW : W → W → ℝ := Quotient.lift₂ (jointBlockGramForm D.M_joint) hwell
  let mkQ : F →ₗ[ℝ] W := Rad.mkQ
  have hmk_surj : Function.Surjective mkQ := Submodule.mkQ_surjective Rad
  let cd : InnerProductSpace.Core ℝ W :=
    { inner := innerW
      conj_inner_symm := fun x y => by
        refine Quotient.inductionOn₂' x y fun f g => jointGram_symm D.M_joint D.hM_symm g f
      re_inner_nonneg := fun x => by
        refine Quotient.inductionOn' x fun f => D.hM_psd f
      definite := fun x hx => by
        refine Quotient.inductionOn' x (fun f hf => (Submodule.Quotient.mk_eq_zero Rad).mpr hf) hx
      add_left := fun x y z => by
        refine Quotient.inductionOn₃' x y z fun f₁ f₂ g => jointGram_add_left D.M_joint f₁ f₂ g
      smul_left := fun x y r => by
        refine Quotient.inductionOn₂' x y fun f g => jointGram_smul_left D.M_joint r f g }
  let : InnerProductSpace.Core ℝ W := cd
  let : NormedAddCommGroup W := cd.toNormedAddCommGroup
  let : InnerProductSpace ℝ W := InnerProductSpace.ofCore _
  have hfinW : FiniteDimensional ℝ W :=
    Module.Finite.of_surjective mkQ (Submodule.mkQ_surjective Rad)
  have hinner_eq : ∀ f g : F, inner ℝ (mkQ f) (mkQ g) = jointBlockGramForm D.M_joint f g :=
    fun _ _ => rfl
  -- Single-block embeddings `V_S s` of dimension `4 * b_blk s`
  have hgram_single : ∀ (s₁ : ι_blk) (u : U) (x : Fin (4 * b_blk s₁) → ℝ)
      (s₂ : ι_blk) (v : U) (y : Fin (4 * b_blk s₂) → ℝ),
      jointBlockGramForm D.M_joint (Pi.single s₁ (Pi.single u x)) (Pi.single s₂ (Pi.single v y)) =
        dotProduct x ((D.M_joint s₁ u s₂ v).mulVec y) := by
    intro s₁ u x s₂ v y
    unfold jointBlockGramForm
    rw [Finset.sum_eq_single s₁]
    · rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single s₂]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro v' _ hv'; simp [Pi.single_eq_of_ne hv']
          · intro hv; exact (hv (Finset.mem_univ v)).elim
        · intro s₂' _ hs₂'
          refine Finset.sum_eq_zero fun v' _ => ?_
          simp [Pi.single_eq_of_ne hs₂']
        · intro hs₂; exact (hs₂ (Finset.mem_univ s₂)).elim
      · intro u' _ hu'
        refine Finset.sum_eq_zero fun s₂' _ => Finset.sum_eq_zero fun v' _ => ?_
        simp [Pi.single_eq_of_ne hu']
      · intro hu; exact (hu (Finset.mem_univ u)).elim
    · intro s₁' _ hs₁'
      refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun s₂' _ =>
        Finset.sum_eq_zero fun v' _ => ?_
      simp [Pi.single_eq_of_ne hs₁']
    · intro hs₁; exact (hs₁ (Finset.mem_univ s₁)).elim
  let copyS : ∀ s : ι_blk, (Fin (4 * b_blk s) → ℝ) →ₗ[ℝ] F := fun s =>
    (LinearMap.single ℝ (fun s' : ι_blk => U → (Fin (4 * b_blk s') → ℝ)) s).comp
      (LinearMap.single ℝ (fun _ : U => Fin (4 * b_blk s) → ℝ) 1)
  let embLin : ∀ s : ι_blk, EuclideanSpace ℝ (Fin (4 * b_blk s)) →ₗ[ℝ] W := fun s =>
    mkQ ∘ₗ copyS s ∘ₗ (EuclideanSpace.equiv (Fin (4 * b_blk s)) ℝ).toLinearMap
  have hemb_inner : ∀ (s : ι_blk) (x y : EuclideanSpace ℝ (Fin (4 * b_blk s))),
      inner ℝ (embLin s x) (embLin s y) = inner ℝ x y := by
    intro s x y
    change inner ℝ (mkQ (Pi.single s (Pi.single 1 x.ofLp)))
      (mkQ (Pi.single s (Pi.single 1 y.ofLp))) = inner ℝ x y
    rw [hinner_eq, hgram_single, D.hM_one s, Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  have hemb_norm : ∀ (s : ι_blk) (x : EuclideanSpace ℝ (Fin (4 * b_blk s))),
      ‖embLin s x‖ = ‖x‖ := fun s x => by
    have hsq : ‖embLin s x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hemb_inner]
    nlinarith [norm_nonneg (embLin s x), norm_nonneg x]
  let emb : ∀ s : ι_blk, EuclideanSpace ℝ (Fin (4 * b_blk s)) →ₗᵢ[ℝ] W := fun s =>
    { toLinearMap := embLin s, norm_map' := hemb_norm s }
  let V_S : ι_blk → Submodule ℝ W := fun s => LinearMap.range (embLin s)
  have : ∀ s : ι_blk, CompleteSpace (V_S s) := fun s => FiniteDimensional.complete ℝ (V_S s)
  let e_S : ∀ s : ι_blk, EuclideanSpace ℝ (Fin (4 * b_blk s)) ≃ₗᵢ[ℝ] V_S s := fun s =>
    { toLinearEquiv := LinearEquiv.ofInjective (embLin s) (emb s).injective
      norm_map' := fun x => hemb_norm s x }
  have hfinrank_VS : ∀ s : ι_blk, Module.finrank ℝ (V_S s) = 4 * b_blk s := fun s => by
    rw [← (e_S s).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  -- Right shift isometric action `R_U`
  let shiftR : U → (F →ₗ[ℝ] F) := fun g =>
    { toFun := fun f s u => f s (u * g⁻¹)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hshift_single : ∀ (g : U) (s : ι_blk) (u : U) (x : Fin (4 * b_blk s) → ℝ),
      shiftR g (Pi.single (M := fun s' : ι_blk => U → (Fin (4 * b_blk s') → ℝ)) s (Pi.single u x)) =
        Pi.single (M := fun s' : ι_blk => U → (Fin (4 * b_blk s') → ℝ)) s (Pi.single (u * g) x) := by
    intro g s u x
    funext s'
    by_cases hs : s' = s
    · subst hs
      funext w
      change ((Pi.single (M := fun s'' : ι_blk => U → (Fin (4 * b_blk s'') → ℝ)) s' (Pi.single u x)) s') (w * g⁻¹) =
        ((Pi.single (M := fun s'' : ι_blk => U → (Fin (4 * b_blk s'') → ℝ)) s' (Pi.single (u * g) x)) s') w
      simp only [Pi.single_eq_same]
      by_cases hw : w * g⁻¹ = u
      · have hw' : w = u * g := by rw [← hw, inv_mul_cancel_right]
        subst hw'; simp
      · have hw' : w ≠ u * g := fun h => hw (by simp [h])
        simp [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw']
    · funext w
      change ((Pi.single (M := fun s'' : ι_blk => U → (Fin (4 * b_blk s'') → ℝ)) s (Pi.single u x)) s') (w * g⁻¹) =
        ((Pi.single (M := fun s'' : ι_blk => U → (Fin (4 * b_blk s'') → ℝ)) s (Pi.single (u * g) x)) s') w
      simp [Pi.single_eq_of_ne hs]
  have hshift_gram : ∀ (g : U) (f₁ f₂ : F),
      jointBlockGramForm D.M_joint (shiftR g f₁) (shiftR g f₂) =
        jointBlockGramForm D.M_joint f₁ f₂ := by
    intro g f₁ f₂
    unfold jointBlockGramForm
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun u => ?_
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun v => ?_
    have hM : D.M_joint s₁ u s₂ v = D.M_joint s₁ (u * g⁻¹) s₂ (v * g⁻¹) := by
      simpa using D.hM_trans s₁ (u * g⁻¹) s₂ (v * g⁻¹) g
    change dotProduct (f₁ s₁ (u * g⁻¹)) ((D.M_joint s₁ u s₂ v).mulVec (f₂ s₂ (v * g⁻¹))) =
      dotProduct (f₁ s₁ (u * g⁻¹)) ((D.M_joint s₁ (u * g⁻¹) s₂ (v * g⁻¹)).mulVec (f₂ s₂ (v * g⁻¹)))
    rw [hM]
  have hshift_rad : ∀ g : U, Rad ≤ Rad.comap (shiftR g) := fun g f hf => by
    show jointBlockGramForm D.M_joint (shiftR g f) (shiftR g f) = 0
    rw [hshift_gram]; exact hf
  let R_lin : U → (W →ₗ[ℝ] W) := fun g => Rad.mapQ Rad (shiftR g) (hshift_rad g)
  have hR_one : R_lin 1 = LinearMap.id := by
    ext w; obtain ⟨f, rfl⟩ := hmk_surj w
    change mkQ (shiftR 1 f) = mkQ f; congr 1; funext s u; simp [shiftR]
  have hR_mul : ∀ g₁ g₂ : U, R_lin (g₁ * g₂) = (R_lin g₂).comp (R_lin g₁) := by
    intro g₁ g₂; ext w; obtain ⟨f, rfl⟩ := hmk_surj w
    change mkQ (shiftR (g₁ * g₂) f) = mkQ (shiftR g₂ (shiftR g₁ f))
    congr 1; funext s u; simp [shiftR, mul_assoc]
  have hR_norm : ∀ (g : U) (w : W), ‖R_lin g w‖ = ‖w‖ := by
    intro g w; obtain ⟨f, rfl⟩ := hmk_surj w
    have hsq : ‖R_lin g (mkQ f)‖ ^ 2 = ‖mkQ f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change jointBlockGramForm D.M_joint (shiftR g f) (shiftR g f) = jointBlockGramForm D.M_joint f f
      exact hshift_gram g f f
    nlinarith [norm_nonneg (R_lin g (mkQ f)), norm_nonneg (mkQ f)]
  let R_U : U → (W ≃ₗᵢ[ℝ] W) := fun g =>
    { toLinearEquiv :=
        { toLinearMap := R_lin g
          invFun := R_lin g⁻¹
          left_inv := fun w => by
            change ((R_lin g⁻¹).comp (R_lin g)) w = w
            rw [← hR_mul, mul_inv_cancel, hR_one]; rfl
          right_inv := fun w => by
            change ((R_lin g).comp (R_lin g⁻¹)) w = w
            rw [← hR_mul, inv_mul_cancel, hR_one]; rfl }
      norm_map' := hR_norm g }
  have hR1 : R_U 1 = LinearIsometryEquiv.refl ℝ W := by
    ext w; exact LinearMap.congr_fun hR_one w
  have hRmul : ∀ g₁ g₂ : U, R_U (g₁ * g₂) = (R_U g₁).trans (R_U g₂) := by
    intro g₁ g₂; ext w; exact LinearMap.congr_fun (hR_mul g₁ g₂) w
  have hR_apply_mul : ∀ (g₁ g₂ : U) (w : W), R_U (g₁ * g₂) w = R_U g₂ (R_U g₁ w) := by
    intro g₁ g₂ w; rw [hRmul]; rfl
  have hR_star : ∀ g : U, star ((R_U g).toContinuousLinearMap) = (R_U g⁻¹).toContinuousLinearMap := by
    intro g
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext; intro y
    apply ext_inner_left ℝ; intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℝ (R_U g x) y = inner ℝ x (R_U g⁻¹ y)
    have h1 := (R_U g⁻¹).inner_map_map (R_U g x) y
    have hinv : R_U g⁻¹ (R_U g x) = x := by rw [← hR_apply_mul, mul_inv_cancel, hR1]; rfl
    rw [hinv] at h1; exact h1.symm
  -- Compression trace on `V_S s`
  have hcomp_inner : ∀ (s : ι_blk) (u : U) (x y : EuclideanSpace ℝ (Fin (4 * b_blk s))),
      inner ℝ (e_S s x : W) (R_U u (e_S s y : W)) =
        dotProduct x.ofLp ((D.M_joint s 1 s u).mulVec y.ofLp) := by
    intro s u x y
    change inner ℝ (mkQ (Pi.single s (Pi.single 1 x.ofLp)))
      (mkQ (shiftR u (Pi.single s (Pi.single 1 y.ofLp)))) = _
    rw [hshift_single, one_mul, hinner_eq, hgram_single]
  have hcomp_vec : ∀ (s : ι_blk) (u : U) (y : EuclideanSpace ℝ (Fin (4 * b_blk s))),
      ((e_S s).symm ((V_S s).orthogonalProjectionOnto (R_U u (e_S s y : W)))).ofLp =
        (D.M_joint s 1 s u).mulVec y.ofLp := by
    intro s u y
    ext i
    let ei : EuclideanSpace ℝ (Fin (4 * b_blk s)) := WithLp.toLp 2 (Pi.single i 1)
    have h1 : inner ℝ ei ((e_S s).symm ((V_S s).orthogonalProjectionOnto (R_U u (e_S s y : W)))) =
        ((e_S s).symm ((V_S s).orthogonalProjectionOnto (R_U u (e_S s y : W)))).ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [ei, dotProduct, Pi.single_apply]
    have h2 : inner ℝ ei ((e_S s).symm ((V_S s).orthogonalProjectionOnto (R_U u (e_S s y : W)))) =
        inner ℝ (e_S s ei : W) (R_U u (e_S s y : W)) := by
      calc inner ℝ ei ((e_S s).symm ((V_S s).orthogonalProjectionOnto (R_U u (e_S s y : W))))
          = inner ℝ (e_S s ei) ((V_S s).orthogonalProjectionOnto (R_U u (e_S s y : W))) := by
              rw [← (e_S s).inner_map_map, (e_S s).apply_symm_apply]
        _ = inner ℝ (e_S s ei : W) (R_U u (e_S s y : W)) :=
              Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (e_S s ei) _
    rw [← h1, h2, hcomp_inner]; simp [ei, dotProduct, Pi.single_apply]
  have hcomp_trace : ∀ (s : ι_blk) (u : U),
      LinearMap.trace ℝ (V_S s)
        ((V_S s).orthogonalProjectionOnto.toLinearMap ∘ₗ (R_U u).toLinearMap ∘ₗ (V_S s).subtype) =
        Matrix.trace (D.M_joint s 1 s u) := by
    intro s u
    let e₁ : (Fin (4 * b_blk s) → ℝ) ≃ₗ[ℝ] V_S s :=
      (EuclideanSpace.equiv (Fin (4 * b_blk s)) ℝ).symm.toLinearEquiv.trans (e_S s).toLinearEquiv
    rw [← LinearMap.trace_conj'
      ((V_S s).orthogonalProjectionOnto.toLinearMap ∘ₗ (R_U u).toLinearMap ∘ₗ (V_S s).subtype) e₁.symm]
    have heq : (e₁.symm.conj
        ((V_S s).orthogonalProjectionOnto.toLinearMap ∘ₗ (R_U u).toLinearMap ∘ₗ (V_S s).subtype)) =
        Matrix.toLin' (D.M_joint s 1 s u) :=
      LinearMap.ext fun v => hcomp_vec s u (WithLp.toLp 2 v)
    have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin (4 * b_blk s)))
        (Pi.basisFun ℝ (Fin (4 * b_blk s))) (Matrix.toLin' (D.M_joint s 1 s u)) =
        D.M_joint s 1 s u := by
      ext i j; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [heq, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin (4 * b_blk s))), hmat]
  -- Left `U`-action `T_S` descended from `D.T_free` → `L_i, L_j`
  have hT_rad : ∀ u : U, Rad ≤ Rad.comap (D.T_free u) := by
    intro u f hf
    show jointBlockGramForm D.M_joint (D.T_free u f) (D.T_free u f) = 0
    rw [D.hT_free_gram u f (D.T_free u f)]
    have hcomp : D.T_free u⁻¹ (D.T_free u f) = f := by
      change ((D.T_free u⁻¹).comp (D.T_free u)) f = f
      rw [← D.hT_free_mul, inv_mul_cancel, D.hT_free_one]; rfl
    rw [hcomp]; exact hf
  let T_lin : U → (W →ₗ[ℝ] W) := fun u => Rad.mapQ Rad (D.T_free u) (hT_rad u)
  let T_clm : U → (W →L[ℝ] W) := fun u => (T_lin u).toContinuousLinearMap
  have hT_mk : ∀ (u : U) (f : F), T_clm u (mkQ f) = mkQ (D.T_free u f) := fun _ _ => rfl
  have hT_one : T_clm 1 = 1 := by
    apply ContinuousLinearMap.ext; intro w; obtain ⟨f, rfl⟩ := hmk_surj w
    rw [hT_mk, D.hT_free_one]; rfl
  have hT_mul : ∀ u v : U, T_clm (u * v) = T_clm u * T_clm v := by
    intro u v; apply ContinuousLinearMap.ext; intro w; obtain ⟨f, rfl⟩ := hmk_surj w
    change mkQ (D.T_free (u * v) f) = mkQ (D.T_free u (D.T_free v f))
    rw [D.hT_free_mul]; rfl
  let T_S : U →* (W →L[ℝ] W)ˣ :=
    { toFun := fun u =>
        { val := T_clm u
          inv := T_clm u⁻¹
          val_inv := by rw [← hT_mul, mul_inv_cancel, hT_one]
          inv_val := by rw [← hT_mul, inv_mul_cancel, hT_one] }
      map_one' := Units.ext hT_one
      map_mul' := fun u v => Units.ext (hT_mul u v) }
  have hT_unit : ∀ u : U, star ((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) =
      ((T_S u⁻¹ : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) := by
    intro u
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext; intro y; obtain ⟨g, rfl⟩ := hmk_surj y
    apply ext_inner_left ℝ; intro x; obtain ⟨f, rfl⟩ := hmk_surj x
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℝ (T_clm u (mkQ f)) (mkQ g) = inner ℝ (mkQ f) (T_clm u⁻¹ (mkQ g))
    rw [hT_mk, hT_mk, hinner_eq, hinner_eq, D.hT_free_gram]
  have hT_wt : ∀ t' : T, ((T_S (t' : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) =
      (lam t' : ℂ).re • (1 : W →L[ℝ] W) +
      (lam t' : ℂ).im • ((T_S (t_T : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) := by
    intro t'; apply ContinuousLinearMap.ext; intro w; obtain ⟨f, rfl⟩ := hmk_surj w
    change mkQ (D.T_free (t' : U) f) = (lam t' : ℂ).re • mkQ f + (lam t' : ℂ).im • mkQ (D.T_free (t_T : U) f)
    rw [D.hT_free_wt t' f, map_add, map_smul, map_smul]
  have hT_commR : ∀ (u g : U) (w : W), T_clm u (R_U g w) = R_U g (T_clm u w) := by
    intro u g w; obtain ⟨f, rfl⟩ := hmk_surj w
    change mkQ (D.T_free u (shiftR g f)) = mkQ (shiftR g (D.T_free u f))
    congr 1; funext s v; exact D.hT_free_commR u g⁻¹ f s v
  have hc2_mem : c_U * c_U ∈ T := by rw [hc2]; exact t_neg1.2
  have hlam_c2 : (lam ⟨c_U * c_U, hc2_mem⟩ : ℂ) = -1 := by
    have hsub : (⟨c_U * c_U, hc2_mem⟩ : T) = t_neg1 := Subtype.ext hc2
    rw [hsub]; exact hlam_neg1
  obtain ⟨L_i, L_j, _, hLi_eq, hLj_eq, hLi_sq, hLj_sq, hLij_anti, _⟩ :=
    sec4_isometries_of_quaternion_star_action T T_S hT_unit lam t_T hlam_t hT_wt
      c_U hconj hc2_mem hlam_c2
  have hLi_commR : ∀ (g : U) (w : W), L_i (R_U g w) = R_U g (L_i w) := fun g w => by
    rw [hLi_eq, hLi_eq]; exact hT_commR (t_T : U) g w
  have hLj_commR : ∀ (g : U) (w : W), L_j (R_U g w) = R_U g (L_j w) := fun g w => by
    rw [hLj_eq, hLj_eq]; exact hT_commR c_U g w
  -- `R_U (φ_J t_i)² = -id` from `D.hI_sq_gram`
  have hI_sq : ∀ w : W, R_U (φ_J t_i) (R_U (φ_J t_i) w) = -w := by
    have hinv_neg : ∀ w : W, R_U (φ_J t_i * φ_J t_i)⁻¹ w = -w := by
      intro w; obtain ⟨f, rfl⟩ := hmk_surj w
      apply ext_inner_right ℝ; intro z; obtain ⟨g, rfl⟩ := hmk_surj z
      rw [inner_neg_left]
      change jointBlockGramForm D.M_joint (shiftR (φ_J t_i * φ_J t_i)⁻¹ f) g =
        -(jointBlockGramForm D.M_joint f g)
      have hsh : shiftR (φ_J t_i * φ_J t_i)⁻¹ f = fun s v => f s (v * (φ_J t_i * φ_J t_i)) := by
        funext s v; simp [shiftR]
      rw [hsh]; exact D.hI_sq_gram f g
    intro w
    have h1 := congrArg (R_U (φ_J t_i * φ_J t_i)) (hinv_neg w)
    rw [← hR_apply_mul, inv_mul_cancel, hR1, map_neg] at h1
    change w = -(R_U (φ_J t_i * φ_J t_i) w) at h1
    rw [← hR_apply_mul]
    exact neg_eq_iff_eq_neg.mp h1.symm
  -- Central idempotent projections `P_cent s`
  let P_cent : ι_blk → (W →L[ℝ] W) := fun s =>
    ((Fintype.card U : ℝ)⁻¹) • ∑ u : U, (D.centIdemp s u) • (R_U u).toContinuousLinearMap
  have hP_apply : ∀ (s : ι_blk) (w : W),
      P_cent s w = ((Fintype.card U : ℝ)⁻¹) • ∑ u : U, (D.centIdemp s u) • R_U u w := by
    intro s w
    simp only [P_cent, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply]
    rfl
  have hP_mul : ∀ s t : ι_blk,
      P_cent s * P_cent t =
        ((Fintype.card U : ℝ)⁻¹) • ∑ w : U,
          (((Fintype.card U : ℝ)⁻¹) * ∑ v : U, D.centIdemp t v * D.centIdemp s (v⁻¹ * w)) •
            (R_U w).toContinuousLinearMap := by
    intro s t
    apply ContinuousLinearMap.ext; intro x
    change P_cent s (P_cent t x) = _
    rw [hP_apply s, hP_apply t]
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply]
    have hRHS_rew :
        ((Fintype.card U : ℝ)⁻¹) • ∑ w : U,
            (((Fintype.card U : ℝ)⁻¹) * ∑ v : U, D.centIdemp t v * D.centIdemp s (v⁻¹ * w)) •
              ((R_U w).toContinuousLinearMap x) =
        ((Fintype.card U : ℝ)⁻¹) • ∑ w : U,
            (((Fintype.card U : ℝ)⁻¹) * ∑ v : U, D.centIdemp t v * D.centIdemp s (v⁻¹ * w)) •
              R_U w x := rfl
    rw [hRHS_rew]
    have hLHS_exp :
        ((Fintype.card U : ℝ)⁻¹) • ∑ u : U, D.centIdemp s u •
            R_U u (((Fintype.card U : ℝ)⁻¹) • ∑ v : U, D.centIdemp t v • R_U v x) =
        ∑ v : U, ∑ u : U,
          (((Fintype.card U : ℝ)⁻¹) * ((Fintype.card U : ℝ)⁻¹) *
            (D.centIdemp t v * D.centIdemp s u)) • R_U (v * u) x := by
      rw [Finset.smul_sum]
      calc ∑ u : U, ((Fintype.card U : ℝ)⁻¹) • D.centIdemp s u •
              R_U u (((Fintype.card U : ℝ)⁻¹) • ∑ v : U, D.centIdemp t v • R_U v x)
          = ∑ u : U, ∑ v : U,
              (((Fintype.card U : ℝ)⁻¹) * ((Fintype.card U : ℝ)⁻¹) *
                (D.centIdemp t v * D.centIdemp s u)) • R_U (v * u) x := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [map_smul, map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [map_smul, ← hR_apply_mul, smul_smul, smul_smul, smul_smul]
              congr 1; ring
        _ = _ := Finset.sum_comm
    rw [hLHS_exp]
    have hreindex : ∀ v : U,
        ∑ u : U, (((Fintype.card U : ℝ)⁻¹) * ((Fintype.card U : ℝ)⁻¹) *
            (D.centIdemp t v * D.centIdemp s u)) • R_U (v * u) x =
          ∑ w : U, (((Fintype.card U : ℝ)⁻¹) * ((Fintype.card U : ℝ)⁻¹) *
            (D.centIdemp t v * D.centIdemp s (v⁻¹ * w))) • R_U w x := by
      intro v
      refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u => ?_
      change (((Fintype.card U : ℝ)⁻¹) * ((Fintype.card U : ℝ)⁻¹) *
          (D.centIdemp t v * D.centIdemp s u)) • R_U (v * u) x =
        (((Fintype.card U : ℝ)⁻¹) * ((Fintype.card U : ℝ)⁻¹) *
          (D.centIdemp t v * D.centIdemp s (v⁻¹ * (v * u)))) • R_U (v * u) x
      rw [inv_mul_cancel_left]
    simp_rw [hreindex]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_smul, smul_smul, ← Finset.mul_sum]
    congr 1; ring
  have hP_idem : ∀ s : ι_blk, P_cent s * P_cent s = P_cent s := fun s => by
    rw [hP_mul s s]
    congr 1; refine Finset.sum_congr rfl fun w _ => by rw [D.hcent_idem s w]
  have hP_orth : ∀ s t : ι_blk, s ≠ t → P_cent s * P_cent t = 0 := fun s t hst => by
    rw [hP_mul s t]
    apply ContinuousLinearMap.ext; intro x
    simp [D.hcent_orth t s hst.symm]
  have hP_self : ∀ s : ι_blk, star (P_cent s) = P_cent s := by
    intro s
    dsimp only [P_cent]
    rw [star_smul, star_trivial, star_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv U) _ _ fun u => ?_
    rw [star_smul, star_trivial, hR_star u, Equiv.inv_apply, D.hcent_symm s u]
  have hP_contr : ∀ (s : ι_blk) (x : W), ‖P_cent s x‖ ≤ ‖x‖ := by
    intro s x
    have hid : P_cent s (P_cent s x) = P_cent s x :=
      congrArg (fun f : W →L[ℝ] W => f x) (hP_idem s)
    have hadj : ContinuousLinearMap.adjoint (P_cent s) = P_cent s := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hP_self s]
    have horth : inner ℝ (P_cent s x) (x - P_cent s x) = 0 := by
      calc inner ℝ (P_cent s x) (x - P_cent s x)
          = inner ℝ x ((ContinuousLinearMap.adjoint (P_cent s)) (x - P_cent s x)) :=
              (ContinuousLinearMap.adjoint_inner_right (P_cent s) x _).symm
        _ = inner ℝ x (P_cent s (x - P_cent s x)) := by rw [hadj]
        _ = inner ℝ x 0 := by rw [map_sub, hid, sub_self]
        _ = 0 := inner_zero_right x
    have hpyth : ‖x‖ ^ 2 = ‖P_cent s x‖ ^ 2 + ‖x - P_cent s x‖ ^ 2 := by
      have hd : x = P_cent s x + (x - P_cent s x) := by abel
      conv_lhs => rw [hd]
      rw [norm_add_sq_real, horth]; ring
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖x - P_cent s x‖]) (norm_nonneg x)
  have hP_commR : ∀ (s : ι_blk) (g : U),
      P_cent s * (R_U g).toContinuousLinearMap = (R_U g).toContinuousLinearMap * P_cent s := by
    intro s g
    apply ContinuousLinearMap.ext; intro x
    change P_cent s (R_U g x) = R_U g (P_cent s x)
    rw [hP_apply, hP_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun u => ?_
    rw [map_smul, ← hR_apply_mul, ← hR_apply_mul]
    change D.centIdemp s u • R_U (g * u) x =
      D.centIdemp s (g * u * g⁻¹) • R_U ((g * u * g⁻¹) * g) x
    rw [D.hcent_conj s g u, inv_mul_cancel_right]
  have hP_commLi : ∀ (s : ι_blk) (w : W), P_cent s (L_i w) = L_i (P_cent s w) := by
    intro s w
    rw [hP_apply, hP_apply, map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun u _ => by rw [map_smul, hLi_commR]
  have hP_commLj : ∀ (s : ι_blk) (w : W), P_cent s (L_j w) = L_j (P_cent s w) := by
    intro s w
    rw [hP_apply, hP_apply, map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun u _ => by rw [map_smul, hLj_commR]
  -- Integrate `D.hpara_all` against `D.centIdemp s` to prove compressed trace = `4 * b_blk s`!
  have hV_trace : ∀ s : ι_blk,
      LinearMap.trace ℝ (V_S s)
        ((V_S s).orthogonalProjectionOnto.toLinearMap ∘ₗ
          (P_cent s).toLinearMap ∘ₗ (V_S s).subtype) =
        (Module.finrank ℝ (V_S s) : ℝ) := by
    intro s
    have hpara_tr : ∀ a : U,
        ((2 * (T.index : ℝ))⁻¹) *
          ∑ q : U ⧸ T,
            ((D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹)).trace +
             (D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace) =
          ((4 * b_blk s : ℕ) : ℝ) * D.τ_blk s a := by
      intro a
      obtain ⟨α_ev, Ω_ev, p_ev, Y₁, Y₂, R₁₂, U₁, U₂, hp_sum, hY₁, hY₂, hR₁₂,
        hU₁, hU₂, hU₁', hU₂', hcoc, hplus, hminus⟩ := D.hpara_all s a
      have htr := step4eB_cond_expect_trace_eq Ω_ev p_ev hp_sum Y₁ Y₂ R₁₂
        (((2 * (T.index : ℝ))⁻¹) •
          ∑ q : U ⧸ T, (D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹) +
            D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)))
        (D.τ_blk s a) hY₁ hY₂ hR₁₂ U₁ U₂ hU₁ hU₂ hU₁' hU₂' hcoc hplus hminus
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum] at htr
      have hadd : ∑ q : U ⧸ T,
            (D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹) +
              D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace =
          ∑ q : U ⧸ T,
            ((D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹)).trace +
             (D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace) :=
        Finset.sum_congr rfl fun q _ => Matrix.trace_add _ _
      rw [← hadd]; exact htr
    have hsum_int :
        ((Fintype.card U : ℝ)⁻¹) *
          ∑ u : U, D.centIdemp s u * (D.M_joint s 1 s u).trace =
          ((4 * b_blk s : ℕ) : ℝ) := by
      have hRHS : ((Fintype.card U : ℝ)⁻¹) *
          ∑ a : U, D.centIdemp s a * (((4 * b_blk s : ℕ) : ℝ) * D.τ_blk s a) =
          ((4 * b_blk s : ℕ) : ℝ) := by
        have hfac : ∑ a : U, D.centIdemp s a * (((4 * b_blk s : ℕ) : ℝ) * D.τ_blk s a) =
            ((4 * b_blk s : ℕ) : ℝ) * ∑ a : U, D.centIdemp s a * D.τ_blk s a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hfac, ← mul_assoc, mul_comm ((Fintype.card U : ℝ)⁻¹), mul_assoc, D.hcent_norm s, mul_one]
      have hLHS_eq : ∀ q : U ⧸ T,
          ∑ a : U, D.centIdemp s a *
              ((D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹)).trace +
               (D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace) =
            2 * ∑ u : U, D.centIdemp s u * (D.M_joint s 1 s u).trace := by
        intro q
        simp_rw [mul_add, Finset.sum_add_distrib]
        have h1 : ∑ a : U, D.centIdemp s a * (D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹)).trace =
            ∑ u : U, D.centIdemp s u * (D.M_joint s 1 s u).trace := by
          refine Fintype.sum_equiv (MulAut.conj (D.rep q)).toEquiv _ _ fun a => ?_
          change D.centIdemp s a * (D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹)).trace =
            D.centIdemp s (D.rep q * a * (D.rep q)⁻¹) *
              (D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹)).trace
          rw [D.hcent_conj s (D.rep q) a]
        have h2 : ∑ a : U, D.centIdemp s a * (D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace =
            ∑ u : U, D.centIdemp s u * (D.M_joint s 1 s u).trace := by
          refine Fintype.sum_equiv ((Equiv.inv U).trans (MulAut.conj (D.rep q)).toEquiv) _ _ fun a => ?_
          change D.centIdemp s a * (D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace =
            D.centIdemp s (D.rep q * a⁻¹ * (D.rep q)⁻¹) *
              (D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace
          rw [D.hcent_conj s (D.rep q) a⁻¹, D.hcent_symm s a]
        rw [h1, h2]; ring
      have hidx_pos : (0 : ℝ) < (T.index : ℝ) := by
        have hpos : 0 < T.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        exact_mod_cast hpos
      have hcard_q : (Fintype.card (U ⧸ T) : ℝ) = (T.index : ℝ) := by
        have hnat : Fintype.card (U ⧸ T) = T.index := by
          rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
        exact_mod_cast hnat
      have hLHS : ((Fintype.card U : ℝ)⁻¹) *
          ∑ a : U, D.centIdemp s a *
            (((2 * (T.index : ℝ))⁻¹) *
              ∑ q : U ⧸ T,
                ((D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹)).trace +
                 (D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace)) =
          ((Fintype.card U : ℝ)⁻¹) *
            ∑ u : U, D.centIdemp s u * (D.M_joint s 1 s u).trace := by
        congr 1
        have hpull :
            ∑ a : U, D.centIdemp s a *
              (((2 * (T.index : ℝ))⁻¹) *
                ∑ q : U ⧸ T,
                  ((D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹)).trace +
                   (D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace)) =
            ((2 * (T.index : ℝ))⁻¹) *
              ∑ q : U ⧸ T, ∑ a : U, D.centIdemp s a *
                ((D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹)).trace +
                 (D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace) := by
          calc ∑ a : U, D.centIdemp s a *
                (((2 * (T.index : ℝ))⁻¹) *
                  ∑ q : U ⧸ T,
                    ((D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹)).trace +
                     (D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace))
              = ∑ a : U, ((2 * (T.index : ℝ))⁻¹) *
                  ∑ q : U ⧸ T, D.centIdemp s a *
                    ((D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹)).trace +
                     (D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [← mul_assoc, mul_comm (D.centIdemp s a), mul_assoc, Finset.mul_sum]
            _ = ((2 * (T.index : ℝ))⁻¹) *
                  ∑ a : U, ∑ q : U ⧸ T, D.centIdemp s a *
                    ((D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹)).trace +
                     (D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace) := by
                  rw [← Finset.mul_sum]
            _ = ((2 * (T.index : ℝ))⁻¹) *
                  ∑ q : U ⧸ T, ∑ a : U, D.centIdemp s a *
                    ((D.M_joint s 1 s (D.rep q * a * (D.rep q)⁻¹)).trace +
                     (D.M_joint s 1 s (D.rep q * a⁻¹ * (D.rep q)⁻¹)).trace) := by
                  rw [Finset.sum_comm]
        rw [hpull]
        simp_rw [hLHS_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_q]
        field_simp [hidx_pos.ne']
      rw [← hLHS, ← hRHS]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [hpara_tr a]
    -- Expand `trace (pr_{V_S s} ∘ P_cent s ∘ subtype)` by linearity
    have hcomp_lin :
        (V_S s).orthogonalProjectionOnto.toLinearMap ∘ₗ (P_cent s).toLinearMap ∘ₗ (V_S s).subtype =
          ((Fintype.card U : ℝ)⁻¹) •
            ∑ u : U, (D.centIdemp s u) •
              ((V_S s).orthogonalProjectionOnto.toLinearMap ∘ₗ (R_U u).toLinearMap ∘ₗ (V_S s).subtype) := by
      ext v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        Submodule.coe_subtype, ContinuousLinearMap.coe_coe, hP_apply, map_smul, map_sum]
      rfl
    rw [hcomp_lin, map_smul, map_sum, smul_eq_mul]
    simp_rw [map_smul, smul_eq_mul, hcomp_trace s]
    rw [hsum_int, hfinrank_VS s]
  -- Apply `sec4_central_idempotent_fixes_WS_and_orth` → `P_cent s` fixes `V_S s` pointwise!
  have hfix_VS : ∀ (s : ι_blk) (x : W), x ∈ V_S s → P_cent s x = x :=
    (sec4_central_idempotent_fixes_WS_and_orth P_cent hP_self hP_contr hP_orth V_S hV_trace
      (fun u : U => (R_U u).toContinuousLinearMap) hP_commR).1
  let W_cent : ι_blk → Submodule ℝ W := fun s => LinearMap.range (P_cent s).toLinearMap
  have hmem_Wcent : ∀ (s : ι_blk) (w : W), w ∈ W_cent s ↔ P_cent s w = w := fun s w => by
    constructor
    · rintro ⟨x, rfl⟩
      exact congrArg (fun f : W →L[ℝ] W => f x) (hP_idem s)
    · intro h; exact ⟨w, h⟩
  have hW_RU : ∀ (s : ι_blk) (g : U) (w : W), w ∈ W_cent s → R_U g w ∈ W_cent s := by
    intro s g w hw
    rw [hmem_Wcent] at hw ⊢
    have hc := congrArg (fun f : W →L[ℝ] W => f w) (hP_commR s g)
    change P_cent s (R_U g w) = R_U g (P_cent s w) at hc
    rw [hc, hw]
  have hW_Li : ∀ (s : ι_blk) (w : W), w ∈ W_cent s → L_i w ∈ W_cent s := by
    intro s w hw; rw [hmem_Wcent] at hw ⊢; rw [hP_commLi, hw]
  have hW_Lj : ∀ (s : ι_blk) (w : W), w ∈ W_cent s → L_j w ∈ W_cent s := by
    intro s w hw; rw [hmem_Wcent] at hw ⊢; rw [hP_commLj, hw]
  have hW_orth : ∀ s t : ι_blk, s ≠ t → ∀ x ∈ W_cent s, ∀ y ∈ W_cent t, inner ℝ x y = 0 := by
    intro s t hst x hx y hy
    rw [hmem_Wcent] at hx hy
    rw [← hx, ← hy]
    have hadj : ContinuousLinearMap.adjoint (P_cent s) = P_cent s := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hP_self s]
    calc inner ℝ (P_cent s x) (P_cent t y)
        = inner ℝ x ((ContinuousLinearMap.adjoint (P_cent s)) (P_cent t y)) :=
            (ContinuousLinearMap.adjoint_inner_right (P_cent s) x _).symm
      _ = inner ℝ x ((P_cent s * P_cent t) y) := by rw [hadj]; rfl
      _ = 0 := by rw [hP_orth s t hst, zero_apply, inner_zero_right]
  have hW_dim : ∀ s : ι_blk, 4 * b_blk s ≤ Module.finrank ℝ (W_cent s) := by
    intro s
    have hle : V_S s ≤ W_cent s := fun x hx => (hmem_Wcent s x).mpr (hfix_VS s x hx)
    rw [← hfinrank_VS s]
    exact Submodule.finrank_mono hle
  -- Apply `D.hwedderburn_trace` to each `W_cent s`
  have hW_trace : ∀ (s : ι_blk) (u : U),
      LinearMap.trace ℝ (W_cent s)
        (((R_U u).toLinearMap).restrict (fun w hw => hW_RU s u w hw)) =
        (Module.finrank ℝ (W_cent s) : ℝ) * D.τ_blk s u := by
    intro s u
    let R_S : U → (W_cent s ≃ₗᵢ[ℝ] W_cent s) := fun g =>
      { toLinearEquiv :=
          { toLinearMap := ((R_U g).toLinearMap).restrict (fun w hw => hW_RU s g w hw)
            invFun := fun v => ⟨R_U g⁻¹ v.1, hW_RU s g⁻¹ v.1 v.2⟩
            left_inv := fun v => Subtype.ext (by
              change R_U g⁻¹ (R_U g v.1) = v.1
              rw [← hR_apply_mul, mul_inv_cancel, hR1]; rfl)
            right_inv := fun v => Subtype.ext (by
              change R_U g (R_U g⁻¹ v.1) = v.1
              rw [← hR_apply_mul, inv_mul_cancel, hR1]; rfl) }
        norm_map' := fun v => (R_U g).norm_map v.1 }
    have hRS1 : R_S 1 = LinearIsometryEquiv.refl ℝ (W_cent s) := by
      ext v; exact congrArg (fun f : W ≃ₗᵢ[ℝ] W => f v.1) hR1
    have hRSmul : ∀ g₁ g₂ : U, R_S (g₁ * g₂) = (R_S g₁).trans (R_S g₂) := by
      intro g₁ g₂; ext v; exact hR_apply_mul g₁ g₂ v.1
    have hRS_fix : ∀ v : W_cent s,
        ((Fintype.card U : ℝ)⁻¹) • ∑ g : U, (D.centIdemp s g) • (R_S g v) = v := by
      intro v
      apply Subtype.ext
      have hcoe : (((((Fintype.card U : ℝ)⁻¹) • ∑ g : U, (D.centIdemp s g) • (R_S g v)) : W_cent s) : W) =
          P_cent s v.1 := by
        rw [hP_apply, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum]
        rfl
      rw [hcoe]
      exact (hmem_Wcent s v.1).mp v.2
    exact D.hwedderburn_trace s (W_cent s) R_S hRS1 hRSmul hRS_fix u
  exact ⟨W, inferInstance, inferInstance, hfinW, R_U, L_i, L_j, W_cent, hW_RU,
    hR1, hRmul, hLi_sq, hLj_sq, hLij_anti, hI_sq, hLi_commR, hLj_commR,
    hW_orth, hW_Li, hW_Lj, hW_dim, hW_trace⟩

/-! ### Part 4: Character-Isotypic Projection Trace & Direction Extraction (`§4.5`, `Eq. (4.6)`) -/

/-- Private helper: trace of a linear endomorphism `A` on a direct sum `IsCompl E₁ E₂` of
`A`-invariant subspaces equals `Tr(A|_{E₁}) + Tr(A|_{E₂})`. -/
private lemma trace_eq_add_restrict_of_isCompl
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {E₁ E₂ : Submodule ℝ V} (hcompl : IsCompl E₁ E₂)
    (A : V →ₗ[ℝ] V) (hA₁ : ∀ x ∈ E₁, A x ∈ E₁) (hA₂ : ∀ x ∈ E₂, A x ∈ E₂) :
    LinearMap.trace ℝ V A =
      LinearMap.trace ℝ E₁ (A.restrict hA₁) + LinearMap.trace ℝ E₂ (A.restrict hA₂) := by
  let b₁ := Module.finBasis ℝ E₁
  let b₂ := Module.finBasis ℝ E₂
  let eSplit : (E₁ × E₂) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl E₁ E₂ hcompl
  let bV := (b₁.prod b₂).map eSplit
  rw [LinearMap.trace_eq_matrix_trace ℝ bV A, LinearMap.trace_eq_matrix_trace ℝ b₁ (A.restrict hA₁),
    LinearMap.trace_eq_matrix_trace ℝ b₂ (A.restrict hA₂),
    Matrix.trace, Fintype.sum_sum_type, Matrix.trace, Matrix.trace]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag, LinearMap.toMatrix_apply, bV, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply]
    have hb : eSplit ((b₁.prod b₂) (Sum.inl i)) = (b₁ i : V) := by
      rw [Module.Basis.prod_apply]
      change (b₁ i : V) + (0 : V) = (b₁ i : V)
      rw [add_zero]
    have hA_in : A (b₁ i : V) = ((A.restrict hA₁ (b₁ i) : E₁) : V) := rfl
    have hinv : eSplit.symm (A (b₁ i : V)) = (A.restrict hA₁ (b₁ i), 0) := by
      apply eSplit.injective
      rw [eSplit.apply_symm_apply]
      change A (b₁ i : V) = ((A.restrict hA₁ (b₁ i) : E₁) : V) + (0 : V)
      rw [hA_in, add_zero]
    rw [hb, hinv]
    exact Module.Basis.prod_repr_inl b₁ b₂ (A.restrict hA₁ (b₁ i), 0) i
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag, LinearMap.toMatrix_apply, bV, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply]
    have hb : eSplit ((b₁.prod b₂) (Sum.inr j)) = (b₂ j : V) := by
      rw [Module.Basis.prod_apply]
      change (0 : V) + (b₂ j : V) = (b₂ j : V)
      rw [zero_add]
    have hA_in : A (b₂ j : V) = ((A.restrict hA₂ (b₂ j) : E₂) : V) := rfl
    have hinv : eSplit.symm (A (b₂ j : V)) = (0, A.restrict hA₂ (b₂ j)) := by
      apply eSplit.injective
      rw [eSplit.apply_symm_apply]
      change A (b₂ j : V) = (0 : V) + ((A.restrict hA₂ (b₂ j) : E₂) : V)
      rw [hA_in, zero_add]
    rw [hb, hinv]
    exact Module.Basis.prod_repr_inr b₁ b₂ (0, A.restrict hA₂ (b₂ j)) j

/-- Private helper: sum of `finrank` of pairwise-orthogonal subspaces inside a target subspace `T`
is bounded above by `finrank T`. -/
private lemma sum_finrank_le_of_pairwise_orth
    {W ι : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [Fintype ι] (S : ι → Submodule ℝ W) (T : Submodule ℝ W)
    (hle : ∀ i, S i ≤ T)
    (horth : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, inner ℝ x y = 0) :
    ∑ i : ι, Module.finrank ℝ (S i) ≤ Module.finrank ℝ T := by
  have hind : ∀ (s : Finset ι),
      ∑ i ∈ s, Module.finrank ℝ (S i) = Module.finrank ℝ (Finset.sup s S : Submodule ℝ W) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sup_empty, finrank_bot]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert, ih]
      have hdisj : Disjoint (S a) (Finset.sup s S) := by
        rw [Submodule.disjoint_def]
        intro x hxa hxs
        have horth_sup : ∀ y ∈ Finset.sup s S, inner ℝ x y = 0 := by
          have hsub : Finset.sup s S ≤ (Submodule.span ℝ {x})ᗮ := by
            refine Finset.sup_le fun b hb => ?_
            intro y hy
            rw [Submodule.mem_orthogonal]
            intro z hz
            rw [Submodule.mem_span_singleton] at hz
            rcases hz with ⟨r, rfl⟩
            rw [inner_smul_left, RCLike.conj_to_real,
              horth a b (fun h => ha (h ▸ hb)) x hxa y hy, mul_zero]
          intro y hy
          exact (Submodule.mem_orthogonal _ _).mp (hsub hy) x (Submodule.subset_span (Set.mem_singleton x))
        exact inner_self_eq_zero.mp (horth_sup x hxs)
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S a) (Finset.sup s S)
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hadd
      exact hadd.symm
  rw [hind Finset.univ]
  exact Submodule.finrank_mono (Finset.sup_le fun i _ => hle i)

/-- Private diamond-free wrapper equipping any `L_i`-invariant finite-dimensional real subspace `S`
with a genuine `ℂ`-inner-product space structure (`2 * dC = finrank ℝ S`) and `ℂ`-orthonormal basis. -/
private def ComplexSubspace4b {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (S : Submodule ℝ W) : Type _ := S

private instance instAddCommGroupCSub4b {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (S : Submodule ℝ W) : AddCommGroup (ComplexSubspace4b S) := inferInstanceAs (AddCommGroup S)

private instance instModuleRealCSub4b {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (S : Submodule ℝ W) : Module ℝ (ComplexSubspace4b S) := inferInstanceAs (Module ℝ S)

private lemma cSmul_mul_4b {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L_i : W →ₗᵢ[ℝ] W) (hLi : ∀ w, L_i (L_i w) = -w) (z₁ z₂ : ℂ) (w : W) :
    cSmulOfIsom L_i (z₁ * z₂) w = cSmulOfIsom L_i z₁ (cSmulOfIsom L_i z₂ w) := by
  simp only [cSmulOfIsom, Complex.mul_re, Complex.mul_im, map_add, map_smul, hLi, smul_add,
    smul_smul, smul_neg, sub_smul, add_smul]
  abel

private lemma skew_Li_4b {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L_i : W →ₗᵢ[ℝ] W) (hLi : ∀ w, L_i (L_i w) = -w) (x y : W) :
    inner ℝ (L_i x) y = -inner ℝ x (L_i y) := by
  calc inner ℝ (L_i x) y = inner ℝ (L_i (L_i x)) (L_i y) := (L_i.inner_map_map (L_i x) y).symm
    _ = inner ℝ (-x) (L_i y) := by rw [hLi x]
    _ = -inner ℝ x (L_i y) := inner_neg_left x (L_i y)

private lemma complex_orthonormal_basis_of_Li_inv
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (L_i : W →ₗᵢ[ℝ] W) (hLi_sq : ∀ w, L_i (L_i w) = -w)
    (S : Submodule ℝ W) (hS_inv : ∀ w ∈ S, L_i w ∈ S) :
    ∃ (dC : ℕ) (b : Fin dC → S),
      2 * dC = Module.finrank ℝ S ∧
      (∀ (i j : Fin dC) (z₁ z₂ : ℂ),
        inner ℝ (cSmulOfIsom L_i z₁ (b i : W)) (cSmulOfIsom L_i z₂ (b j : W)) =
          if i = j then (z₁ * star z₂).re else 0) := by
  let EC := ComplexSubspace4b S
  let toS : EC ≃ₗ[ℝ] S := LinearEquiv.refl ℝ S
  let LiS : S →ₗ[ℝ] S :=
    { toFun := fun x => ⟨L_i x.1, hS_inv x.1 x.2⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  let : Module ℂ EC :=
    { smul := fun z x => toS.symm (z.re • toS x + z.im • LiS (toS x))
      one_smul := fun x => by
        apply toS.injective
        change (1 : ℂ).re • toS x + (1 : ℂ).im • LiS (toS x) = toS x
        simp
      mul_smul := fun z₁ z₂ x => by
        apply toS.injective; apply Subtype.ext
        exact cSmul_mul_4b L_i hLi_sq z₁ z₂ (toS x : W)
      smul_zero := fun z => by
        apply toS.injective
        change z.re • (0 : S) + z.im • LiS 0 = 0
        simp
      smul_add := fun z x y => by
        apply toS.injective
        change z.re • (toS x + toS y) + z.im • LiS (toS x + toS y) =
          (z.re • toS x + z.im • LiS (toS x)) + (z.re • toS y + z.im • LiS (toS y))
        simp only [map_add, smul_add]; abel
      add_smul := fun z₁ z₂ x => by
        apply toS.injective
        change (z₁ + z₂).re • toS x + (z₁ + z₂).im • LiS (toS x) =
          (z₁.re • toS x + z₁.im • LiS (toS x)) + (z₂.re • toS x + z₂.im • LiS (toS x))
        simp only [Complex.add_re, Complex.add_im, add_smul]; abel
      zero_smul := fun x => by
        apply toS.injective
        change (0 : ℂ).re • toS x + (0 : ℂ).im • LiS (toS x) = 0
        simp }
  have hsmul_coe : ∀ (z : ℂ) (x : EC), ((toS (z • x) : S) : W) = cSmulOfIsom L_i z (toS x : W) :=
    fun _ _ => rfl
  let : IsScalarTower ℝ ℂ EC :=
    { smul_assoc := fun r z x => by
        apply toS.injective; apply Subtype.ext
        change (r • z).re • (toS x : W) + (r • z).im • L_i (toS x : W) =
          r • (z.re • (toS x : W) + z.im • L_i (toS x : W))
        simp [smul_add, smul_smul] }
  let cd : InnerProductSpace.Core ℂ EC :=
    { inner := fun x y => ⟨inner ℝ (toS x : W) (toS y : W), inner ℝ (L_i (toS x : W)) (toS y : W)⟩
      conj_inner_symm := fun x y => by
        apply Complex.ext
        · simp [real_inner_comm]
        · simp only [Complex.conj_im]
          have h := skew_Li_4b L_i hLi_sq (toS y : W) (toS x : W)
          have hc : inner ℝ (toS y : W) (L_i (toS x : W)) = inner ℝ (L_i (toS x : W)) (toS y : W) :=
            real_inner_comm _ _
          linarith
      re_inner_nonneg := fun x => real_inner_self_nonneg
      definite := fun x hx =>
        toS.injective (Subtype.ext (inner_self_eq_zero.mp (congrArg Complex.re hx)))
      add_left := fun x y z => by
        apply Complex.ext
        · exact inner_add_left (toS x : W) (toS y : W) (toS z : W)
        · change inner ℝ (L_i ((toS x : W) + (toS y : W))) (toS z : W) =
            inner ℝ (L_i (toS x : W)) (toS z : W) + inner ℝ (L_i (toS y : W)) (toS z : W)
          rw [map_add, inner_add_left]
      smul_left := fun x y c => by
        apply Complex.ext
        · simp only [hsmul_coe, cSmulOfIsom, inner_add_left, inner_smul_left,
            Complex.mul_re, Complex.conj_re, Complex.conj_im, RCLike.conj_to_real]; ring
        · simp only [hsmul_coe, cSmulOfIsom, map_add, map_smul, hLi_sq, inner_add_left,
            inner_smul_left, inner_neg_left, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            RCLike.conj_to_real]; ring }
  let : InnerProductSpace.Core ℂ EC := cd
  let : NormedAddCommGroup EC := cd.toNormedAddCommGroup
  let : InnerProductSpace ℂ EC := InnerProductSpace.ofCore _
  have hfinR : FiniteDimensional ℝ EC := Module.Finite.equiv toS.symm
  have hfinC : FiniteDimensional ℂ EC := Module.Finite.of_restrictScalars_finite ℝ ℂ EC
  set dC : ℕ := Module.finrank ℂ EC
  have hdim : 2 * dC = Module.finrank ℝ S := by
    have hmul := Module.finrank_mul_finrank ℝ ℂ EC
    rw [Complex.finrank_real_complex, toS.finrank_eq] at hmul
    exact hmul
  let bC := stdOrthonormalBasis ℂ EC
  refine ⟨dC, fun i => toS (bC i), hdim, fun i j z₁ z₂ => ?_⟩
  let x₁ : EC := z₁ • bC i
  let x₂ : EC := z₂ • bC j
  have hre : (inner ℂ x₁ x₂).re =
      inner ℝ (cSmulOfIsom L_i z₁ (toS (bC i) : W)) (cSmulOfIsom L_i z₂ (toS (bC j) : W)) := rfl
  rw [← hre]
  have hinnerC : inner ℂ x₁ x₂ = starRingEnd ℂ z₁ * z₂ * inner ℂ (bC i) (bC j) := by
    simp only [x₁, x₂, inner_smul_left, inner_smul_right]; ring
  rw [hinnerC, orthonormal_iff_ite.mp bC.orthonormal]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, mul_one]
    rw [← Complex.conj_re (z₁ * star z₂), map_mul, Complex.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  · simp [hij]

/-- Private helper: character-isotypic projection `Q_ψ` on `E_plus` and its exact dimension lower
bound `2 * ∑ b_s * blockCharWeight(ψ, s) ≤ finrank ℝ (range Q_ψ)`. -/
private lemma step4eB_char_isotypic_projection
    {U J H ι_blk : Type} [Group U] [Fintype U] [Group J] [Fintype J] [Group H] [Fintype H]
    [Fintype ι_blk]
    {T : Subgroup U} [T.Normal] {lam : T →* ℂˣ} {t_T : T} {c_U : U}
    {φ_J : J →* U} {t_i : J} {b_blk : ι_blk → ℕ}
    (D : OutsideSec4BlockData T lam t_T c_U φ_J t_i b_blk)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (R_U : U → (W ≃ₗᵢ[ℝ] W)) (L_i L_j : W →ₗᵢ[ℝ] W)
    (W_cent : ι_blk → Submodule ℝ W)
    (hW_RU : ∀ (s : ι_blk) (g : U) (w : W), w ∈ W_cent s → R_U g w ∈ W_cent s)
    (hR1 : R_U 1 = LinearIsometryEquiv.refl ℝ W)
    (hRmul : ∀ g₁ g₂ : U, R_U (g₁ * g₂) = (R_U g₁).trans (R_U g₂))
    (hLi_sq : ∀ w, L_i (L_i w) = -w)
    (hLj_sq : ∀ w, L_j (L_j w) = -w)
    (hLij_anti : ∀ w, L_j (L_i w) = -(L_i (L_j w)))
    (hI_sq : ∀ w, R_U (φ_J t_i) (R_U (φ_J t_i) w) = -w)
    (hLi_commR : ∀ (g : U) (w : W), L_i (R_U g w) = R_U g (L_i w))
    (hLj_commR : ∀ (g : U) (w : W), L_j (R_U g w) = R_U g (L_j w))
    (hW_orth : ∀ s t : ι_blk, s ≠ t → ∀ x ∈ W_cent s, ∀ y ∈ W_cent t, inner ℝ x y = 0)
    (hW_Li : ∀ (s : ι_blk) (w : W), w ∈ W_cent s → L_i w ∈ W_cent s)
    (hW_Lj : ∀ (s : ι_blk) (w : W), w ∈ W_cent s → L_j w ∈ W_cent s)
    (hW_dim : ∀ s : ι_blk, 4 * b_blk s ≤ Module.finrank ℝ (W_cent s))
    (hW_trace : ∀ (s : ι_blk) (u : U),
      LinearMap.trace ℝ (W_cent s)
        (((R_U u).toLinearMap).restrict (fun w hw => hW_RU s u w hw)) =
        (Module.finrank ℝ (W_cent s) : ℝ) * D.τ_blk s u)
    (π : J →* H) (hπ_surj : Function.Surjective π) (γ : J →* ℂˣ)
    (ht_i_center : ∀ k : J, k * t_i = t_i * k) :
    let I_op : W →ₗᵢ[ℝ] W := (R_U (φ_J t_i)).toLinearIsometry
    let E_plus : Submodule ℝ W := LinearMap.ker (-(L_i.toLinearMap ∘ₗ I_op.toLinearMap) - LinearMap.id)
    ∃ S_iso : (H →* ℂˣ) → Submodule ℝ W,
      (∀ ψ : H →* ℂˣ, S_iso ψ ≤ E_plus) ∧
      (∀ (ψ : H →* ℂˣ) (w : W), w ∈ S_iso ψ → L_i w ∈ S_iso ψ) ∧
      (∀ (ψ : H →* ℂˣ) (w : W), w ∈ S_iso ψ →
        ∀ k : J, R_U (φ_J k) w = cSmulOfIsom L_i ((γ k : ℂ) * (ψ (π k) : ℂ)) w) ∧
      (∀ (ψ₁ ψ₂ : H →* ℂˣ), ψ₁ ≠ ψ₂ →
        ∀ x ∈ S_iso ψ₁, ∀ y ∈ S_iso ψ₂, inner ℝ x y = 0) ∧
      (∀ ψ : H →* ℂˣ,
        2 * ∑ s : ι_blk, (b_blk s : ℝ) * blockCharWeight D.τ_blk φ_J t_i π γ ψ s ≤
          (Module.finrank ℝ (S_iso ψ) : ℝ)) := by
  intro I_op E_plus
  have hR_apply_mul : ∀ (g₁ g₂ : U) (w : W), R_U (g₁ * g₂) w = R_U g₂ (R_U g₁ w) := by
    intro g₁ g₂ w; rw [hRmul]; rfl
  let P_op : W →ₗ[ℝ] W := -(L_i.toLinearMap ∘ₗ I_op.toLinearMap)
  have hP_mem_plus : ∀ w : W, w ∈ E_plus ↔ I_op w = L_i w := fun w => by
    have h1 : w ∈ E_plus ↔ -(L_i (I_op w)) = w := by
      simp [E_plus, LinearMap.mem_ker, sub_eq_zero]
    rw [h1]
    constructor
    · intro h
      have h2 := congrArg L_i h
      rw [map_neg, hLi_sq, neg_neg] at h2; exact h2
    · intro h; rw [h, hLi_sq, neg_neg]
  have hP_sq : ∀ w : W, P_op (P_op w) = w := fun w => by
    change -(L_i (R_U (φ_J t_i) (-(L_i (R_U (φ_J t_i) w))))) = w
    rw [map_neg, map_neg, neg_neg, ← hLi_commR, hLi_sq, hI_sq, neg_neg]
  -- Define `Q_op ψ : W →ₗ[ℝ] W` on all of `W`
  let η : (H →* ℂˣ) → (J →* ℂˣ) := fun ψ => γ * (ψ.comp π)
  let cSmulLin : ℂ → (W →ₗ[ℝ] W) := fun z =>
    z.re • LinearMap.id + z.im • L_i.toLinearMap
  have hcSmulLin_apply : ∀ (z : ℂ) (w : W), cSmulLin z w = cSmulOfIsom L_i z w := fun _ _ => rfl
  let Q_op : (H →* ℂˣ) → (W →ₗ[ℝ] W) := fun ψ =>
    ((Fintype.card J : ℝ)⁻¹) • ∑ k : J, (cSmulLin ((η ψ k : ℂ)⁻¹)).comp (R_U (φ_J k)).toLinearMap
  have hQ_apply : ∀ (ψ : H →* ℂˣ) (w : W),
      Q_op ψ w = ((Fintype.card J : ℝ)⁻¹) •
        ∑ k : J, cSmulOfIsom L_i ((η ψ k : ℂ)⁻¹) (R_U (φ_J k) w) := by
    intro ψ w
    simp [Q_op, LinearMap.smul_apply, LinearMap.sum_apply, hcSmulLin_apply]
  -- `R_U (φ_J k)` commutes with `I_op` (by `ht_i_center`) and `L_i`, so preserves `E_plus`
  have hR_pres_Ep : ∀ (k : J) (w : W), w ∈ E_plus → R_U (φ_J k) w ∈ E_plus := by
    intro k w hw
    rw [hP_mem_plus] at hw ⊢
    change R_U (φ_J t_i) (R_U (φ_J k) w) = L_i (R_U (φ_J k) w)
    have hw' : R_U (φ_J t_i) w = L_i w := hw
    rw [← hR_apply_mul, ← map_mul, ht_i_center k, map_mul, hR_apply_mul, hw', hLi_commR]
  have hLi_pres_Ep : ∀ w : W, w ∈ E_plus → L_i w ∈ E_plus := by
    intro w hw
    rw [hP_mem_plus] at hw ⊢
    change R_U (φ_J t_i) (L_i w) = L_i (L_i w)
    have hw' : R_U (φ_J t_i) w = L_i w := hw
    rw [← hLi_commR, hw']
  have hQ_pres_Ep : ∀ (ψ : H →* ℂˣ) (w : W), w ∈ E_plus → Q_op ψ w ∈ E_plus := by
    intro ψ w hw
    rw [hQ_apply]
    refine E_plus.smul_mem _ (E_plus.sum_mem fun k _ => ?_)
    exact E_plus.add_mem (E_plus.smul_mem _ (hR_pres_Ep k w hw))
      (E_plus.smul_mem _ (hLi_pres_Ep _ (hR_pres_Ep k w hw)))
  have hQ_comm_Li : ∀ (ψ : H →* ℂˣ) (w : W), Q_op ψ (L_i w) = L_i (Q_op ψ w) := by
    intro ψ w
    rw [hQ_apply, hQ_apply, map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [cSmulOfIsom, map_add, map_smul, hLi_commR]
  -- Eigenaction of `R_U (φ_J g)` on `Q_op ψ w`
  have hR_on_Q : ∀ (ψ : H →* ℂˣ) (g : J) (w : W),
      R_U (φ_J g) (Q_op ψ w) = cSmulOfIsom L_i (η ψ g : ℂ) (Q_op ψ w) := by
    intro ψ g w
    rw [hQ_apply, map_smul, map_sum]
    have hsmul_sum : ∀ (z : ℂ) (a : ℝ) (f : J → W),
        cSmulOfIsom L_i z (a • ∑ k : J, f k) = a • ∑ k : J, cSmulOfIsom L_i z (f k) := by
      intro z a f
      simp only [cSmulOfIsom, map_smul, map_sum, Finset.sum_add_distrib, smul_add,
        Finset.smul_sum, smul_smul]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    rw [hsmul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => ?_
    change R_U (φ_J g) (cSmulOfIsom L_i ((η ψ k : ℂ)⁻¹) (R_U (φ_J k) w)) =
      cSmulOfIsom L_i (η ψ g : ℂ) (cSmulOfIsom L_i ((η ψ (k * g) : ℂ)⁻¹) (R_U (φ_J (k * g)) w))
    rw [← cSmul_mul_4b L_i hLi_sq, map_mul, Units.val_mul, mul_inv_rev,
      ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul, map_mul, hR_apply_mul]
    unfold cSmulOfIsom
    rw [map_add, map_smul, map_smul, ← hLi_commR]
  -- `Q_op ψ₁ (Q_op ψ₂ w) = (if ψ₁ = ψ₂ then Q_op ψ₂ w else 0)`
  have hQ_mul : ∀ (ψ₁ ψ₂ : H →* ℂˣ) (w : W),
      Q_op ψ₁ (Q_op ψ₂ w) = if ψ₁ = ψ₂ then Q_op ψ₂ w else 0 := by
    intro ψ₁ ψ₂ w
    rw [hQ_apply ψ₁]
    have hterm : ∀ k : J,
        cSmulOfIsom L_i ((η ψ₁ k : ℂ)⁻¹) (R_U (φ_J k) (Q_op ψ₂ w)) =
          cSmulOfIsom L_i (((ψ₁ (π k) : ℂ)⁻¹) * (ψ₂ (π k) : ℂ)) (Q_op ψ₂ w) := by
      intro k
      rw [hR_on_Q ψ₂ k w, ← cSmul_mul_4b L_i hLi_sq]
      have hratio : ((η ψ₁ k : ℂ)⁻¹) * (η ψ₂ k : ℂ) = ((ψ₁ (π k) : ℂ)⁻¹) * (ψ₂ (π k) : ℂ) := by
        simp only [η, MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul, mul_inv_rev]
        have hγ_ne : (γ k : ℂ) ≠ 0 := Units.ne_zero _
        field_simp [hγ_ne]
      rw [hratio]
    simp_rw [hterm]
    have hsum_c : ∀ (f : J → ℂ) (v : W),
        ∑ k : J, cSmulOfIsom L_i (f k) v = cSmulOfIsom L_i (∑ k : J, f k) v := by
      intro f v
      simp only [cSmulOfIsom, Finset.sum_add_distrib, ← Finset.sum_smul,
        Complex.re_sum, Complex.im_sum]
    rw [hsum_c]
    have hcardJ : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    by_cases hψ : ψ₁ = ψ₂
    · subst hψ
      have h1 : ∑ k : J, ((ψ₁ (π k) : ℂ)⁻¹) * (ψ₁ (π k) : ℂ) = (Fintype.card J : ℂ) := by
        simp
      rw [h1, ite_eq_left_iff.mpr fun h => (h rfl).elim]
      simp [cSmulOfIsom, smul_smul, hcardJ]
    · rw [ite_eq_right_iff.mpr fun h => (hψ h).elim]
      have hne_pt : ∃ k₀ : J, ((ψ₁ (π k₀) : ℂ)⁻¹) * (ψ₂ (π k₀) : ℂ) ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hψ
        ext a
        obtain ⟨k₀, rfl⟩ := hπ_surj a
        have hk := hall k₀
        have h1 : (ψ₂ (π k₀) : ℂ) = (ψ₁ (π k₀) : ℂ) := by
          have := congrArg (fun z : ℂ => (ψ₁ (π k₀) : ℂ) * z) hk
          simpa [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _)] using this
        exact h1.symm
      obtain ⟨k₀, hk₀⟩ := hne_pt
      set S_sum : ℂ := ∑ k : J, ((ψ₁ (π k) : ℂ)⁻¹) * (ψ₂ (π k) : ℂ)
      have hshift : (((ψ₁ (π k₀) : ℂ)⁻¹) * (ψ₂ (π k₀) : ℂ)) * S_sum = S_sum := by
        dsimp only [S_sum]
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft k₀) _ _ fun k => ?_
        change (((ψ₁ (π k₀) : ℂ)⁻¹) * (ψ₂ (π k₀) : ℂ)) * (((ψ₁ (π k) : ℂ)⁻¹) * (ψ₂ (π k) : ℂ)) =
          ((ψ₁ (π (k₀ * k)) : ℂ)⁻¹) * (ψ₂ (π (k₀ * k)) : ℂ)
        simp only [map_mul, Units.val_mul, mul_inv_rev]; ring
      have hS0 : S_sum = 0 := by
        have hmul0 : ((((ψ₁ (π k₀) : ℂ)⁻¹) * (ψ₂ (π k₀) : ℂ)) - 1) * S_sum = 0 := by
          linear_combination hshift
        exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hk₀)
      rw [hS0]
      simp [cSmulOfIsom]
  -- Self-adjointness of `Q_op ψ`
  have hQ_self : ∀ (ψ : H →* ℂˣ) (x y : W), inner ℝ (Q_op ψ x) y = inner ℝ x (Q_op ψ y) := by
    intro ψ x y
    rw [hQ_apply, hQ_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    congr 1
    rw [sum_inner, inner_sum]
    refine Fintype.sum_equiv (Equiv.inv J) _ _ fun k => ?_
    have hc_adj : ∀ (z : ℂ) (u v : W),
        inner ℝ (cSmulOfIsom L_i z u) v = inner ℝ u (cSmulOfIsom L_i (star z) v) := by
      intro z u v
      simp only [cSmulOfIsom, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, Complex.star_def, Complex.conj_re, Complex.conj_im,
        skew_Li_4b L_i hLi_sq u v]
      ring
    rw [hc_adj]
    have hstar : star ((η ψ k : ℂ)⁻¹) = (η ψ k⁻¹ : ℂ)⁻¹ := by
      rw [← star_char_eq_inv_4b (η ψ) k, star_star, map_inv, Units.val_inv_eq_inv_val, inv_inv]
    rw [hstar]
    have hR_adj : ∀ (u v : W), inner ℝ (R_U (φ_J k) u) v = inner ℝ u (R_U (φ_J k⁻¹) v) := by
      intro u v
      have h1 := (R_U (φ_J k⁻¹)).inner_map_map (R_U (φ_J k) u) v
      have hinv : R_U (φ_J k⁻¹) (R_U (φ_J k) u) = u := by
        rw [← hR_apply_mul, ← map_mul, mul_inv_cancel, map_one, hR1]; rfl
      rw [hinv] at h1; exact h1.symm
    have hcomm_c : R_U (φ_J k⁻¹) (cSmulOfIsom L_i ((η ψ k⁻¹ : ℂ)⁻¹) y) =
        cSmulOfIsom L_i ((η ψ k⁻¹ : ℂ)⁻¹) (R_U (φ_J k⁻¹) y) := by
      simp only [cSmulOfIsom, map_add, map_smul, hLi_commR]
    change inner ℝ (R_U (φ_J k) x) (cSmulOfIsom L_i ((η ψ k⁻¹ : ℂ)⁻¹) y) =
      inner ℝ x (cSmulOfIsom L_i ((η ψ k⁻¹ : ℂ)⁻¹) (R_U (φ_J k⁻¹) y))
    rw [hR_adj, hcomm_c]
  -- Define `S_iso ψ := E_plus.map (Q_op ψ)`
  let S_iso : (H →* ℂˣ) → Submodule ℝ W := fun ψ => E_plus.map (Q_op ψ)
  have hS_le_Ep : ∀ ψ : H →* ℂˣ, S_iso ψ ≤ E_plus := by
    intro ψ w hw; rcases hw with ⟨x, hx, rfl⟩; exact hQ_pres_Ep ψ x hx
  have hS_Li : ∀ (ψ : H →* ℂˣ) (w : W), w ∈ S_iso ψ → L_i w ∈ S_iso ψ := by
    intro ψ w hw; rcases hw with ⟨x, hx, rfl⟩
    exact ⟨L_i x, hLi_pres_Ep x hx, hQ_comm_Li ψ x⟩
  have hS_eig : ∀ (ψ : H →* ℂˣ) (w : W), w ∈ S_iso ψ →
      ∀ k : J, R_U (φ_J k) w = cSmulOfIsom L_i ((γ k : ℂ) * (ψ (π k) : ℂ)) w := by
    intro ψ w hw k; rcases hw with ⟨x, _, rfl⟩
    exact hR_on_Q ψ k x
  have hS_orth : ∀ (ψ₁ ψ₂ : H →* ℂˣ), ψ₁ ≠ ψ₂ →
      ∀ x ∈ S_iso ψ₁, ∀ y ∈ S_iso ψ₂, inner ℝ x y = 0 := by
    intro ψ₁ ψ₂ hne x hx y hy
    rcases hx with ⟨u, _, rfl⟩
    rcases hy with ⟨v, _, rfl⟩
    rw [hQ_self ψ₁, hQ_mul ψ₁ ψ₂, ite_eq_right_iff.mpr fun h => (hne h).elim, inner_zero_right]
  -- Trace computation on each block `W_cent s`
  have hS_dim_lb : ∀ ψ : H →* ℂˣ,
      2 * ∑ s : ι_blk, (b_blk s : ℝ) * blockCharWeight D.τ_blk φ_J t_i π γ ψ s ≤
        (Module.finrank ℝ (S_iso ψ) : ℝ) := by
    intro ψ
    let E_ps : ι_blk → Submodule ℝ W := fun s => E_plus ⊓ W_cent s
    let S_ps : ι_blk → Submodule ℝ W := fun s => (E_ps s).map (Q_op ψ)
    have hQ_pres_Wcent : ∀ (s : ι_blk) (w : W), w ∈ W_cent s → Q_op ψ w ∈ W_cent s := by
      intro s w hw
      rw [hQ_apply]
      refine (W_cent s).smul_mem _ ((W_cent s).sum_mem fun k _ => ?_)
      exact (W_cent s).add_mem ((W_cent s).smul_mem _ (hW_RU s (φ_J k) w hw))
        ((W_cent s).smul_mem _ (hW_Li s _ (hW_RU s (φ_J k) w hw)))
    have hQ_pres_Eps : ∀ (s : ι_blk) (w : W), w ∈ E_ps s → Q_op ψ w ∈ E_ps s :=
      fun s w ⟨he, hw⟩ => ⟨hQ_pres_Ep ψ w he, hQ_pres_Wcent s w hw⟩
    have hSps_le_S : ∀ s : ι_blk, S_ps s ≤ S_iso ψ := fun s =>
      Submodule.map_mono inf_le_left
    have hSps_le_Wcent : ∀ s : ι_blk, S_ps s ≤ W_cent s := fun s => by
      rintro _ ⟨w, ⟨_, hw⟩, rfl⟩; exact hQ_pres_Wcent s w hw
    have hSps_orth : ∀ s t : ι_blk, s ≠ t → ∀ x ∈ S_ps s, ∀ y ∈ S_ps t, inner ℝ x y = 0 :=
      fun s t hst x hx y hy => hW_orth s t hst x (hSps_le_Wcent s hx) y (hSps_le_Wcent t hy)
    -- Per-block trace formula: `finrank ℝ (S_ps s) = (1/2) * finrank ℝ (W_cent s) * blockCharWeight ... s`
    have hblk_tr : ∀ s : ι_blk,
        (Module.finrank ℝ (S_ps s) : ℝ) =
          (1 / 2 : ℝ) * (Module.finrank ℝ (W_cent s) : ℝ) *
            blockCharWeight D.τ_blk φ_J t_i π γ ψ s := by
      intro s
      -- Split `W_cent s = E_{+,s} ⊕ E_{-,s}` with `L_j : E_{+,s} ≃ₗ[ℝ] E_{-,s}`
      let P_s : W_cent s →ₗ[ℝ] W_cent s :=
        P_op.restrict (fun w hw => by
          change -(L_i (R_U (φ_J t_i) w)) ∈ W_cent s
          exact (W_cent s).neg_mem (hW_Li s _ (hW_RU s (φ_J t_i) w hw)))
      let Ep_sub : Submodule ℝ (W_cent s) := LinearMap.ker (P_s - LinearMap.id)
      let Em_sub : Submodule ℝ (W_cent s) := LinearMap.ker (P_s + LinearMap.id)
      have hPs_sq : ∀ x : W_cent s, P_s (P_s x) = x := fun x => Subtype.ext (hP_sq x.1)
      have hcompl_s : IsCompl Ep_sub Em_sub := by
        rw [isCompl_iff]
        constructor
        · rw [disjoint_iff, eq_bot_iff]
          intro x ⟨hp, hm⟩
          have hp' : P_s x = x := sub_eq_zero.mp hp
          have hm' : P_s x = -x := add_eq_zero_iff_eq_neg.mp hm
          have h2x : (2 : ℝ) • x = 0 := by rw [two_smul]; calc x + x = P_s x + x := by rw [hp']
            _ = -x + x := by rw [hm']
            _ = 0 := neg_add_cancel x
          have hx0 : x = 0 := (smul_eq_zero.mp h2x).resolve_left (by norm_num)
          simp [hx0]
        · rw [codisjoint_iff, eq_top_iff]
          intro x _
          let xp : W_cent s := (2⁻¹ : ℝ) • (x + P_s x)
          let xm : W_cent s := (2⁻¹ : ℝ) • (x - P_s x)
          have hxp : xp ∈ Ep_sub := by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
            simp only [xp, map_smul, map_add, hPs_sq, add_comm]
          have hxm : xm ∈ Em_sub := by
            rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
            simp only [xm, map_smul, map_sub, hPs_sq, ← smul_neg, neg_sub]
          have hsum : xp + xm = x := by
            simp only [xp, xm, ← smul_add]
            have h1 : (x + P_s x) + (x - P_s x) = (2 : ℝ) • x := by rw [two_smul]; abel
            rw [h1, smul_smul]; norm_num
          rw [← hsum]; exact Submodule.add_mem_sup hxp hxm
      have hLj_anti_Ps : ∀ x : W_cent s,
          P_s ⟨L_j x.1, hW_Lj s x.1 x.2⟩ = -⟨L_j (P_s x).1, hW_Lj s _ (P_s x).2⟩ := by
        intro x; apply Subtype.ext
        change -(L_i (R_U (φ_J t_i) (L_j x.1))) = -(L_j (-(L_i (R_U (φ_J t_i) x.1))))
        rw [map_neg, neg_neg, ← hLj_commR, hLij_anti]
      let eLj : Ep_sub ≃ₗ[ℝ] Em_sub :=
        { toFun := fun x => ⟨⟨L_j x.1.1, hW_Lj s x.1.1 x.1.2⟩, by
            rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
            have hx : P_s x.1 = x.1 := sub_eq_zero.mp x.2
            rw [hLj_anti_Ps, hx]⟩
          invFun := fun y => ⟨⟨-(L_j y.1.1), (W_cent s).neg_mem (hW_Lj s y.1.1 y.1.2)⟩, by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
            have h1 : (⟨-(L_j y.1.1), (W_cent s).neg_mem (hW_Lj s y.1.1 y.1.2)⟩ : W_cent s) =
                -⟨L_j y.1.1, hW_Lj s y.1.1 y.1.2⟩ := rfl
            have hy : P_s y.1 = -y.1 := add_eq_zero_iff_eq_neg.mp y.2
            rw [h1, map_neg, hLj_anti_Ps, hy]
            apply Subtype.ext; simp⟩
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp
          left_inv := fun x => by ext; simp [hLj_sq]
          right_inv := fun y => by ext; simp [hLj_sq] }
      -- For every `g : J`, `Tr_{Ep_sub}(R_U(φ_J g)) = (1/2) * finrank(W_cent s) * τ_blk s (φ_J g)`
      have hRg_tr : ∀ g : J,
          let A_g : W_cent s →ₗ[ℝ] W_cent s := ((R_U (φ_J g)).toLinearMap).restrict (fun w hw => hW_RU s (φ_J g) w hw)
          have hEp_g : ∀ x ∈ Ep_sub, A_g x ∈ Ep_sub := fun x hx => by
            have hx' : x.1 ∈ E_plus := by
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx ⊢
              exact congrArg Subtype.val hx
            have hRgx := hR_pres_Ep g x.1 hx'
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hRgx ⊢
            exact Subtype.ext hRgx
          LinearMap.trace ℝ Ep_sub (A_g.restrict hEp_g) =
            (1 / 2 : ℝ) * (Module.finrank ℝ (W_cent s) : ℝ) * D.τ_blk s (φ_J g) := by
        intro g
        let A_g : W_cent s →ₗ[ℝ] W_cent s :=
          ((R_U (φ_J g)).toLinearMap).restrict (fun w hw => hW_RU s (φ_J g) w hw)
        have hEp_g : ∀ x ∈ Ep_sub, A_g x ∈ Ep_sub := fun x hx => by
          have hx' : x.1 ∈ E_plus := by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx ⊢
            exact congrArg Subtype.val hx
          have hRgx := hR_pres_Ep g x.1 hx'
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hRgx ⊢
          exact Subtype.ext hRgx
        have hEm_g : ∀ x ∈ Em_sub, A_g x ∈ Em_sub := fun x hx => by
          rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg] at hx ⊢
          apply Subtype.ext
          change -(L_i (R_U (φ_J t_i) (R_U (φ_J g) x.1))) = -(R_U (φ_J g) x.1)
          rw [← hR_apply_mul, ← map_mul, ht_i_center g, map_mul, hR_apply_mul, hLi_commR, ← map_neg]
          have hval : -(L_i (R_U (φ_J t_i) x.1)) = -x.1 := congrArg Subtype.val hx
          rw [hval, map_neg]
        have hsum_tr := trace_eq_add_restrict_of_isCompl hcompl_s A_g hEp_g hEm_g
        have hconj_eq : eLj.conj (A_g.restrict hEp_g) = A_g.restrict hEm_g := by
          ext y
          change L_j (R_U (φ_J g) (-(L_j y.1.1))) = R_U (φ_J g) y.1.1
          rw [map_neg, map_neg, hLj_commR, hLj_sq, map_neg, neg_neg]
        have htr_eq : LinearMap.trace ℝ Em_sub (A_g.restrict hEm_g) =
            LinearMap.trace ℝ Ep_sub (A_g.restrict hEp_g) := by
          rw [← hconj_eq, LinearMap.trace_conj']
        have htot := hW_trace s (φ_J g)
        change LinearMap.trace ℝ (W_cent s) A_g = (Module.finrank ℝ (W_cent s) : ℝ) * D.τ_blk s (φ_J g) at htot
        linarith
      -- Identify `Ep_sub ≃ₗ[ℝ] E_ps s` and compute `Tr_{Ep_sub}(Q_ψ)`!
      let eEp : Ep_sub ≃ₗ[ℝ] E_ps s :=
        { toFun := fun x => ⟨x.1.1, ⟨by
            have hx : P_s x.1 = x.1 := sub_eq_zero.mp x.2
            show P_op x.1.1 - x.1.1 = 0
            exact sub_eq_zero.mpr (congrArg Subtype.val hx), x.1.2⟩⟩
          invFun := fun y => ⟨⟨y.1, y.2.2⟩, by
            have hy : P_op y.1 = y.1 := sub_eq_zero.mp y.2.1
            show P_s ⟨y.1, y.2.2⟩ - ⟨y.1, y.2.2⟩ = 0
            exact sub_eq_zero.mpr (Subtype.ext hy)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let Q_eps : E_ps s →ₗ[ℝ] E_ps s := (Q_op ψ).restrict (hQ_pres_Eps s)
      have hQ_eps_idem : Q_eps ∘ₗ Q_eps = Q_eps := by
        ext ⟨w, hw⟩; change Q_op ψ (Q_op ψ w) = Q_op ψ w
        rw [hQ_mul, ite_eq_left_iff.mpr fun h => (h rfl).elim]
      have hrange_eq : Module.finrank ℝ (S_ps s) = Module.finrank ℝ (LinearMap.range Q_eps) := by
        let φR : LinearMap.range Q_eps →ₗ[ℝ] S_ps s :=
          { toFun := fun y => ⟨y.1.1, by
              rcases y.2 with ⟨x, hx⟩
              exact ⟨x.1, x.2, congrArg Subtype.val hx⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hφR_bij : Function.Bijective φR := by
          constructor
          · intro a b hab
            exact Subtype.ext (Subtype.ext (by simpa [φR] using congrArg Subtype.val hab))
          · rintro ⟨z, ⟨w, hw, hzw⟩⟩
            exact ⟨⟨⟨z, hzw ▸ hQ_pres_Eps s w hw⟩, ⟨⟨w, hw⟩, Subtype.ext hzw⟩⟩, rfl⟩
        exact (LinearEquiv.ofBijective φR hφR_bij).finrank_eq.symm
      rw [hrange_eq, ← sec4_idempotent_trace_eq_finrank_range Q_eps hQ_eps_idem]
      -- Pull `Q_eps` back to `Ep_sub` via `eEp` and expand as a linear combination of `A_g.restrict hEp_g`!
      let Q_ep : Ep_sub →ₗ[ℝ] Ep_sub := eEp.symm.conj Q_eps
      have htr_Qep : LinearMap.trace ℝ Ep_sub Q_ep = LinearMap.trace ℝ (E_ps s) Q_eps :=
        LinearMap.trace_conj' Q_eps eEp.symm
      rw [← htr_Qep]
      let R_ep : J → (Ep_sub →ₗ[ℝ] Ep_sub) := fun g =>
        (((R_U (φ_J g)).toLinearMap).restrict (fun w hw => hW_RU s (φ_J g) w hw)).restrict
          (fun x hx => by
            have hx' : x.1 ∈ E_plus := by
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx ⊢
              exact congrArg Subtype.val hx
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
            exact Subtype.ext (sub_eq_zero.mp (hR_pres_Ep g x.1 hx')))
      let R_sum : Ep_sub →ₗ[ℝ] Ep_sub :=
        ((Fintype.card J : ℝ)⁻¹) • ∑ k : J,
          ((((η ψ k : ℂ)⁻¹).re • R_ep k) + (((η ψ k : ℂ)⁻¹).im • R_ep (k * t_i)))
      have hQep_expand : Q_ep = R_sum := by
        apply LinearMap.ext; intro x
        apply Subtype.ext; apply Subtype.ext
        have hx_Ep : x.1.1 ∈ E_plus := by
          have hx : P_s x.1 = x.1 := sub_eq_zero.mp x.2
          show P_op x.1.1 - x.1.1 = 0
          exact sub_eq_zero.mpr (congrArg Subtype.val hx)
        have hx_Li : L_i x.1.1 = R_U (φ_J t_i) x.1.1 := ((hP_mem_plus x.1.1).mp hx_Ep).symm
        have hLHS_val : (((Q_ep x : Ep_sub) : W_cent s) : W) = Q_op ψ x.1.1 := rfl
        have hRHS_val :
            (((R_sum x : Ep_sub) : W_cent s) : W) =
            ((Fintype.card J : ℝ)⁻¹) • ∑ k : J,
              ((((η ψ k : ℂ)⁻¹).re • R_U (φ_J k) x.1.1) +
               (((η ψ k : ℂ)⁻¹).im • R_U (φ_J (k * t_i)) x.1.1)) := by
          simp only [R_sum, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply,
            SetLike.val_smul, AddSubmonoidClass.coe_finsetSum]
          rfl
        rw [hLHS_val, hRHS_val, hQ_apply]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        simp only [cSmulOfIsom]
        congr 2
        rw [hLi_commR, hx_Li, ← hR_apply_mul, ← map_mul, ht_i_center k]
      rw [hQep_expand]
      dsimp only [R_sum]
      rw [map_smul, map_sum, smul_eq_mul]
      simp_rw [map_add, map_smul, smul_eq_mul]
      have hRep_tr : ∀ g : J,
          LinearMap.trace ℝ Ep_sub (R_ep g) =
            (1 / 2 : ℝ) * (Module.finrank ℝ (W_cent s) : ℝ) * D.τ_blk s (φ_J g) :=
        fun g => hRg_tr g
      simp_rw [hRep_tr]
      unfold blockCharWeight
      have hfactor :
          ∑ k : J,
            ((((η ψ k : ℂ)⁻¹).re * ((1 / 2 : ℝ) * (Module.finrank ℝ (W_cent s) : ℝ) * D.τ_blk s (φ_J k))) +
             (((η ψ k : ℂ)⁻¹).im * ((1 / 2 : ℝ) * (Module.finrank ℝ (W_cent s) : ℝ) * D.τ_blk s (φ_J (k * t_i))))) =
          ((1 / 2 : ℝ) * (Module.finrank ℝ (W_cent s) : ℝ)) *
            ∑ k : J,
              ((((γ k : ℂ) * (ψ (π k) : ℂ))⁻¹).re * D.τ_blk s (φ_J k) +
               (((γ k : ℂ) * (ψ (π k) : ℂ))⁻¹).im * D.τ_blk s (φ_J (k * t_i))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hηk : (η ψ k : ℂ) = (γ k : ℂ) * (ψ (π k) : ℂ) := by simp [η]
        rw [hηk]; ring
      rw [hfactor]; ring
    -- Deduce `2 * b_blk s * weight ≤ finrank ℝ (S_ps s)` and sum over pairwise orthogonal `S_ps s`!
    have hblk_lb : ∀ s : ι_blk,
        2 * ((b_blk s : ℝ) * blockCharWeight D.τ_blk φ_J t_i π γ ψ s) ≤
          (Module.finrank ℝ (S_ps s) : ℝ) := by
      intro s
      rw [hblk_tr s]
      have hdim_s : (4 * b_blk s : ℝ) ≤ (Module.finrank ℝ (W_cent s) : ℝ) := by
        exact_mod_cast hW_dim s
      rcases Nat.eq_zero_or_pos (Module.finrank ℝ (W_cent s)) with h0 | hpos
      · have hb0 : b_blk s = 0 := by have := hW_dim s; omega
        simp [hb0, h0]
      · have hdim_pos : (0 : ℝ) < (Module.finrank ℝ (W_cent s) : ℝ) := by exact_mod_cast hpos
        have hw_nn : 0 ≤ blockCharWeight D.τ_blk φ_J t_i π γ ψ s := by
          have hnn : (0 : ℝ) ≤ (Module.finrank ℝ (S_ps s) : ℝ) := Nat.cast_nonneg _
          rw [hblk_tr s] at hnn
          nlinarith
        nlinarith
    have hsum_le : ∑ s : ι_blk, (Module.finrank ℝ (S_ps s) : ℝ) ≤ (Module.finrank ℝ (S_iso ψ) : ℝ) := by
      exact_mod_cast sum_finrank_le_of_pairwise_orth S_ps (S_iso ψ) hSps_le_S hSps_orth
    calc 2 * ∑ s : ι_blk, (b_blk s : ℝ) * blockCharWeight D.τ_blk φ_J t_i π γ ψ s
        = ∑ s : ι_blk, 2 * ((b_blk s : ℝ) * blockCharWeight D.τ_blk φ_J t_i π γ ψ s) :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ s : ι_blk, (Module.finrank ℝ (S_ps s) : ℝ) :=
            Finset.sum_le_sum fun s _ => hblk_lb s
      _ ≤ (Module.finrank ℝ (S_iso ψ) : ℝ) := hsum_le
  exact ⟨S_iso, hS_le_Ep, hS_Li, hS_eig, hS_orth, hS_dim_lb⟩

/-- **End-to-End Nonreal Section 4.3–4.5 Direction Extraction (`step4eB_direction_extraction_nonreal`):**
From `OutsideSec4BlockData` alone (ZERO `hblock_realization` black box!), constructs the joint
radical quotient `W`, extracts `r` `ℂ`-orthonormal directions `ξ : Fin r → W` and twists
`χ_i : Fin r → (H →* ℂˣ)` (`χ_i i ∈ {χ, χ⁻¹}`) on `E_+`, and proves BOTH halves of `Eq. (4.6)`! -/
theorem step4eB_direction_extraction_nonreal
    {U J H ι_blk : Type} [Group U] [Fintype U] [Group J] [Fintype J] [Group H] [Fintype H]
    [Fintype ι_blk]
    {T : Subgroup U} [T.Normal] {lam : T →* ℂˣ} {t_T t_neg1 : T} {c_U : U}
    {φ_J : J →* U} {t_i : J} {b_blk : ι_blk → ℕ}
    (D : OutsideSec4BlockData T lam t_T c_U φ_J t_i b_blk)
    (hlam_t : (lam t_T : ℂ) = Complex.I)
    (hlam_neg1 : (lam t_neg1 : ℂ) = -1)
    (hconj : c_U * (t_T : U) * c_U⁻¹ = ((t_T⁻¹ : T) : U))
    (hc2 : c_U * c_U = (t_neg1 : U))
    (π : J →* H) (hπ_surj : Function.Surjective π) (γ : J →* ℂˣ)
    (ht_i_center : ∀ k : J, k * t_i = t_i * k)
    (χ : H →* ℂˣ) (hnonreal : χ ≠ χ⁻¹) (r : ℕ)
    (hsum : ∑ s : ι_blk, (b_blk s : ℝ) *
      (blockCharWeight D.τ_blk φ_J t_i π γ χ s +
       blockCharWeight D.τ_blk φ_J t_i π γ χ⁻¹ s) = (r : ℝ)) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (_ : FiniteDimensional ℝ W)
      (L_i : W →ₗᵢ[ℝ] W) (R_U : U → (W ≃ₗᵢ[ℝ] W))
      (ξ : Fin r → W) (χ_i : Fin r → (H →* ℂˣ)),
      (∀ w, L_i (L_i w) = -w) ∧
      (∀ i, χ_i i = χ ∨ χ_i i = χ⁻¹) ∧
      (∀ i, R_U (φ_J t_i) (ξ i) = L_i (ξ i)) ∧
      let ζ : Fin r × H → W := fun p => cSmulOfIsom L_i ((χ_i p.1 p.2 : ℂ)⁻¹) (ξ p.1)
      (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ →
        R_U (φ_J k) (ξ i) = cSmulOfIsom L_i (γ k : ℂ) (ζ (i, a))) ∧
      (∀ (i j : Fin r) (a b : H),
        inner ℝ (ζ (i, a)) (ζ (j, b)) = if i = j then (χ (a⁻¹ * b) : ℂ).re else 0) := by
  obtain ⟨W, _, _, _, R_U, L_i, L_j, W_cent, hW_RU, hR1, hRmul, hLi_sq, hLj_sq, hLij_anti, hI_sq,
    hLi_commR, hLj_commR, hW_orth, hW_Li, hW_Lj, hW_dim, hW_trace⟩ :=
    step4eB_joint_quotient_blocks D hlam_t hlam_neg1 hconj hc2
  obtain ⟨S_iso, hS_le_Ep, hS_Li, hS_eig, hS_orth, hS_dim_lb⟩ :=
    step4eB_char_isotypic_projection D R_U L_i L_j W_cent hW_RU hR1 hRmul hLi_sq hLj_sq hLij_anti
      hI_sq hLi_commR hLj_commR hW_orth hW_Li hW_Lj hW_dim hW_trace π hπ_surj γ ht_i_center
  obtain ⟨d₁, b₁, hd₁, hb₁⟩ := complex_orthonormal_basis_of_Li_inv L_i hLi_sq (S_iso χ) (hS_Li χ)
  obtain ⟨d₂, b₂, hd₂, hb₂⟩ := complex_orthonormal_basis_of_Li_inv L_i hLi_sq (S_iso χ⁻¹) (hS_Li χ⁻¹)
  have h1 := hS_dim_lb χ
  have h2 := hS_dim_lb χ⁻¹
  have hr_le : r ≤ d₁ + d₂ := by
    have hsplit :
        ∑ s : ι_blk, (b_blk s : ℝ) *
            (blockCharWeight D.τ_blk φ_J t_i π γ χ s +
             blockCharWeight D.τ_blk φ_J t_i π γ χ⁻¹ s) =
          (∑ s : ι_blk, (b_blk s : ℝ) * blockCharWeight D.τ_blk φ_J t_i π γ χ s) +
          (∑ s : ι_blk, (b_blk s : ℝ) * blockCharWeight D.τ_blk φ_J t_i π γ χ⁻¹ s) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hd1_r : (2 * d₁ : ℝ) = (Module.finrank ℝ (S_iso χ) : ℝ) := by exact_mod_cast hd₁
    have hd2_r : (2 * d₂ : ℝ) = (Module.finrank ℝ (S_iso χ⁻¹) : ℝ) := by exact_mod_cast hd₂
    have hreal : (r : ℝ) ≤ (d₁ : ℝ) + (d₂ : ℝ) := by linarith
    exact_mod_cast hreal
  let ξ : Fin r → W := fun i =>
    if hi : i.val < d₁ then (b₁ ⟨i.val, hi⟩ : W) else (b₂ ⟨i.val - d₁, by omega⟩ : W)
  let χ_i : Fin r → (H →* ℂˣ) := fun i =>
    if i.val < d₁ then χ else χ⁻¹
  have hξ_mem : ∀ i : Fin r, ξ i ∈ S_iso (χ_i i) := by
    intro i; dsimp only [ξ, χ_i]
    split_ifs with hi
    · exact (b₁ ⟨i.val, hi⟩).2
    · exact (b₂ ⟨i.val - d₁, by omega⟩).2
  have hpos_ξ : ∀ i : Fin r, R_U (φ_J t_i) (ξ i) = L_i (ξ i) := by
    intro i
    have hEp := hS_le_Ep (χ_i i) (hξ_mem i)
    have hneg : -(L_i (R_U (φ_J t_i) (ξ i))) = ξ i := by
      simpa [LinearMap.mem_ker, sub_eq_zero] using hEp
    have h2 := congrArg L_i hneg
    rw [map_neg, hLi_sq, neg_neg] at h2; exact h2
  have hχi : ∀ i, χ_i i = χ ∨ χ_i i = χ⁻¹ := fun i => by
    dsimp only [χ_i]; split_ifs <;> simp
  have hReq : ∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ →
      R_U (φ_J k) (ξ i) =
        cSmulOfIsom L_i (γ k : ℂ) (cSmulOfIsom L_i ((χ_i i a : ℂ)⁻¹) (ξ i)) := by
    intro i k a hπ
    rw [hS_eig (χ_i i) (ξ i) (hξ_mem i) k, hπ, map_inv, Units.val_inv_eq_inv_val,
      cSmul_mul_4b L_i hLi_sq]
  have horth_cSmul : ∀ (u v : W), u ∈ S_iso χ → v ∈ S_iso χ⁻¹ → ∀ z₁ z₂ : ℂ,
      inner ℝ (cSmulOfIsom L_i z₁ u) (cSmulOfIsom L_i z₂ v) = 0 := by
    intro u v hu hv z₁ z₂
    have hu' : cSmulOfIsom L_i z₁ u ∈ S_iso χ :=
      (S_iso χ).add_mem ((S_iso χ).smul_mem _ hu) ((S_iso χ).smul_mem _ (hS_Li χ u hu))
    have hv' : cSmulOfIsom L_i z₂ v ∈ S_iso χ⁻¹ :=
      (S_iso χ⁻¹).add_mem ((S_iso χ⁻¹).smul_mem _ hv) ((S_iso χ⁻¹).smul_mem _ (hS_Li χ⁻¹ v hv))
    exact hS_orth χ χ⁻¹ hnonreal _ hu' _ hv'
  have hgram : ∀ (i j : Fin r) (a b : H),
      inner ℝ (cSmulOfIsom L_i ((χ_i i a : ℂ)⁻¹) (ξ i))
        (cSmulOfIsom L_i ((χ_i j b : ℂ)⁻¹) (ξ j)) =
        if i = j then (χ (a⁻¹ * b) : ℂ).re else 0 := by
    intro i j a b
    dsimp only [ξ, χ_i]
    by_cases hi : i.val < d₁ <;> by_cases hj : j.val < d₁
    · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
      rw [hb₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hstar : star ((χ b : ℂ)⁻¹) = (χ b : ℂ) := by
          rw [← star_char_eq_inv_4b χ b, star_star]
        rw [hstar, ← Units.val_inv_eq_inv_val, ← map_inv, ← Units.val_mul, ← map_mul]
      · have hne : (⟨i.val, hi⟩ : Fin d₁) ≠ ⟨j.val, hj⟩ := fun h => by
          have hv : i.val = j.val := congrArg (fun x : Fin d₁ => x.val) h
          exact hij (Fin.ext hv)
        simp [hij, hne]
    · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [ite_eq_right_iff.mpr fun h => (hij h).elim]
      exact horth_cSmul _ _ (b₁ ⟨i.val, hi⟩).2 (b₂ ⟨j.val - d₁, by omega⟩).2 _ _
    · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [ite_eq_right_iff.mpr fun h => (hij h).elim, real_inner_comm]
      exact horth_cSmul _ _ (b₁ ⟨j.val, hj⟩).2 (b₂ ⟨i.val - d₁, by omega⟩).2 _ _
    · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
      rw [hb₂ ⟨i.val - d₁, by omega⟩ ⟨j.val - d₁, by omega⟩]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hstar : star ((χ⁻¹ b : ℂ)⁻¹) = (χ⁻¹ b : ℂ) := by
          rw [← star_char_eq_inv_4b χ⁻¹ b, star_star]
        rw [hstar, ← Units.val_inv_eq_inv_val, ← map_inv, ← Units.val_mul, ← map_mul,
          MonoidHom.inv_apply, Units.val_inv_eq_inv_val, ← star_char_eq_inv_4b χ _,
          Complex.star_def, Complex.conj_re]
      · have hne : (⟨i.val - d₁, by omega⟩ : Fin d₂) ≠ ⟨j.val - d₁, by omega⟩ := fun h => by
          have hv : i.val - d₁ = j.val - d₁ := congrArg Fin.val h
          exact hij (Fin.ext (by omega))
        simp [hij, hne]
  exact ⟨W, inferInstance, inferInstance, inferInstance, L_i, R_U, ξ, χ_i,
    hLi_sq, hχi, hpos_ξ, hReq, hgram⟩

/-- **End-to-End Real-Character Section 4.3–4.5 Direction Extraction (`step4eB_direction_extraction_real`):**
From `OutsideSec4BlockData` alone (ZERO `hblock_realization` black box!), constructs the joint
radical quotient `W`, extracts `r` real-orthonormal directions `ζ : Fin r → W` on `E_+`, and
proves BOTH halves of `Eq. (4.6)`! -/
theorem step4eB_direction_extraction_real
    {U J H ι_blk : Type} [Group U] [Fintype U] [Group J] [Fintype J] [Group H] [Fintype H]
    [Fintype ι_blk]
    {T : Subgroup U} [T.Normal] {lam : T →* ℂˣ} {t_T t_neg1 : T} {c_U : U}
    {φ_J : J →* U} {t_i : J} {b_blk : ι_blk → ℕ}
    (D : OutsideSec4BlockData T lam t_T c_U φ_J t_i b_blk)
    (hlam_t : (lam t_T : ℂ) = Complex.I)
    (hlam_neg1 : (lam t_neg1 : ℂ) = -1)
    (hconj : c_U * (t_T : U) * c_U⁻¹ = ((t_T⁻¹ : T) : U))
    (hc2 : c_U * c_U = (t_neg1 : U))
    (π : J →* H) (hπ_surj : Function.Surjective π) (γ : J →* ℂˣ)
    (ht_i_center : ∀ k : J, k * t_i = t_i * k)
    (χ : H →* ℂˣ) (_hreal : ∀ a : H, (χ a : ℂ) = 1 ∨ (χ a : ℂ) = -1) (r : ℕ)
    (hsum : ∑ s : ι_blk, (b_blk s : ℝ) *
      blockCharWeight D.τ_blk φ_J t_i π γ χ s = (1 / 2 : ℝ) * (r : ℝ)) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (_ : FiniteDimensional ℝ W)
      (L_i : W →ₗᵢ[ℝ] W) (R_U : U → (W ≃ₗᵢ[ℝ] W)) (ζ : Fin r → W),
      (∀ w, L_i (L_i w) = -w) ∧
      (∀ i, R_U (φ_J t_i) (ζ i) = L_i (ζ i)) ∧
      (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ →
        R_U (φ_J k) (ζ i) = cSmulOfIsom L_i (γ k : ℂ) (cSmulOfIsom L_i ((χ a : ℂ)⁻¹) (ζ i))) ∧
      (∀ i j : Fin r, inner ℝ (ζ i) (ζ j) = if i = j then 1 else 0) := by
  obtain ⟨W, _, _, _, R_U, L_i, L_j, W_cent, hW_RU, hR1, hRmul, hLi_sq, hLj_sq, hLij_anti, hI_sq,
    hLi_commR, hLj_commR, hW_orth, hW_Li, hW_Lj, hW_dim, hW_trace⟩ :=
    step4eB_joint_quotient_blocks D hlam_t hlam_neg1 hconj hc2
  obtain ⟨S_iso, hS_le_Ep, _, hS_eig, _, hS_dim_lb⟩ :=
    step4eB_char_isotypic_projection D R_U L_i L_j W_cent hW_RU hR1 hRmul hLi_sq hLj_sq hLij_anti
      hI_sq hLi_commR hLj_commR hW_orth hW_Li hW_Lj hW_dim hW_trace π hπ_surj γ ht_i_center
  have hr_le : r ≤ Module.finrank ℝ (S_iso χ) := by
    have h1 := hS_dim_lb χ
    rw [hsum] at h1
    have hreal_le : (r : ℝ) ≤ (Module.finrank ℝ (S_iso χ) : ℝ) := by linarith
    exact_mod_cast hreal_le
  let bR := stdOrthonormalBasis ℝ (S_iso χ)
  let ζ : Fin r → W := fun i => (bR (Fin.castLE hr_le i) : W)
  have hζ_mem : ∀ i : Fin r, ζ i ∈ S_iso χ := fun i => (bR (Fin.castLE hr_le i)).2
  have hpos_ζ : ∀ i : Fin r, R_U (φ_J t_i) (ζ i) = L_i (ζ i) := by
    intro i
    have hEp := hS_le_Ep χ (hζ_mem i)
    have hneg : -(L_i (R_U (φ_J t_i) (ζ i))) = ζ i := by
      simpa [LinearMap.mem_ker, sub_eq_zero] using hEp
    have h2 := congrArg L_i hneg
    rw [map_neg, hLi_sq, neg_neg] at h2; exact h2
  have hReq : ∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ →
      R_U (φ_J k) (ζ i) = cSmulOfIsom L_i (γ k : ℂ) (cSmulOfIsom L_i ((χ a : ℂ)⁻¹) (ζ i)) := by
    intro i k a hπ
    rw [hS_eig χ (ζ i) (hζ_mem i) k, hπ, map_inv, Units.val_inv_eq_inv_val,
      cSmul_mul_4b L_i hLi_sq]
  have hgram : ∀ i j : Fin r, inner ℝ (ζ i) (ζ j) = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp bR.orthonormal (Fin.castLE hr_le i) (Fin.castLE hr_le j)
    simpa [ζ, Fin.castLE_inj] using h
  exact ⟨W, inferInstance, inferInstance, inferInstance, L_i, R_U, ζ,
    hLi_sq, hpos_ζ, hReq, hgram⟩

end BSDArtinCMRM.Inputs
