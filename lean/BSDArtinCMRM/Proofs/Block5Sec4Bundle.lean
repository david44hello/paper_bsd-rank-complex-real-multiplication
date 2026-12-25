-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.Blocks345Defs
public import BSDArtinCMRM.Defs.BlockEnergyDefs
public import BSDArtinCMRM.Proofs.RealBlockEnergyB
public import BSDArtinCMRM.Proofs.RealBlockEnergyC
public import BSDArtinCMRM.Proofs.DirectionsDescent
public import BSDArtinCMRM.Proofs.DirectionExtraction
public import BSDArtinCMRM.Proofs.Prop64GeometryWiring
public import BSDArtinCMRM.Proofs.Block5Sec45AlgebraSteps
public import BSDArtinCMRM.Proofs.Block5Sec45DeepDeductions
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Matrix Classical

/-! ### Block 5 Part 1 (`Block5Sec4Bundle.lean`): Section 4 Compressed-Trace, Quaternion Block, & Derived Projection-Trace Count (`TeX 1835–2858`)

Connects the proved Section 4 engines AND Step `4b` (`sec4_block_dim_ge_four_b_of_iso`,
`sec4_orth_proj_finset_sum_trace_eq_finrank_sum`, `sec4_idempotent_trace_eq_finrank_range`)
directly into `Prop64GeometricBundle` so `(W, R, L_i, L_j, I_op, hdim, hsummand, hdim_sum)` /
`hdim_W₁` are ALL **DERIVED** rather than assumed raw:
1. **`sec4_isometries_of_quaternion_star_action`:** constructs anticommuting skew linear isometries
   `L_i, L_j : W →ₗᵢ[ℝ] W` from `sec4_block_quaternion_star_inclusion`.
2. **`sec4_hdim_sum_of_block_trace_count`** & **`sec4_hdim_real_of_block_trace_count`:** proves
   `4 * r ≤ finrank ℝ W₁ + finrank ℝ W₂` / `2 * r ≤ finrank ℝ W₁` from normalized `0 ≤ τe s ≤ 1`.
3. **`sec4_radical_quotient_direction_extraction_nonreal`** & **`_real`:**
   - Constructs `(W, V_S, e₀, R_U)` from `M` via `lem_compressed_trace_radical_quotient`,
   - Defines `I_op := (R_U (φ_J t_i)).toLinearIsometry`,
   - Constructs `(L_i, L_j)` via `sec4_isometries_of_quaternion_star_action`,
   - **PROVES** `4 * b_blk s ≤ finrank ℝ (range (P_blk s))` from `e_blk s : ℝ^{4 b_s} ≃ₗᵢ V_blk s`
     via `sec4_block_dim_ge_four_b_of_iso` (eliminating raw `hdim`!),
   - **PROVES** `∑ s, finrank ℝ (range (P_blk s)) = finrank ℝ W₁ + finrank ℝ W₂` (and `finrank ℝ W₁`
     real) via `sec4_orth_proj_finset_sum_trace_eq_finrank_sum` / `sec4_idempotent_trace_eq_finrank_range`
     (eliminating raw `hsummand`!),
   - Extracts `(ξ, χ_i, ζ)` on `E_+ = {u | I_op u = L_i u}` proving right-action equivariance and
     exact Gram law `Eq. (4.6)`!
-/

/-! ### Part 1: Constructing Linear Isometries `L_i, L_j` from `sec4_block_quaternion_star_inclusion` -/

private noncomputable def linearIsometryOfUnitaryCLM
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : W →L[ℝ] W) (hunit : star A * A = 1) : W →ₗᵢ[ℝ] W where
  toLinearMap := A.toLinearMap
  norm_map' := fun x => by
    have hinner : inner ℝ (A x) (A x) = inner ℝ x x := by
      calc inner ℝ (A x) (A x)
          = inner ℝ ((ContinuousLinearMap.adjoint A) (A x)) x :=
              (ContinuousLinearMap.adjoint_inner_left A x (A x)).symm
        _ = inner ℝ (((star A * A) : W →L[ℝ] W) x) x := rfl
        _ = inner ℝ ((1 : W →L[ℝ] W) x) x := by rw [hunit]
        _ = inner ℝ x x := rfl
    have hsq : ‖A x‖ ^ 2 = ‖x‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using hinner
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg x))
      (le_of_sq_le_sq hsq.ge (norm_nonneg (A x)))

/-- **Constructing Anticommuting Skew Isometries `L_i, L_j` (`TeX 2076–2088`).** -/
theorem sec4_isometries_of_quaternion_star_action
    {U W : Type*} [Group U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (T : Subgroup U) (T_S : U →* (W →L[ℝ] W)ˣ)
    (hT_unitary : ∀ u : U, star ((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) =
      ((T_S u⁻¹ : (W →L[ℝ] W)ˣ) : W →L[ℝ] W))
    (lam : T →* ℂˣ) (t : T) (hlam_t : (lam t : ℂ) = Complex.I)
    (hT_weight : ∀ t' : T,
      ((T_S (t' : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) =
        (lam t' : ℂ).re • (1 : W →L[ℝ] W) +
        (lam t' : ℂ).im • ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W))
    (c : U) (hconj : c * (t : U) * c⁻¹ = ((t⁻¹ : T) : U))
    (hc2_mem : c * c ∈ T) (hlam_c2 : (lam ⟨c * c, hc2_mem⟩ : ℂ) = -1) :
    ∃ (L_i L_j : W →ₗᵢ[ℝ] W) (ι : Quaternion ℝ →ₐ[ℝ] (W →L[ℝ] W)),
      (∀ w, L_i w = ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) w) ∧
      (∀ w, L_j w = ((T_S c : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) w) ∧
      (∀ w, L_i (L_i w) = -w) ∧
      (∀ w, L_j (L_j w) = -w) ∧
      (∀ w, L_j (L_i w) = -(L_i (L_j w))) ∧
      (∀ t' : T, ((T_S (t' : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) =
        ι ⟨(lam t' : ℂ).re, (lam t' : ℂ).im, 0, 0⟩) := by
  obtain ⟨ι, hι_i, hι_j, _, hι_t', _⟩ :=
    sec4_block_quaternion_star_inclusion T T_S hT_unitary lam t hlam_t hT_weight c hconj hc2_mem hlam_c2
  have hunit_u : ∀ u : U,
      star ((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) * ((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) = 1 :=
    fun u => by
      rw [hT_unitary u, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  let L_i : W →ₗᵢ[ℝ] W := linearIsometryOfUnitaryCLM ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) (hunit_u t)
  let L_j : W →ₗᵢ[ℝ] W := linearIsometryOfUnitaryCLM ((T_S c : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) (hunit_u c)
  have hI_sq : ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) * ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) = -1 := by
    rw [← hι_i, ← map_mul]
    have hq : (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * ⟨0, 1, 0, 0⟩ = -1 := by ext <;> simp
    rw [hq, map_neg, map_one]
  have hJ_sq : ((T_S c : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) * ((T_S c : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) = -1 := by
    rw [← hι_j, ← map_mul]
    have hq : (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨0, 0, 1, 0⟩ = -1 := by ext <;> simp
    rw [hq, map_neg, map_one]
  have hJI : ((T_S c : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) * ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) =
      -(((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) * ((T_S c : (W →L[ℝ] W)ˣ) : W →L[ℝ] W)) := by
    rw [← hι_i, ← hι_j, ← map_mul, ← map_mul, ← map_neg]
    congr 1; ext <;> simp
  refine ⟨L_i, L_j, ι, fun _ => rfl, fun _ => rfl, fun w => ?_, fun w => ?_, fun w => ?_, hι_t'⟩
  · change (((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) * ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W)) w = -w
    rw [hI_sq]; rfl
  · change (((T_S c : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) * ((T_S c : (W →L[ℝ] W)ˣ) : W →L[ℝ] W)) w = -w
    rw [hJ_sq]; rfl
  · change (((T_S c : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) * ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W)) w =
      -((((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) * ((T_S c : (W →L[ℝ] W)ˣ) : W →L[ℝ] W)) w)
    rw [hJI]; rfl

/-! ### Part 2: Deriving `hdim_sum` & `hdim_W₁` from Normalized-State Compressed-Trace Counts (`TeX 2816–2830`) -/

/-- **Nonreal Block-Dimension Count (`sec4_hdim_sum_of_block_trace_count`, `TeX 2816–2830`).** -/
theorem sec4_hdim_sum_of_block_trace_count
    {W ι_blk : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [Fintype ι_blk] (W₁ W₂ : Submodule ℝ W)
    (dimW b τe : ι_blk → ℝ) (r : ℕ)
    (hdim_nn : ∀ s, 0 ≤ dimW s)
    (hdim : ∀ s, 4 * b s ≤ dimW s)
    (hτ : ∀ s, 0 ≤ τe s ∧ τe s ≤ 1)
    (hsum : ∑ s, b s * τe s = (r : ℝ))
    (hsummand : ∑ s, dimW s ≤ (Module.finrank ℝ W₁ : ℝ) + (Module.finrank ℝ W₂ : ℝ)) :
    4 * r ≤ Module.finrank ℝ W₁ + Module.finrank ℝ W₂ := by
  have h1 : 4 * ∑ s, b s * τe s ≤ ∑ s, dimW s * τe s :=
    sec4_block_dim_lower_bound dimW b τe (fun s => (hτ s).1) hdim
  have h2 : ∑ s, dimW s * τe s ≤ ∑ s, dimW s :=
    Finset.sum_le_sum fun s _ => by
      have := mul_le_mul_of_nonneg_left (hτ s).2 (hdim_nn s)
      linarith
  have hreal : (4 * (r : ℝ)) ≤ (Module.finrank ℝ W₁ : ℝ) + (Module.finrank ℝ W₂ : ℝ) := by linarith
  exact_mod_cast hreal

/-- **Real-Character Block-Dimension Count (`sec4_hdim_real_of_block_trace_count`, `TeX 2816–2830`).** -/
theorem sec4_hdim_real_of_block_trace_count
    {W ι_blk : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [Fintype ι_blk] (W₁ : Submodule ℝ W)
    (dimW b τe : ι_blk → ℝ) (r : ℕ)
    (hdim_nn : ∀ s, 0 ≤ dimW s)
    (hdim : ∀ s, 4 * b s ≤ dimW s)
    (hτ : ∀ s, 0 ≤ τe s ∧ τe s ≤ 1)
    (hsum : ∑ s, b s * τe s = (1 / 2 : ℝ) * (r : ℝ))
    (hsummand : ∑ s, dimW s ≤ (Module.finrank ℝ W₁ : ℝ)) :
    2 * r ≤ Module.finrank ℝ W₁ := by
  have h1 : 4 * ∑ s, b s * τe s ≤ ∑ s, dimW s * τe s :=
    sec4_block_dim_lower_bound dimW b τe (fun s => (hτ s).1) hdim
  have h2 : ∑ s, dimW s * τe s ≤ ∑ s, dimW s :=
    Finset.sum_le_sum fun s _ => by
      have := mul_le_mul_of_nonneg_left (hτ s).2 (hdim_nn s)
      linarith
  have hreal : (2 * (r : ℝ)) ≤ (Module.finrank ℝ W₁ : ℝ) := by linarith
  exact_mod_cast hreal

/-! ### Part 3: End-to-End Section 4 Chain (`Gram Kernel M` → `(W, R, L_i, L_j, I_op, hdim_sum)` → `Eq. (4.6)`) -/

/-- **End-to-End Nonreal Section 4 Derivation (`sec4_radical_quotient_direction_extraction_nonreal`):**
Causally wires `sec4_lemma42_conj_and_sign_of_faithful_coord` (`4e-A`, deriving `hconj, hc2_mem, hlam_c2`!),
`lem_compressed_trace_radical_quotient`, `sec4_isometries_of_quaternion_star_action`,
`sec4_construct_orth_proj_sum_of_subspaces` (`4e-B`, constructing `P_blk, P₁, P₂` directly from
pairwise-orthogonal subspaces `V_blk s`!), `sec4_hdim_sum_of_block_trace_count`, and
`sec4_separate_summand_direction_extraction` strictly on `E_+ = {u | I_op u = L_i u}`! -/
theorem sec4_radical_quotient_direction_extraction_nonreal
    {U G_fin H J ι_blk : Type} [Group U] [Fintype U] [Group G_fin] [Group H] [Fintype H]
    [Group J] [Fintype ι_blk]
    {d_blk : ℕ} (M : U → U → Matrix (Fin d_blk) (Fin d_blk) ℝ)
    (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (hM_psd : ∀ f : U → (Fin d_blk → ℝ), 0 ≤ blockGramForm M f f)
    (hM_trans : ∀ u v g : U, M (u * g) (v * g) = M u v)
    (hM_one : M 1 1 = 1)
    (T : Subgroup U) (lam : T →* ℂˣ) (t t_neg1 : T)
    (hlam_t : (lam t : ℂ) = Complex.I) (hlam_neg1 : (lam t_neg1 : ℂ) = -1)
    (c : U)
    (coord : U →* (ι_blk → (Quaternion ℝ)ˣ) × G_fin)
    (hcoord_inj : Function.Injective coord)
    (hcoord_T_fin : ∀ t' : T, (coord (t' : U)).2 = 1)
    (hcoord_T_blk : ∀ (t' : T) (k : ι_blk),
      (((coord (t' : U)).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
        ⟨(lam t' : ℂ).re, (lam t' : ℂ).im, 0, 0⟩)
    (hcoord_c_fin : (coord c).2 * (coord c).2 = 1)
    (hcoord_c_blk : ∀ k : ι_blk,
      ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
        (((coord c).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
          (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨a, b, 0, 0⟩)
    (φ_J : J → U) (t_i : J) (π : J →* H) (γ : J →* ℂˣ) (χ : H →* ℂˣ)
    (b_blk : ι_blk → ℕ) (τe : ι_blk → ℝ) (r : ℕ)
    (hτ : ∀ s, 0 ≤ τe s ∧ τe s ≤ 1)
    (hsum : ∑ s, (b_blk s : ℝ) * τe s = (r : ℝ))
    (hstruct : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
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
        (∀ t' : T, ((T_S (t' : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) =
          (lam t' : ℂ).re • (1 : W →L[ℝ] W) +
          (lam t' : ℂ).im • ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W)) ∧
        (∀ w, R_U (φ_J t_i) (R_U (φ_J t_i) w) = -w) ∧
        (∀ (u : U) (w : W), ((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) (R_U (φ_J t_i) w) =
          R_U (φ_J t_i) (((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) w)) ∧
        (∀ u ∈ W₁, ∀ v ∈ W₂, inner ℝ u v = 0) ∧
        (∀ u ∈ W₁, ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u ∈ W₁) ∧
        (∀ u ∈ W₁, ((T_S c : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u ∈ W₁) ∧
        (∀ u ∈ W₁, R_U (φ_J t_i) u ∈ W₁) ∧
        (∀ v ∈ W₂, ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) v ∈ W₂) ∧
        (∀ v ∈ W₂, ((T_S c : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) v ∈ W₂) ∧
        (∀ v ∈ W₂, R_U (φ_J t_i) v ∈ W₂) ∧
        (∀ u ∈ W₁, R_U (φ_J t_i) u = ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u →
          ∀ k : J, R_U (φ_J k) u =
            ((γ k : ℂ) * (χ (π k) : ℂ)).re • u +
            ((γ k : ℂ) * (χ (π k) : ℂ)).im • ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u) ∧
        (∀ v ∈ W₂, R_U (φ_J t_i) v = ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) v →
          ∀ k : J, R_U (φ_J k) v =
            ((γ k : ℂ) * ((χ⁻¹) (π k) : ℂ)).re • v +
            ((γ k : ℂ) * ((χ⁻¹) (π k) : ℂ)).im • ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) v) ∧
        (∀ s t' : ι_blk, s ≠ t' → ∀ x ∈ V_blk s, ∀ y ∈ V_blk t', inner ℝ x y = 0) ∧
        (⨆ s : ι_blk, V_blk s) = W₁ ⊔ W₂) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (_ : FiniteDimensional ℝ W)
      (W₁ W₂ : Submodule ℝ W) (L_i L_j : W →ₗᵢ[ℝ] W) (R_U : U → (W ≃ₗᵢ[ℝ] W))
      (ξ : Fin r → W) (χ_i : Fin r → (H →* ℂˣ)),
      let I_op : W →ₗᵢ[ℝ] W := (R_U (φ_J t_i)).toLinearIsometry
      (∀ w, L_i (L_i w) = -w) ∧
      (∀ w, L_j (L_j w) = -w) ∧
      (∀ w, L_j (L_i w) = -(L_i (L_j w))) ∧
      4 * r ≤ Module.finrank ℝ W₁ + Module.finrank ℝ W₂ ∧
      (∀ i, χ_i i = χ ∨ χ_i i = χ⁻¹) ∧
      (∀ i, I_op (ξ i) = L_i (ξ i)) ∧
      let ζ : Fin r × H → W := fun p => cSmulOfIsom L_i ((χ_i p.1 p.2 : ℂ)⁻¹) (ξ p.1)
      (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ →
        R_U (φ_J k) (ξ i) = cSmulOfIsom L_i (γ k : ℂ) (ζ (i, a))) ∧
      (∀ (i j : Fin r) (a b : H),
        inner ℝ (ζ (i, a)) (ζ (j, b)) = if i = j then (χ (a⁻¹ * b) : ℂ).re else 0) := by
  obtain ⟨hconj, hc2_mem, hlam_c2⟩ :=
    sec4_lemma42_conj_and_sign_of_faithful_coord T lam t t_neg1 hlam_t hlam_neg1 c
      coord hcoord_inj hcoord_T_fin hcoord_T_blk hcoord_c_fin hcoord_c_blk
  obtain ⟨W, _, _, _, V_S, e₀, R_U, hR1, hRmul, hspan, hgramM, _⟩ :=
    lem_compressed_trace_radical_quotient M hM_symm hM_psd hM_trans hM_one
  obtain ⟨T_S, W₁, W₂, V_blk, e_blk, hT_unit, hT_wt, hI_sq, hT_comm, horth,
    hW₁_i, hW₁_j, hW₁_I, hW₂_i, hW₂_j, hW₂_I, hR₁, hR₂, hblk_orth, hblk_span⟩ :=
    hstruct W V_S e₀ R_U hR1 hRmul hspan hgramM
  let I_op : W →ₗᵢ[ℝ] W := (R_U (φ_J t_i)).toLinearIsometry
  obtain ⟨L_i, L_j, _, hLi_eq, hLj_eq, hLi_sq, hLj_sq, hLij_anti, _⟩ :=
    sec4_isometries_of_quaternion_star_action T T_S hT_unit lam t hlam_t hT_wt c hconj hc2_mem hlam_c2
  have hdim_blk : ∀ s : ι_blk, 4 * (b_blk s : ℝ) ≤ (Module.finrank ℝ (V_blk s) : ℝ) := fun s => by
    have hnat : 4 * b_blk s = Module.finrank ℝ (V_blk s) := by
      rw [← (e_blk s).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    exact_mod_cast hnat.le
  have hsummand_eq : ∑ s : ι_blk, (Module.finrank ℝ (V_blk s) : ℝ) =
      (Module.finrank ℝ W₁ : ℝ) + (Module.finrank ℝ W₂ : ℝ) := by
    have hnat := (sec4_construct_orth_proj_sum_of_subspaces V_blk W₁ W₂ hblk_orth horth hblk_span).2.2.2.2
    exact_mod_cast hnat
  have hdim_sum : 4 * r ≤ Module.finrank ℝ W₁ + Module.finrank ℝ W₂ :=
    sec4_hdim_sum_of_block_trace_count W₁ W₂
      (fun s => (Module.finrank ℝ (V_blk s) : ℝ))
      (fun s => (b_blk s : ℝ)) τe r
      (fun _ => Nat.cast_nonneg _) hdim_blk hτ hsum hsummand_eq.le
  obtain ⟨ξ, χ_i, hχ_i, hpos_ξ, hReq, hgram⟩ :=
    sec4_separate_summand_direction_extraction W₁ W₂ horth L_i L_j I_op
      hLi_sq hLj_sq hLij_anti hI_sq
      (fun w => by rw [hLi_eq, hLi_eq]; exact hT_comm (t : U) w)
      (fun w => by rw [hLj_eq, hLj_eq]; exact hT_comm c w)
      (fun u hu => by rw [hLi_eq]; exact hW₁_i u hu)
      (fun u hu => by rw [hLj_eq]; exact hW₁_j u hu) hW₁_I
      (fun v hv => by rw [hLi_eq]; exact hW₂_i v hv)
      (fun v hv => by rw [hLj_eq]; exact hW₂_j v hv) hW₂_I
      π γ χ (fun k w => R_U (φ_J k) w)
      (fun u hu hI k => by
        rw [hLi_eq] at hI; simpa [cSmulOfIsom, hLi_eq] using hR₁ u hu hI k)
      (fun v hv hI k => by
        rw [hLi_eq] at hI; simpa [cSmulOfIsom, hLi_eq] using hR₂ v hv hI k)
      r hdim_sum
  exact ⟨W, inferInstance, inferInstance, inferInstance, W₁, W₂, L_i, L_j, R_U,
    ξ, χ_i, hLi_sq, hLj_sq, hLij_anti, hdim_sum, hχ_i, hpos_ξ, hReq, hgram⟩

/-- **End-to-End Real-Character Section 4 Derivation (`sec4_radical_quotient_direction_extraction_real`):**
Real-character counterpart deriving `hconj, hc2_mem, hlam_c2` (`4e-A`) and constructing orthogonal
projections `P_blk, P₁` (`4e-B`)! -/
theorem sec4_radical_quotient_direction_extraction_real
    {U G_fin H J ι_blk : Type} [Group U] [Fintype U] [Group G_fin] [Group H] [Fintype H]
    [Group J] [Fintype ι_blk]
    {d_blk : ℕ} (M : U → U → Matrix (Fin d_blk) (Fin d_blk) ℝ)
    (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (hM_psd : ∀ f : U → (Fin d_blk → ℝ), 0 ≤ blockGramForm M f f)
    (hM_trans : ∀ u v g : U, M (u * g) (v * g) = M u v)
    (hM_one : M 1 1 = 1)
    (T : Subgroup U) (lam : T →* ℂˣ) (t t_neg1 : T)
    (hlam_t : (lam t : ℂ) = Complex.I) (hlam_neg1 : (lam t_neg1 : ℂ) = -1)
    (c : U)
    (coord : U →* (ι_blk → (Quaternion ℝ)ˣ) × G_fin)
    (hcoord_inj : Function.Injective coord)
    (hcoord_T_fin : ∀ t' : T, (coord (t' : U)).2 = 1)
    (hcoord_T_blk : ∀ (t' : T) (k : ι_blk),
      (((coord (t' : U)).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
        ⟨(lam t' : ℂ).re, (lam t' : ℂ).im, 0, 0⟩)
    (hcoord_c_fin : (coord c).2 * (coord c).2 = 1)
    (hcoord_c_blk : ∀ k : ι_blk,
      ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
        (((coord c).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
          (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨a, b, 0, 0⟩)
    (φ_J : J → U) (t_i : J) (π : J →* H) (γ : J →* ℂˣ) (χ : H →* ℂˣ)
    (hreal : ∀ a : H, (χ a : ℂ) = 1 ∨ (χ a : ℂ) = -1)
    (b_blk : ι_blk → ℕ) (τe : ι_blk → ℝ) (r : ℕ)
    (hτ : ∀ s, 0 ≤ τe s ∧ τe s ≤ 1)
    (hsum : ∑ s, (b_blk s : ℝ) * τe s = (1 / 2 : ℝ) * (r : ℝ))
    (hstruct : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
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
        (∀ t' : T, ((T_S (t' : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) =
          (lam t' : ℂ).re • (1 : W →L[ℝ] W) +
          (lam t' : ℂ).im • ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W)) ∧
        (∀ w, R_U (φ_J t_i) (R_U (φ_J t_i) w) = -w) ∧
        (∀ (u : U) (w : W), ((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) (R_U (φ_J t_i) w) =
          R_U (φ_J t_i) (((T_S u : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) w)) ∧
        (∀ u ∈ W₁, ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u ∈ W₁) ∧
        (∀ u ∈ W₁, ((T_S c : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u ∈ W₁) ∧
        (∀ u ∈ W₁, R_U (φ_J t_i) u ∈ W₁) ∧
        (∀ u ∈ W₁, R_U (φ_J t_i) u = ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u →
          ∀ k : J, R_U (φ_J k) u =
            ((γ k : ℂ) * (χ (π k) : ℂ)).re • u +
            ((γ k : ℂ) * (χ (π k) : ℂ)).im • ((T_S (t : U) : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) u) ∧
        (∀ s t' : ι_blk, s ≠ t' → ∀ x ∈ V_blk s, ∀ y ∈ V_blk t', inner ℝ x y = 0) ∧
        (⨆ s : ι_blk, V_blk s) = W₁) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (_ : FiniteDimensional ℝ W)
      (W₁ : Submodule ℝ W) (L_i L_j : W →ₗᵢ[ℝ] W) (R_U : U → (W ≃ₗᵢ[ℝ] W))
      (ζ : Fin r → W),
      let I_op : W →ₗᵢ[ℝ] W := (R_U (φ_J t_i)).toLinearIsometry
      (∀ w, L_i (L_i w) = -w) ∧
      (∀ w, L_j (L_j w) = -w) ∧
      (∀ w, L_j (L_i w) = -(L_i (L_j w))) ∧
      2 * r ≤ Module.finrank ℝ W₁ ∧
      (∀ i, I_op (ζ i) = L_i (ζ i)) ∧
      (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ →
        R_U (φ_J k) (ζ i) = cSmulOfIsom L_i ((γ k : ℂ) * (χ a : ℂ)⁻¹) (ζ i)) ∧
      (∀ i j : Fin r, inner ℝ (ζ i) (ζ j) = if i = j then 1 else 0) := by
  obtain ⟨hconj, hc2_mem, hlam_c2⟩ :=
    sec4_lemma42_conj_and_sign_of_faithful_coord T lam t t_neg1 hlam_t hlam_neg1 c
      coord hcoord_inj hcoord_T_fin hcoord_T_blk hcoord_c_fin hcoord_c_blk
  obtain ⟨W, _, _, _, V_S, e₀, R_U, hR1, hRmul, hspan, hgramM, _⟩ :=
    lem_compressed_trace_radical_quotient M hM_symm hM_psd hM_trans hM_one
  obtain ⟨T_S, W₁, V_blk, e_blk, hT_unit, hT_wt, hI_sq, hT_comm,
    hW₁_i, hW₁_j, hW₁_I, hR₁, hblk_orth, hblk_span⟩ :=
    hstruct W V_S e₀ R_U hR1 hRmul hspan hgramM
  let I_op : W →ₗᵢ[ℝ] W := (R_U (φ_J t_i)).toLinearIsometry
  obtain ⟨L_i, L_j, _, hLi_eq, hLj_eq, hLi_sq, hLj_sq, hLij_anti, _⟩ :=
    sec4_isometries_of_quaternion_star_action T T_S hT_unit lam t hlam_t hT_wt c hconj hc2_mem hlam_c2
  have hdim_blk : ∀ s : ι_blk, 4 * (b_blk s : ℝ) ≤ (Module.finrank ℝ (V_blk s) : ℝ) := fun s => by
    have hnat : 4 * b_blk s = Module.finrank ℝ (V_blk s) := by
      rw [← (e_blk s).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    exact_mod_cast hnat.le
  have hsummand_eq : ∑ s : ι_blk, (Module.finrank ℝ (V_blk s) : ℝ) = (Module.finrank ℝ W₁ : ℝ) := by
    have hnat := (sec4_construct_orth_proj_sum_of_subspaces V_blk W₁ (⊥ : Submodule ℝ W) hblk_orth
      (fun u _ v hv => by rw [(Submodule.mem_bot ℝ).mp hv, inner_zero_right])
      (by simpa using hblk_span)).2.2.2.2
    rw [finrank_bot, add_zero] at hnat
    exact_mod_cast hnat
  have hdim_W₁ : 2 * r ≤ Module.finrank ℝ W₁ :=
    sec4_hdim_real_of_block_trace_count W₁
      (fun s => (Module.finrank ℝ (V_blk s) : ℝ))
      (fun s => (b_blk s : ℝ)) τe r
      (fun _ => Nat.cast_nonneg _) hdim_blk hτ hsum hsummand_eq.le
  obtain ⟨ζ, hpos_ζ, hReq, hgram⟩ :=
    sec4_real_summand_direction_extraction W₁ L_i L_j I_op
      hLi_sq hLj_sq hLij_anti hI_sq
      (fun w => by rw [hLi_eq, hLi_eq]; exact hT_comm (t : U) w)
      (fun w => by rw [hLj_eq, hLj_eq]; exact hT_comm c w)
      (fun u hu => by rw [hLi_eq]; exact hW₁_i u hu)
      (fun u hu => by rw [hLj_eq]; exact hW₁_j u hu) hW₁_I
      π γ χ hreal (fun k w => R_U (φ_J k) w)
      (fun u hu hI k => by
        rw [hLi_eq] at hI; simpa [cSmulOfIsom, hLi_eq] using hR₁ u hu hI k)
      r hdim_W₁
  exact ⟨W, inferInstance, inferInstance, inferInstance, W₁, L_i, L_j, R_U,
    ζ, hLi_sq, hLj_sq, hLij_anti, hdim_W₁, hpos_ζ, hReq, hgram⟩

end BSDArtinCMRM.Proofs
