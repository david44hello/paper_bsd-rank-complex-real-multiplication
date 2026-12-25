-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.Blocks345Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators ComplexConjugate

/-! ### Section 4.5 (`sc:count`, `TeX 2796–2858`): Central Idempotent `L²` Norm & Direction Extraction

Pure-Mathlib formalization of Section 4.5 (`sc:count`, `Eq. (4.6)` `sc:gram`):
1. **Central Idempotent Trace & `L²` Identity (`TeX 2797–2806`):**
   - `sec4_central_idempotent_l2_norm`: finite-group proof that `1_S(u) = s · τ(u)` with
     `1_S * 1_S = 1_S`, `1_S(u⁻¹) = 1_S(u)`, `τ(1) = 1`, `s ≠ 0` implies
     `s · |U|⁻¹ ∑_{u ∈ U} τ(u)² = 1`.
   - `sec4_block_dim_lower_bound`: `dim_W S ≥ 4 b_S` and `τ_S ≥ 0` yield
     `∑_S dim_W S · τ_S ≥ 4 ∑_S b_S · τ_S` (`TeX 2816–2820`).
2. **Quaternionic-Complex Eigenspace Splitting & Orthonormal Direction Extraction (`TeX 2826–2858`):**
   - Given a finite-dimensional real inner-product space `W` with isometric `L_i, L_j, I_op`
     satisfying `L_i² = L_j² = I_op² = -id`, `L_j L_i = -L_i L_j`, and `I_op` commuting with
     `L_i, L_j`:
     - Automatically proves skew-adjointness of `L_i, L_j, I_op`;
     - Proves `E_+ = ker(-(L_i ∘ I_op) - id)` is `L_i`-invariant, equips `E_+` with a genuine
       `ℂ`-inner-product space structure whose real part is `⟨·, ·⟩_W`, and proves
       `2 · finrank_ℂ E_+ = finrank_ℝ E_+` and `4 · finrank_ℂ E_+ = finrank_ℝ W` (`TeX 2828–2838`);
     - Extracts `r` real-orthonormal directions `ξ_i ∈ E_+` (when `r ≤ finrank_ℝ E_+`, real `χ`)
       AND `r` `ℂ`-orthonormal directions `ξ_i ∈ E_+` (when `r ≤ finrank_ℂ E_+`, nonreal `χ`,
       guaranteeing `⟨z₁ • ξ_i, z₂ • ξ_j⟩_ℝ = δ_{ij} Re(z₁ · conj z₂)`);
     - Defines `ζ_{i, a} = (χ_i(a))⁻¹ • ξ_i` (`χ_i ∈ {χ, χ⁻¹}`) and proves **BOTH halves of
       `Eq. (4.6)`** (`sc:gram`, `TeX 2849–2853`): equivariance `R_k(ξ_i) = γ(k) • ζ_{i, a}`
       (`π(k) = a⁻¹`) and the Gram law `⟨ζ_{i, a}, ζ_{j, b}⟩_ℝ = δ_{ij} Re(χ(a⁻¹ b))`.
-/

/-! ### Part 1: Central Idempotent `L²` Norm & Block Dimension Lower Bound (`TeX 2797–2820`) -/

/-- **Section 4.5 Central Idempotent `L²` Identity (`TeX 2797–2806`):**
On a finite group `U`, if `1_S(u) = s · τ(u)` satisfies `1_S(u⁻¹) = 1_S(u)`, normalized
convolution idempotence `|U|⁻¹ ∑_y 1_S(y) 1_S(y⁻¹ x) = 1_S(x)`, `τ(1) = 1`, and `s ≠ 0`, then
`s · (|U|⁻¹ ∑_{u ∈ U} τ(u)²) = 1`. -/
theorem sec4_central_idempotent_l2_norm {U : Type*} [Group U] [Fintype U]
    (s : ℝ) (hs : s ≠ 0) (τ : U → ℝ) (hτ1 : τ 1 = 1)
    (hsymm : ∀ u : U, s * τ u⁻¹ = s * τ u)
    (hidem : ∀ x : U, ((Fintype.card U : ℝ)⁻¹) * ∑ y : U, (s * τ y) * (s * τ (y⁻¹ * x)) = s * τ x) :
    s * (((Fintype.card U : ℝ)⁻¹) * ∑ u : U, (τ u) ^ 2) = 1 := by
  have h1 := hidem 1
  simp only [mul_one, hτ1] at h1
  have hsq : ∑ y : U, (s * τ y) * (s * τ y⁻¹) = s * s * ∑ y : U, (τ y) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hsymm y]
    ring
  rw [hsq] at h1
  have hcancel : s * (s * (((Fintype.card U : ℝ)⁻¹) * ∑ y : U, (τ y) ^ 2)) = s * 1 := by
    linarith
  exact mul_left_cancel₀ hs hcancel

/-- **Section 4.5 Block Dimension Lower Bound (`TeX 2816–2820`):**
If every positive block `S` satisfies `dim_W S ≥ 4 b_S` and `τ_S ≥ 0`, then
`4 ∑_S b_S τ_S ≤ ∑_S dim_W S τ_S`. -/
theorem sec4_block_dim_lower_bound {ι : Type*} [Fintype ι]
    (dimW b τ : ι → ℝ) (hτ : ∀ i, 0 ≤ τ i) (hdim : ∀ i, 4 * b i ≤ dimW i) :
    4 * ∑ i : ι, b i * τ i ≤ ∑ i : ι, dimW i * τ i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_right (hdim i) (hτ i)
  linarith

/-! ### Part 2: Complex Structure on `E_+` & Orthonormal Direction Extraction (`TeX 2826–2858`) -/

private lemma skew_of_isom_sq_neg_one {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : W →ₗᵢ[ℝ] W) (hT : ∀ w, T (T w) = -w) (x y : W) :
    inner ℝ (T x) y = -inner ℝ x (T y) := by
  calc
    inner ℝ (T x) y = inner ℝ (T (T x)) (T y) := (T.inner_map_map (T x) y).symm
    _ = inner ℝ (-x) (T y) := by rw [hT x]
    _ = -inner ℝ x (T y) := inner_neg_left x (T y)

private lemma inner_self_isom_eq_zero {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : W →ₗᵢ[ℝ] W) (hT : ∀ w, T (T w) = -w) (x : W) :
    inner ℝ (T x) x = 0 := by
  have h1 := skew_of_isom_sq_neg_one T hT x x
  have h2 : inner ℝ x (T x) = inner ℝ (T x) x := real_inner_comm (T x) x
  linarith

private lemma cSmulOfIsom_mul {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L_i : W →ₗᵢ[ℝ] W) (hLi : ∀ w, L_i (L_i w) = -w) (z₁ z₂ : ℂ) (w : W) :
    cSmulOfIsom L_i (z₁ * z₂) w = cSmulOfIsom L_i z₁ (cSmulOfIsom L_i z₂ w) := by
  simp only [cSmulOfIsom, Complex.mul_re, Complex.mul_im, map_add, map_smul, hLi, smul_add,
    smul_smul, smul_neg, sub_smul, add_smul]
  abel

private lemma cSmulOfIsom_one {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L_i : W →ₗᵢ[ℝ] W) (w : W) :
    cSmulOfIsom L_i 1 w = w := by
  simp [cSmulOfIsom]

private lemma norm_charUnits_eq_one_dir {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (a : H) : ‖(χ a : ℂ)‖ = 1 := by
  have hpow : (χ a : ℂ) ^ Fintype.card H = 1 := by
    have h1 : (χ a) ^ Fintype.card H = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
    simpa [Units.val_pow_eq_pow_val] using congrArg (fun u : ℂˣ => (u : ℂ)) h1
  have hn : ‖(χ a : ℂ)‖ ^ Fintype.card H = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hn

private lemma star_charUnits_dir {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (a : H) : star (χ a : ℂ) = (χ a : ℂ)⁻¹ := by
  have hnorm := norm_charUnits_eq_one_dir χ a
  have hmul : (χ a : ℂ) * star (χ a : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hnorm]; norm_num
  exact eq_inv_of_mul_eq_one_right hmul

/-- Private diamond-free wrapper type equipping an `L_i`-invariant real subspace `E ≤ W` with
a genuine `ℂ`-inner-product space structure (`Re ⟨x, y⟩_ℂ = ⟨x, y⟩_ℝ`, `Im ⟨x, y⟩_ℂ = ⟨L_i x, y⟩_ℝ`). -/
private def ComplexEPlus {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (E : Submodule ℝ W) : Type _ :=
  E

private instance instAddCommGroupComplexEPlus {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (E : Submodule ℝ W) : AddCommGroup (ComplexEPlus E) :=
  inferInstanceAs (AddCommGroup E)

private instance instModuleRealComplexEPlus {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (E : Submodule ℝ W) : Module ℝ (ComplexEPlus E) :=
  inferInstanceAs (Module ℝ E)

/-- **Section 4.5 (`sc:count`, `TeX 2826–2858`) — Eigenspace Dimension & Orthonormal Direction
Extraction with `Eq. (4.6)` (`sc:gram`):**
On a finite-dimensional real inner-product space `W` with isometric `L_i, L_j, I_op : W →ₗᵢ[ℝ] W`
satisfying `L_i² = L_j² = I_op² = -id`, `L_j L_i = -L_i L_j`, and `I_op` commuting with `L_i, L_j`:
1. The `+1`-eigenspace `E_+ = ker(-(L_i ∘ I_op) - id)` is `L_i`-invariant, has
   `Module.finrank ℝ W = 2 * Module.finrank ℝ E_+`, and carries a `ℂ`-inner-product space structure
   of complex dimension `dC` satisfying `2 * dC = Module.finrank ℝ E_+` and
   `4 * dC = Module.finrank ℝ W`.
2. **Real `χ` extraction (`r ≤ Module.finrank ℝ E_+`):** extracts `r` real-orthonormal vectors
   `ξ : Fin r → E_+` such that for any finite group `H`, real character `χ : H →* ℂˣ`
   (`∀ a, (χ a : ℂ) = 1 ∨ (χ a : ℂ) = -1`), and `ζ i a := cSmulOfIsom L_i (χ a : ℂ)⁻¹ (ξ i : W)`,
   BOTH halves of `Eq. (4.6)` hold: equivariance under any right `J`-action acting on `ξ_i` by
   `γ(k) χ(π(k))` and the exact Gram law `⟨ζ_{i, a}, ζ_{j, b}⟩_ℝ = δ_{ij} Re(χ(a⁻¹ b))`.
3. **Nonreal `χ` extraction (`r ≤ dC`, i.e., `4 * r ≤ Module.finrank ℝ W`):** extracts `r`
   `ℂ`-orthonormal vectors `ξ : Fin r → E_+` satisfying
   `⟨cSmul z₁ (ξ_i), cSmul z₂ (ξ_j)⟩_ℝ = δ_{ij} Re(z₁ · conj z₂)` for all `z₁, z₂ : ℂ`, so that
   for ANY finite group `H`, ANY unitary character `χ : H →* ℂˣ`, ANY choice of twists
   `χ_i : Fin r → (H →* ℂˣ)` with `χ_i i = χ ∨ χ_i i = χ⁻¹` (`TeX 2847`), and
   `ζ i a := cSmulOfIsom L_i (χ_i i a : ℂ)⁻¹ (ξ i : W)`, BOTH halves of `Eq. (4.6)` hold:
   equivariance `R_k(ξ_i) = γ(k) •_i ζ_{i, a}` (`π(k) = a⁻¹`) and the exact Gram law
   `⟨ζ_{i, a}, ζ_{j, b}⟩_ℝ = δ_{ij} Re(χ(a⁻¹ b))`. -/
theorem sec4_direction_extraction_and_gram
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (L_i L_j I_op : W →ₗᵢ[ℝ] W)
    (hLi_sq : ∀ w, L_i (L_i w) = -w)
    (hLj_sq : ∀ w, L_j (L_j w) = -w)
    (hLij_anti : ∀ w, L_j (L_i w) = -(L_i (L_j w)))
    (hI_sq : ∀ w, I_op (I_op w) = -w)
    (hI_comm_i : ∀ w, L_i (I_op w) = I_op (L_i w))
    (hI_comm_j : ∀ w, L_j (I_op w) = I_op (L_j w)) :
    let P_op : W →ₗ[ℝ] W := -(L_i.toLinearMap ∘ₗ I_op.toLinearMap)
    let E_plus : Submodule ℝ W := LinearMap.ker (P_op - LinearMap.id)
    ∃ dC : ℕ,
      -- (1) L_i-invariance and exact dimension laws
      (∀ w ∈ E_plus, L_i w ∈ E_plus) ∧
      2 * dC = Module.finrank ℝ E_plus ∧
      4 * dC = Module.finrank ℝ W ∧
      -- (2) Real-character extraction (r ≤ finrank_ℝ E_+) & both halves of Eq. (4.6)
      (∀ r : ℕ, r ≤ Module.finrank ℝ E_plus →
        ∃ ξ : Fin r → E_plus,
          (∀ i j : Fin r, inner ℝ (ξ i : W) (ξ j : W) = if i = j then 1 else 0) ∧
          (∀ {H J : Type*} [Group H] [Fintype H] [Group J]
              (π : J →* H) (γ : J →* ℂˣ) (χ : H →* ℂˣ)
              (_ : ∀ a : H, (χ a : ℂ) = 1 ∨ (χ a : ℂ) = -1)
              (R : J → W → W)
              (_ : ∀ (i : Fin r) (k : J),
                R k (ξ i : W) = cSmulOfIsom L_i ((γ k : ℂ) * (χ (π k) : ℂ)) (ξ i : W)),
            let ζ : Fin r → H → W := fun i a => cSmulOfIsom L_i ((χ a : ℂ)⁻¹) (ξ i : W)
            (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ →
              R k (ξ i : W) = cSmulOfIsom L_i (γ k : ℂ) (ζ i a)) ∧
            (∀ (i j : Fin r) (a b : H),
              inner ℝ (ζ i a) (ζ j b) = if i = j then (χ (a⁻¹ * b) : ℂ).re else 0))) ∧
      -- (3) Complex-character extraction (r ≤ dC) & both halves of Eq. (4.6)
      (∀ r : ℕ, r ≤ dC →
        ∃ ξ : Fin r → E_plus,
          (∀ (i j : Fin r) (z₁ z₂ : ℂ),
            inner ℝ (cSmulOfIsom L_i z₁ (ξ i : W)) (cSmulOfIsom L_i z₂ (ξ j : W)) =
              if i = j then (z₁ * star z₂).re else 0) ∧
          (∀ {H J : Type*} [Group H] [Fintype H] [Group J]
              (π : J →* H) (γ : J →* ℂˣ) (χ : H →* ℂˣ)
              (χ_i : Fin r → (H →* ℂˣ)) (_ : ∀ i, χ_i i = χ ∨ χ_i i = χ⁻¹)
              (R : J → W → W)
              (_ : ∀ (i : Fin r) (k : J),
                R k (ξ i : W) = cSmulOfIsom L_i ((γ k : ℂ) * (χ_i i (π k) : ℂ)) (ξ i : W)),
            let ζ : Fin r → H → W := fun i a => cSmulOfIsom L_i ((χ_i i a : ℂ)⁻¹) (ξ i : W)
            (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ →
              R k (ξ i : W) = cSmulOfIsom L_i (γ k : ℂ) (ζ i a)) ∧
            (∀ (i j : Fin r) (a b : H),
              inner ℝ (ζ i a) (ζ j b) = if i = j then (χ (a⁻¹ * b) : ℂ).re else 0))) := by
  dsimp only
  let P_op : W →ₗ[ℝ] W := -(L_i.toLinearMap ∘ₗ I_op.toLinearMap)
  let E_plus : Submodule ℝ W := LinearMap.ker (P_op - LinearMap.id)
  let E_minus : Submodule ℝ W := LinearMap.ker (P_op + LinearMap.id)
  have hP_sq : ∀ w : W, P_op (P_op w) = w := by
    intro w
    change -(L_i (I_op (-(L_i (I_op w))))) = w
    rw [map_neg, map_neg, neg_neg, hI_comm_i, hLi_sq, map_neg, hI_sq, neg_neg]
  have hP_mem_plus : ∀ w : W, w ∈ E_plus ↔ P_op w = w := fun w => by
    simp [E_plus, LinearMap.mem_ker, sub_eq_zero]
  have hP_mem_minus : ∀ w : W, w ∈ E_minus ↔ P_op w = -w := fun w => by
    simp [E_minus, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have hP_comm_Li : ∀ w : W, P_op (L_i w) = L_i (P_op w) := by
    intro w
    change -(L_i (I_op (L_i w))) = L_i (-(L_i (I_op w)))
    rw [map_neg, ← hI_comm_i w]
  have hP_anti_Lj : ∀ w : W, P_op (L_j w) = -(L_j (P_op w)) := by
    intro w
    change -(L_i (I_op (L_j w))) = -(L_j (-(L_i (I_op w))))
    rw [map_neg, neg_neg, ← hI_comm_j w, hLij_anti]
  -- E_+ is L_i-invariant
  have hLi_inv : ∀ w ∈ E_plus, L_i w ∈ E_plus := by
    intro w hw
    rw [hP_mem_plus] at hw ⊢
    rw [hP_comm_Li, hw]
  -- W = E_+ ⊕ E_- and L_j : E_+ ≃ₗ[ℝ] E_-
  have hcompl : IsCompl E_plus E_minus := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro w ⟨hp, hm⟩
      change w ∈ E_plus at hp
      change w ∈ E_minus at hm
      rw [hP_mem_plus] at hp
      rw [hP_mem_minus] at hm
      have h2w : w + w = 0 := by
        calc
          w + w = P_op w + w := by rw [hp]
          _ = -w + w := by rw [hm]
          _ = 0 := neg_add_cancel w
      have : (2 : ℝ) • w = 0 := by rwa [two_smul]
      rw [Submodule.mem_bot]
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      let wp : W := (2⁻¹ : ℝ) • (w + P_op w)
      let wm : W := (2⁻¹ : ℝ) • (w - P_op w)
      have hwp : wp ∈ E_plus := by
        rw [hP_mem_plus]
        simp only [wp, map_smul, map_add, hP_sq, add_comm]
      have hwm : wm ∈ E_minus := by
        rw [hP_mem_minus]
        simp only [wm, map_smul, map_sub, hP_sq, ← smul_neg, neg_sub]
      have hsum : wp + wm = w := by
        simp only [wp, wm, ← smul_add]
        have h1 : (w + P_op w) + (w - P_op w) = (2 : ℝ) • w := by
          rw [two_smul]; abel
        rw [h1, smul_smul]; norm_num
      rw [← hsum]
      exact Submodule.add_mem_sup hwp hwm
  have hLj_equiv : E_plus ≃ₗ[ℝ] E_minus :=
    { toFun := fun x => ⟨L_j x.1, by
        rw [hP_mem_minus, hP_anti_Lj, (hP_mem_plus x.1).mp x.2]⟩
      invFun := fun y => ⟨-(L_j y.1), by
        rw [hP_mem_plus, map_neg, hP_anti_Lj, (hP_mem_minus y.1).mp y.2, map_neg, neg_neg]⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun r x => by ext; simp
      left_inv := fun x => by ext; simp [hLj_sq]
      right_inv := fun y => by ext; simp [hLj_sq] }
  have hdim_W : Module.finrank ℝ W = 2 * Module.finrank ℝ E_plus := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    have heq := hLj_equiv.finrank_eq
    omega
  -- Equip ComplexEPlus E_plus with a genuine ℂ-InnerProductSpace structure
  let EC := ComplexEPlus E_plus
  let toE : EC ≃ₗ[ℝ] E_plus := LinearEquiv.refl ℝ E_plus
  let LiE : E_plus →ₗ[ℝ] E_plus :=
    { toFun := fun x => ⟨L_i x.1, hLi_inv x.1 x.2⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  let : Module ℂ EC :=
    { smul := fun z x => toE.symm (z.re • toE x + z.im • LiE (toE x))
      one_smul := fun x => by
        apply toE.injective
        change (1 : ℂ).re • toE x + (1 : ℂ).im • LiE (toE x) = toE x
        simp
      mul_smul := fun z₁ z₂ x => by
        apply toE.injective
        apply Subtype.ext
        change cSmulOfIsom L_i (z₁ * z₂) (toE x : W) =
          cSmulOfIsom L_i z₁ (cSmulOfIsom L_i z₂ (toE x : W))
        exact cSmulOfIsom_mul L_i hLi_sq z₁ z₂ (toE x : W)
      smul_zero := fun z => by
        apply toE.injective
        change z.re • (0 : E_plus) + z.im • LiE 0 = 0
        simp
      smul_add := fun z x y => by
        apply toE.injective
        change z.re • (toE x + toE y) + z.im • LiE (toE x + toE y) =
          (z.re • toE x + z.im • LiE (toE x)) + (z.re • toE y + z.im • LiE (toE y))
        simp only [map_add, smul_add]
        abel
      add_smul := fun z₁ z₂ x => by
        apply toE.injective
        change (z₁ + z₂).re • toE x + (z₁ + z₂).im • LiE (toE x) =
          (z₁.re • toE x + z₁.im • LiE (toE x)) + (z₂.re • toE x + z₂.im • LiE (toE x))
        simp only [Complex.add_re, Complex.add_im, add_smul]
        abel
      zero_smul := fun x => by
        apply toE.injective
        change (0 : ℂ).re • toE x + (0 : ℂ).im • LiE (toE x) = 0
        simp }
  have hsmul_coe : ∀ (z : ℂ) (x : EC), ((toE (z • x) : E_plus) : W) = cSmulOfIsom L_i z (toE x : W) :=
    fun _ _ => rfl
  let : IsScalarTower ℝ ℂ EC :=
    { smul_assoc := fun r z x => by
        apply toE.injective
        apply Subtype.ext
        change ((r • z).re • (toE x : W) + (r • z).im • L_i (toE x : W)) =
          r • (z.re • (toE x : W) + z.im • L_i (toE x : W))
        simp [smul_add, smul_smul] }
  let cd : InnerProductSpace.Core ℂ EC :=
    { inner := fun x y => ⟨inner ℝ (toE x : W) (toE y : W), inner ℝ (L_i (toE x : W)) (toE y : W)⟩
      conj_inner_symm := fun x y => by
        apply Complex.ext
        · simp [real_inner_comm]
        · simp only [Complex.conj_im]
          have h := skew_of_isom_sq_neg_one L_i hLi_sq (toE y : W) (toE x : W)
          have hcomm : inner ℝ (toE y : W) (L_i (toE x : W)) =
              inner ℝ (L_i (toE x : W)) (toE y : W) := real_inner_comm _ _
          linarith
      re_inner_nonneg := fun x => real_inner_self_nonneg
      definite := fun x hx => by
        have hre : inner ℝ (toE x : W) (toE x : W) = 0 := congrArg Complex.re hx
        have h0 : (toE x : W) = 0 := inner_self_eq_zero.mp hre
        exact toE.injective (Subtype.ext h0)
      add_left := fun x y z => by
        apply Complex.ext
        · change inner ℝ ((toE x : W) + (toE y : W)) (toE z : W) =
            inner ℝ (toE x : W) (toE z : W) + inner ℝ (toE y : W) (toE z : W)
          exact inner_add_left _ _ _
        · change inner ℝ (L_i ((toE x : W) + (toE y : W))) (toE z : W) =
            inner ℝ (L_i (toE x : W)) (toE z : W) + inner ℝ (L_i (toE y : W)) (toE z : W)
          rw [map_add, inner_add_left]
      smul_left := fun x y c => by
        apply Complex.ext
        · simp only [hsmul_coe, cSmulOfIsom, inner_add_left, inner_smul_left,
            Complex.mul_re, Complex.conj_re, Complex.conj_im, RCLike.conj_to_real]
          ring
        · simp only [hsmul_coe, cSmulOfIsom, map_add, map_smul, hLi_sq, inner_add_left,
            inner_smul_left, inner_neg_left, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            RCLike.conj_to_real]
          ring }
  let : InnerProductSpace.Core ℂ EC := cd
  let : NormedAddCommGroup EC := cd.toNormedAddCommGroup
  let : InnerProductSpace ℂ EC := InnerProductSpace.ofCore _
  have hfinR : FiniteDimensional ℝ EC := Module.Finite.equiv toE.symm
  have hfinC : FiniteDimensional ℂ EC := Module.Finite.of_restrictScalars_finite ℝ ℂ EC
  set dC : ℕ := Module.finrank ℂ EC
  have hdim_E : 2 * dC = Module.finrank ℝ E_plus := by
    have hmul := Module.finrank_mul_finrank ℝ ℂ EC
    rw [Complex.finrank_real_complex, toE.finrank_eq] at hmul
    exact hmul
  have hdim_W4 : 4 * dC = Module.finrank ℝ W := by omega
  refine ⟨dC, hLi_inv, hdim_E, hdim_W4, ?_, ?_⟩
  -- (2) Real-character extraction
  · intro r hr
    let bR := stdOrthonormalBasis ℝ E_plus
    let ξ : Fin r → E_plus := fun i => bR (Fin.castLE hr i)
    have hξ_orth : ∀ i j : Fin r, inner ℝ (ξ i : W) (ξ j : W) = if i = j then 1 else 0 := by
      intro i j
      have h := orthonormal_iff_ite.mp bR.orthonormal (Fin.castLE hr i) (Fin.castLE hr j)
      simpa [ξ, Fin.castLE_inj] using h
    refine ⟨ξ, hξ_orth, ?_⟩
    intro H J _ _ _ π γ χ hχ_real R hR
    refine ⟨fun i k a hπ => ?_, fun i j a b => ?_⟩
    · rw [hR i k, hπ, map_inv, Units.val_inv_eq_inv_val, cSmulOfIsom_mul L_i hLi_sq]
    · have hreal_im : ∀ x : H, (χ x : ℂ).im = 0 := fun x => by
        rcases hχ_real x with h | h <;> simp [h]
      have hinv_re : ∀ x : H, ((χ x : ℂ)⁻¹).re = (χ x : ℂ).re := fun x => by
        rw [← star_charUnits_dir χ x, Complex.star_def, Complex.conj_re]
      have hinv_im : ∀ x : H, ((χ x : ℂ)⁻¹).im = 0 := fun x => by
        rw [← star_charUnits_dir χ x, Complex.star_def, Complex.conj_im, hreal_im x, neg_zero]
      simp only [cSmulOfIsom, hinv_re, hinv_im, zero_smul, add_zero, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hξ_orth i j]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one]
        have hmul_re : (χ (a⁻¹ * b) : ℂ).re = (χ a : ℂ).re * (χ b : ℂ).re := by
          rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, Complex.mul_re,
            hinv_re, hinv_im, zero_mul, sub_zero]
        rw [hmul_re, mul_comm]
      · simp [hij]
  -- (3) Complex-character extraction
  · intro r hr
    let bC := stdOrthonormalBasis ℂ EC
    let ξ : Fin r → E_plus := fun i => toE (bC (Fin.castLE hr i))
    have hξ_csmul : ∀ (i j : Fin r) (z₁ z₂ : ℂ),
        inner ℝ (cSmulOfIsom L_i z₁ (ξ i : W)) (cSmulOfIsom L_i z₂ (ξ j : W)) =
          if i = j then (z₁ * star z₂).re else 0 := by
      intro i j z₁ z₂
      let x₁ : EC := z₁ • bC (Fin.castLE hr i)
      let x₂ : EC := z₂ • bC (Fin.castLE hr j)
      have hre : (inner ℂ x₁ x₂).re =
          inner ℝ (cSmulOfIsom L_i z₁ (ξ i : W)) (cSmulOfIsom L_i z₂ (ξ j : W)) := rfl
      rw [← hre]
      have hinnerC : inner ℂ x₁ x₂ =
          starRingEnd ℂ z₁ * z₂ * inner ℂ (bC (Fin.castLE hr i)) (bC (Fin.castLE hr j)) := by
        simp only [x₁, x₂, inner_smul_left, inner_smul_right]
        ring
      rw [hinnerC, orthonormal_iff_ite.mp bC.orthonormal]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one]
        have hconj : ((starRingEnd ℂ) z₁ * z₂).re = (z₁ * star z₂).re := by
          rw [← Complex.conj_re (z₁ * star z₂), map_mul, Complex.star_def,
            RingHomCompTriple.comp_apply, RingHom.id_apply]
        exact hconj
      · have hne : Fin.castLE hr i ≠ Fin.castLE hr j := fun h => hij (Fin.castLE_inj.mp h)
        simp [hij, hne]
    refine ⟨ξ, hξ_csmul, ?_⟩
    intro H J _ _ _ π γ χ χ_i hχi R hR
    refine ⟨fun i k a hπ => ?_, fun i j a b => ?_⟩
    · rw [hR i k, hπ, map_inv, Units.val_inv_eq_inv_val, cSmulOfIsom_mul L_i hLi_sq]
    · rw [hξ_csmul i j]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hstar : star ((χ_i i b : ℂ)⁻¹) = (χ_i i b : ℂ) := by
          rw [← star_charUnits_dir (χ_i i) b, star_star]
        rw [hstar, ← Units.val_inv_eq_inv_val, ← map_inv, ← Units.val_mul, ← map_mul]
        rcases hχi i with hEq | hEq
        · rw [hEq]
        · rw [hEq, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, ← star_charUnits_dir χ _,
            Complex.star_def, Complex.conj_re]
      · simp [hij]

end BSDArtinCMRM.Proofs
