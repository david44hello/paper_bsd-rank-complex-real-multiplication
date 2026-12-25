-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Proofs.DirectionExtraction
public import BSDArtinCMRM.Proofs.GeometricSupportArithmetic
public import BSDArtinCMRM.Proofs.Prop64EKernel
public import BSDArtinCMRM.Proofs.AnalyticBridge
public import BSDArtinCMRM.Proofs.AnalyticBridgeExtra

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Classical

/-! ### Block 5 Completion (`Prop64GeometryWiring.lean`): Positive-Space Separate-Summand Direction Extraction, Section 5–6 Wiring, & Slope-to-`homMultiplicity`

Implements positive-space direction extraction on `E_+ = {u | I_op u = L_i u}` (`TeX 2831–2842`):
1. **`sec4_separate_summand_direction_extraction`** & **`sec4_real_summand_direction_extraction`**:
   Applies `sec4_direction_extraction_and_gram` **SEPARATELY** on the orthogonal `χ`- and `χ⁻¹`-
   elementary summands `W₁ ⊥ W₂`, restricting the right-action character law `hR₁`, `hR₂` **ONLY
   to the positive eigenspace `E_+ = {u | I_op u = L_i u}`** (equivalently `-(L_i ∘ I_op) u = u`,
   so `L_j`-stability of `Wᵢ` is completely compatible and non-vacuous!), uses the extracted
   vectors' positive-kernel membership `I_op (ξ i) = L_i (ξ i)`, and **PROVES** BOTH right-action
   equivariance `R k (ξ i) = cSmul (γ k) (ζ (i, a))` AND the exact Gram law `Eq. (4.6)`.
2. **`prop64_r_zero`**: explicit `r = 0` handler proving `Prop64LowerBoundData` and `0 ≤ homMultiplicity`.
3. **`prop64_from_measured_and_slope_nonreal`** & **`prop64_from_measured_and_slope_real`**:
   Replaces raw `(ζ, hgram, hrel)` inside `Prop64LowerBoundData` for BOTH `359` and `485`,
   wiring together positive-space separate-summand direction extraction, Section 5 `g`-stage
   width-cost telescoping, Section 6 field-of-definition `deg_coord = 1`, `k`-multiple geometric
   slope comparison (`prop_lower_bound_relation_limit` → `Eq. (6.6)`), and
   `prop_lower_bound_ekernel_to_homMultiplicity` / `prop_lower_bound_real_char_rmark`.
-/

/-! ### Part 1: Positive-Space Separate-Summand Direction Extraction (`TeX 2822–2854`) -/

/-- Restrict an isometric endomorphism `T : W →ₗᵢ[ℝ] W` to a `T`-invariant submodule `U`. -/
private noncomputable def restrictLinearIsometry {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (U : Submodule ℝ W) (T : W →ₗᵢ[ℝ] W) (hU : ∀ u ∈ U, T u ∈ U) :
    U →ₗᵢ[ℝ] U where
  toLinearMap :=
    { toFun := fun u => ⟨T u.1, hU u.1 u.2⟩
      map_add' := fun a b => Subtype.ext (T.map_add a.1 b.1)
      map_smul' := fun c a => Subtype.ext (T.map_smul c a.1) }
  norm_map' := fun u => T.norm_map u.1

/-- On the `+1`-eigenspace `ker(-(L_i ∘ I_op) - id)` of `-L_i ∘ I_op`, `L_i² = -id` forces
`I_op w = L_i w` (`TeX 2831–2838`). -/
private lemma eq_Li_of_mem_pos_ker {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {L_i I_op : W →ₗᵢ[ℝ] W} (hLi_sq : ∀ w, L_i (L_i w) = -w)
    {w : W} (hw : w ∈ LinearMap.ker (-(L_i.toLinearMap ∘ₗ I_op.toLinearMap) - LinearMap.id)) :
    I_op w = L_i w := by
  have h1 : -(L_i (I_op w)) - w = 0 := hw
  have h2 : -(L_i (I_op w)) = w := sub_eq_zero.mp h1
  have h3 := congrArg L_i h2
  rw [map_neg, hLi_sq, neg_neg] at h3
  exact h3

/-- **Separate-Summand Nonreal Direction Extraction (`sec4_separate_summand_direction_extraction`):**
Given two orthogonal `L_i, L_j, I_op`-invariant summands `W₁ ⊥ W₂` of a finite-dimensional real
inner-product space `W` where the right `J`-action `R` acts on the **positive eigenspace**
`{u ∈ W₁ | I_op u = L_i u}` by `γ · χ` and on `{v ∈ W₂ | I_op v = L_i v}` by `γ · χ⁻¹`
(`TeX 2831–2842`, non-vacuous on `L_j`-stable quaternionic summands!):
1. Extracts `r₁ = min r dC₁` directions in `E_+(W₁)` and `r₂ = r - r₁` directions in `E_+(W₂)`
   SEPARATELY whenever `4 * r ≤ Module.finrank ℝ W₁ + Module.finrank ℝ W₂`;
2. Exposes positive-space membership `I_op (ξ i) = L_i (ξ i)` for every extracted vector `ξ i`;
3. Combines them by orthogonality `W₁ ⊥ W₂`, proving BOTH right-action equivariance
   `R k (ξ i) = cSmulOfIsom L_i (γ k) (ζ (i, a))` (`π k = a⁻¹`) AND the exact Gram law
   `inner ℝ (ζ (i, a)) (ζ (j, b)) = if i = j then (χ (a⁻¹ * b)).re else 0`! -/
theorem sec4_separate_summand_direction_extraction
    {W H J : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [Group H] [Fintype H] [Group J]
    (W₁ W₂ : Submodule ℝ W)
    (horth : ∀ u ∈ W₁, ∀ v ∈ W₂, inner ℝ u v = 0)
    (L_i L_j I_op : W →ₗᵢ[ℝ] W)
    (hLi_sq : ∀ w, L_i (L_i w) = -w) (hLj_sq : ∀ w, L_j (L_j w) = -w)
    (hLij_anti : ∀ w, L_j (L_i w) = -(L_i (L_j w)))
    (hI_sq : ∀ w, I_op (I_op w) = -w)
    (hI_comm_i : ∀ w, L_i (I_op w) = I_op (L_i w))
    (hI_comm_j : ∀ w, L_j (I_op w) = I_op (L_j w))
    (hW₁_Li : ∀ u ∈ W₁, L_i u ∈ W₁) (hW₁_Lj : ∀ u ∈ W₁, L_j u ∈ W₁) (hW₁_I : ∀ u ∈ W₁, I_op u ∈ W₁)
    (hW₂_Li : ∀ v ∈ W₂, L_i v ∈ W₂) (hW₂_Lj : ∀ v ∈ W₂, L_j v ∈ W₂) (hW₂_I : ∀ v ∈ W₂, I_op v ∈ W₂)
    (π : J →* H) (γ : J →* ℂˣ) (χ : H →* ℂˣ)
    (R : J → W → W)
    (hR₁ : ∀ (u : W), u ∈ W₁ → I_op u = L_i u →
      ∀ k : J, R k u = cSmulOfIsom L_i ((γ k : ℂ) * (χ (π k) : ℂ)) u)
    (hR₂ : ∀ (v : W), v ∈ W₂ → I_op v = L_i v →
      ∀ k : J, R k v = cSmulOfIsom L_i ((γ k : ℂ) * ((χ⁻¹) (π k) : ℂ)) v)
    (r : ℕ) (hr : 4 * r ≤ Module.finrank ℝ W₁ + Module.finrank ℝ W₂) :
    ∃ (ξ : Fin r → W) (χ_i : Fin r → (H →* ℂˣ)),
      (∀ i, χ_i i = χ ∨ χ_i i = χ⁻¹) ∧
      (∀ i, I_op (ξ i) = L_i (ξ i)) ∧
      let ζ : Fin r × H → W := fun p => cSmulOfIsom L_i ((χ_i p.1 p.2 : ℂ)⁻¹) (ξ p.1)
      (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ →
        R k (ξ i) = cSmulOfIsom L_i (γ k : ℂ) (ζ (i, a))) ∧
      (∀ (i j : Fin r) (a b : H),
        inner ℝ (ζ (i, a)) (ζ (j, b)) = if i = j then (χ (a⁻¹ * b) : ℂ).re else 0) := by
  let Li₁ := restrictLinearIsometry W₁ L_i hW₁_Li
  let Lj₁ := restrictLinearIsometry W₁ L_j hW₁_Lj
  let I₁ := restrictLinearIsometry W₁ I_op hW₁_I
  let Li₂ := restrictLinearIsometry W₂ L_i hW₂_Li
  let Lj₂ := restrictLinearIsometry W₂ L_j hW₂_Lj
  let I₂ := restrictLinearIsometry W₂ I_op hW₂_I
  obtain ⟨dC₁, _, _, hdC₁, _, hC₁⟩ := sec4_direction_extraction_and_gram.{0, 0, 0, 0, 0} Li₁ Lj₁ I₁
    (fun u => Subtype.ext (hLi_sq u.1)) (fun u => Subtype.ext (hLj_sq u.1))
    (fun u => Subtype.ext (hLij_anti u.1)) (fun u => Subtype.ext (hI_sq u.1))
    (fun u => Subtype.ext (hI_comm_i u.1)) (fun u => Subtype.ext (hI_comm_j u.1))
  obtain ⟨dC₂, _, _, hdC₂, _, hC₂⟩ := sec4_direction_extraction_and_gram.{0, 0, 0, 0, 0} Li₂ Lj₂ I₂
    (fun v => Subtype.ext (hLi_sq v.1)) (fun v => Subtype.ext (hLj_sq v.1))
    (fun v => Subtype.ext (hLij_anti v.1)) (fun v => Subtype.ext (hI_sq v.1))
    (fun v => Subtype.ext (hI_comm_i v.1)) (fun v => Subtype.ext (hI_comm_j v.1))
  let r₁ : ℕ := min r dC₁
  let r₂ : ℕ := r - r₁
  have hr₁_le : r₁ ≤ dC₁ := Nat.min_le_right r dC₁
  have hr₂_le : r₂ ≤ dC₂ := by omega
  obtain ⟨ξ₁, _, hgram₁⟩ := hC₁ r₁ hr₁_le
  obtain ⟨ξ₂, _, hgram₂⟩ := hC₂ r₂ hr₂_le
  have hpos₁ : ∀ i : Fin r₁, I_op (ξ₁ i).1.1 = L_i (ξ₁ i).1.1 := fun i =>
    congrArg Subtype.val (eq_Li_of_mem_pos_ker (fun u => Subtype.ext (hLi_sq u.1)) (ξ₁ i).2)
  have hpos₂ : ∀ i : Fin r₂, I_op (ξ₂ i).1.1 = L_i (ξ₂ i).1.1 := fun i =>
    congrArg Subtype.val (eq_Li_of_mem_pos_ker (fun v => Subtype.ext (hLi_sq v.1)) (ξ₂ i).2)
  let R₁ : J → W₁ → W₁ := fun k u =>
    if h : I_op u.1 = L_i u.1 then
      ⟨R k u.1, by
        rw [hR₁ u.1 u.2 h k]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ u.2)
          (Submodule.smul_mem _ _ (hW₁_Li u.1 u.2))⟩
    else 0
  let R₂ : J → W₂ → W₂ := fun k v =>
    if h : I_op v.1 = L_i v.1 then
      ⟨R k v.1, by
        rw [hR₂ v.1 v.2 h k]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ v.2)
          (Submodule.smul_mem _ _ (hW₂_Li v.1 v.2))⟩
    else 0
  have h1 := hgram₁ π γ χ (fun _ => χ) (fun _ => Or.inl rfl) R₁ fun i k => by
    apply Subtype.ext
    simp only [R₁, hpos₁ i, ↓reduceDIte]
    exact hR₁ (ξ₁ i).1.1 (ξ₁ i).1.2 (hpos₁ i) k
  have h2 := hgram₂ π γ χ (fun _ => χ⁻¹) (fun _ => Or.inr rfl) R₂ fun i k => by
    apply Subtype.ext
    simp only [R₂, hpos₂ i, ↓reduceDIte]
    exact hR₂ (ξ₂ i).1.1 (ξ₂ i).1.2 (hpos₂ i) k
  let ξ : Fin r → W := fun i =>
    if h : i.1 < r₁ then (ξ₁ ⟨i.1, h⟩).1.1 else (ξ₂ ⟨i.1 - r₁, by omega⟩).1.1
  let χ_i : Fin r → (H →* ℂˣ) := fun i => if i.1 < r₁ then χ else χ⁻¹
  have hχ_i : ∀ i, χ_i i = χ ∨ χ_i i = χ⁻¹ := fun i => by
    dsimp only [χ_i]; split_ifs <;> simp
  have hpos : ∀ i : Fin r, I_op (ξ i) = L_i (ξ i) := fun i => by
    by_cases hi : i.1 < r₁
    · simp only [ξ, hi, ↓reduceDIte]; exact hpos₁ ⟨i.1, hi⟩
    · simp only [ξ, hi, ↓reduceDIte]; exact hpos₂ ⟨i.1 - r₁, by omega⟩
  have hξ₁_mem : ∀ (i : Fin r) (h : i.1 < r₁), ξ i ∈ W₁ := fun i h => by
    simp only [ξ, h, ↓reduceDIte]; exact (ξ₁ ⟨i.1, h⟩).1.2
  have hξ₂_mem : ∀ (i : Fin r) (h : ¬ i.1 < r₁), ξ i ∈ W₂ := fun i h => by
    simp only [ξ, h, ↓reduceDIte]; exact (ξ₂ ⟨i.1 - r₁, by omega⟩).1.2
  have hcSmul_mem₁ : ∀ z u, u ∈ W₁ → cSmulOfIsom L_i z u ∈ W₁ := fun z u hu =>
    Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ (hW₁_Li u hu))
  have hcSmul_mem₂ : ∀ z v, v ∈ W₂ → cSmulOfIsom L_i z v ∈ W₂ := fun z v hv =>
    Submodule.add_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ (hW₂_Li v hv))
  refine ⟨ξ, χ_i, hχ_i, hpos, ?_, ?_⟩
  · intro i k a hπ
    by_cases hi : i.1 < r₁
    · simp only [ξ, χ_i, hi, ↓reduceDIte, ↓reduceIte]
      have h1v := congrArg Subtype.val (h1.1 ⟨i.1, hi⟩ k a hπ)
      simp only [R₁, hpos₁ ⟨i.1, hi⟩, ↓reduceDIte] at h1v
      exact h1v
    · simp only [ξ, χ_i, hi, ↓reduceDIte, ↓reduceIte]
      have h2v := congrArg Subtype.val (h2.1 ⟨i.1 - r₁, by omega⟩ k a hπ)
      simp only [R₂, hpos₂ ⟨i.1 - r₁, by omega⟩, ↓reduceDIte] at h2v
      exact h2v
  · intro i j a b
    by_cases hi : i.1 < r₁ <;> by_cases hj : j.1 < r₁
    · simp only [ξ, χ_i, hi, hj, ↓reduceDIte, ↓reduceIte]
      have hg : inner ℝ (cSmulOfIsom L_i ((χ a : ℂ)⁻¹) (ξ₁ ⟨i.1, hi⟩).1.1)
          (cSmulOfIsom L_i ((χ b : ℂ)⁻¹) (ξ₁ ⟨j.1, hj⟩).1.1) =
          if (⟨i.1, hi⟩ : Fin r₁) = ⟨j.1, hj⟩ then (χ (a⁻¹ * b) : ℂ).re else 0 :=
        h1.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ a b
      have hiff : ((⟨i.1, hi⟩ : Fin r₁) = ⟨j.1, hj⟩) ↔ i = j := by simp [Fin.ext_iff]
      rwa [if_congr hiff rfl rfl] at hg
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hij, ↓reduceIte]
      exact horth _ (hcSmul_mem₁ _ _ (hξ₁_mem i hi)) _ (hcSmul_mem₂ _ _ (hξ₂_mem j hj))
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hij, ↓reduceIte]
      rw [real_inner_comm]
      exact horth _ (hcSmul_mem₁ _ _ (hξ₁_mem j hj)) _ (hcSmul_mem₂ _ _ (hξ₂_mem i hi))
    · simp only [ξ, χ_i, hi, hj, ↓reduceDIte, ↓reduceIte]
      have hg : inner ℝ (cSmulOfIsom L_i (((χ⁻¹) a : ℂ)⁻¹) (ξ₂ ⟨i.1 - r₁, by omega⟩).1.1)
          (cSmulOfIsom L_i (((χ⁻¹) b : ℂ)⁻¹) (ξ₂ ⟨j.1 - r₁, by omega⟩).1.1) =
          if (⟨i.1 - r₁, by omega⟩ : Fin r₂) = ⟨j.1 - r₁, by omega⟩ then (χ (a⁻¹ * b) : ℂ).re else 0 :=
        h2.2 ⟨i.1 - r₁, by omega⟩ ⟨j.1 - r₁, by omega⟩ a b
      have hiff : ((⟨i.1 - r₁, by omega⟩ : Fin r₂) = ⟨j.1 - r₁, by omega⟩) ↔ i = j := by
        simp [Fin.ext_iff]; omega
      rwa [if_congr hiff rfl rfl] at hg

/-- **Real-Character Summand Direction Extraction (`sec4_real_summand_direction_extraction`):**
On a single `L_i, L_j, I_op`-invariant real summand `W₁` where `R k u = cSmulOfIsom L_i (γ k * χ(π k)) u`
on the **positive eigenspace** `{u ∈ W₁ | I_op u = L_i u}` (`TeX 2831–2842`), extracts `r`
orthonormal directions `ζ : Fin r → W` in the positive eigenspace whenever
`2 * r ≤ Module.finrank ℝ W₁` (`d_char = 1`), proving positive-space membership, right-action
equivariance, and `inner ℝ (ζ i) (ζ j) = if i = j then 1 else 0`! -/
theorem sec4_real_summand_direction_extraction
    {W H J : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [Group H] [Fintype H] [Group J]
    (W₁ : Submodule ℝ W)
    (L_i L_j I_op : W →ₗᵢ[ℝ] W)
    (hLi_sq : ∀ w, L_i (L_i w) = -w) (hLj_sq : ∀ w, L_j (L_j w) = -w)
    (hLij_anti : ∀ w, L_j (L_i w) = -(L_i (L_j w)))
    (hI_sq : ∀ w, I_op (I_op w) = -w)
    (hI_comm_i : ∀ w, L_i (I_op w) = I_op (L_i w))
    (hI_comm_j : ∀ w, L_j (I_op w) = I_op (L_j w))
    (hW₁_Li : ∀ u ∈ W₁, L_i u ∈ W₁) (hW₁_Lj : ∀ u ∈ W₁, L_j u ∈ W₁) (hW₁_I : ∀ u ∈ W₁, I_op u ∈ W₁)
    (π : J →* H) (γ : J →* ℂˣ) (χ : H →* ℂˣ)
    (_hreal : ∀ a : H, (χ a : ℂ) = 1 ∨ (χ a : ℂ) = -1)
    (R : J → W → W)
    (hR₁ : ∀ (u : W), u ∈ W₁ → I_op u = L_i u →
      ∀ k : J, R k u = cSmulOfIsom L_i ((γ k : ℂ) * (χ (π k) : ℂ)) u)
    (r : ℕ) (hr : 2 * r ≤ Module.finrank ℝ W₁) :
    ∃ ζ : Fin r → W,
      (∀ i, I_op (ζ i) = L_i (ζ i)) ∧
      (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ →
        R k (ζ i) = cSmulOfIsom L_i ((γ k : ℂ) * (χ a : ℂ)⁻¹) (ζ i)) ∧
      (∀ i j : Fin r, inner ℝ (ζ i) (ζ j) = if i = j then 1 else 0) := by
  let Li₁ := restrictLinearIsometry W₁ L_i hW₁_Li
  let Lj₁ := restrictLinearIsometry W₁ L_j hW₁_Lj
  let I₁ := restrictLinearIsometry W₁ I_op hW₁_I
  obtain ⟨dC₁, _, hdC₁_E, hdC₁_W, hReal₁, _⟩ := sec4_direction_extraction_and_gram.{0, 0, 0, 0, 0} Li₁ Lj₁ I₁
    (fun u => Subtype.ext (hLi_sq u.1)) (fun u => Subtype.ext (hLj_sq u.1))
    (fun u => Subtype.ext (hLij_anti u.1)) (fun u => Subtype.ext (hI_sq u.1))
    (fun u => Subtype.ext (hI_comm_i u.1)) (fun u => Subtype.ext (hI_comm_j u.1))
  have hr_le : r ≤ Module.finrank ℝ (LinearMap.ker (-(Li₁.toLinearMap ∘ₗ I₁.toLinearMap) - LinearMap.id)) := by
    omega
  obtain ⟨ξ₁, horth₁, _⟩ := hReal₁ r hr_le
  have hpos₁ : ∀ i : Fin r, I_op (ξ₁ i).1.1 = L_i (ξ₁ i).1.1 := fun i =>
    congrArg Subtype.val (eq_Li_of_mem_pos_ker (fun u => Subtype.ext (hLi_sq u.1)) (ξ₁ i).2)
  refine ⟨fun i => (ξ₁ i).1.1, hpos₁, fun i k a hπ => ?_, fun i j => horth₁ i j⟩
  rw [hR₁ (ξ₁ i).1.1 (ξ₁ i).1.2 (hpos₁ i) k, hπ, map_inv, Units.val_inv_eq_inv_val]

/-! ### Part 2: Explicit `r = 0` Handler & End-to-End Block 5 Wiring (`359` & `485`) -/

/-- **Explicit `r = 0` Handler (`prop64_r_zero`):**
Directly produces `Prop64LowerBoundData ρE ν χ 0` and `0 ≤ homMultiplicity` without any geometric
or slope inputs. -/
theorem prop64_r_zero
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Finite H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) :
    Prop64LowerBoundData ρE ν χ 0 ∧
    0 ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  refine ⟨Or.inr ⟨ℝ, inferInstance, inferInstance, 0, ⊤, fun p => p.1.elim0, fun i => i.elim0, 0,
    fun _ _ => by simp, fun x => ⟨1, one_pos, trivial⟩, fun i => i.elim0, fun i => i.elim0,
    fun _ _ => by simp⟩, Nat.zero_le _⟩

/-- **Block 5 Theorem 1 (`prop64_from_measured_and_slope_nonreal`, Nonreal `r × H` Branch for `359` & `485`):**
Replaces raw `(ζ, hgram, hrel)` inside `Prop64LowerBoundData` with:
- positive-space separate-summand direction extraction on orthogonal `χ` and `χ⁻¹` summands
  `W₁ ⊥ W₂` (`hR₁`, `hR₂` imposed ONLY on `I_op u = L_i u`!),
- Section 5 `g`-stage width-cost telescoping (`prop_width_cost_telescoping_full`),
- Section 6 field-of-definition `deg_coord = 1` (`prop64_field_of_def_forces_d_eq_one`, keeping
  `deg_coord` completely distinct from `d_char = 2`!),
- `k`-multiple geometric slope comparison (`TeX 3875–3883`) on the SAME `E`-linear equivariant
  point map `L_E` and extracted positive-space directions `ζ` (`prop_lower_bound_relation_limit`
  → `Eq. (6.6)`),
and concludes `deg_coord = 1`, the Section 5 width-cost bound, **`Prop64LowerBoundData ρE ν χ r`**,
AND **`r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE)`**! -/
theorem prop64_from_measured_and_slope_nonreal
    {E H W_mw W J γ_pl β_pl T_c : Type}
    [Field E] [NumberField E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [Group J] [Fintype T_c]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ)
    -- Separate `χ` and `χ⁻¹` orthogonal summands (TeX 2822–2854; `hR₁, hR₂` on positive space `I_op u = L_i u` ONLY!)
    (W₁ W₂ : Submodule ℝ W) (horth : ∀ u ∈ W₁, ∀ v ∈ W₂, inner ℝ u v = 0)
    (L_i L_j I_op : W →ₗᵢ[ℝ] W)
    (hLi_sq : ∀ w, L_i (L_i w) = -w) (hLj_sq : ∀ w, L_j (L_j w) = -w)
    (hLij_anti : ∀ w, L_j (L_i w) = -(L_i (L_j w)))
    (hI_sq : ∀ w, I_op (I_op w) = -w)
    (hI_comm_i : ∀ w, L_i (I_op w) = I_op (L_i w))
    (hI_comm_j : ∀ w, L_j (I_op w) = I_op (L_j w))
    (hW₁_Li : ∀ u ∈ W₁, L_i u ∈ W₁) (hW₁_Lj : ∀ u ∈ W₁, L_j u ∈ W₁) (hW₁_I : ∀ u ∈ W₁, I_op u ∈ W₁)
    (hW₂_Li : ∀ v ∈ W₂, L_i v ∈ W₂) (hW₂_Lj : ∀ v ∈ W₂, L_j v ∈ W₂) (hW₂_I : ∀ v ∈ W₂, I_op v ∈ W₂)
    (π : J →* H) (γ : J →* ℂˣ) (R : J → W → W)
    (hR₁ : ∀ (u : W), u ∈ W₁ → I_op u = L_i u →
      ∀ k : J, R k u = cSmulOfIsom L_i ((γ k : ℂ) * (χ (π k) : ℂ)) u)
    (hR₂ : ∀ (v : W), v ∈ W₂ → I_op v = L_i v →
      ∀ k : J, R k v = cSmulOfIsom L_i ((γ k : ℂ) * ((χ⁻¹) (π k) : ℂ)) v)
    (hdim_sum : 4 * r ≤ Module.finrank ℝ W₁ + Module.finrank ℝ W₂)
    -- Section 5 `g`-stage width-cost telescoping inputs (Eq. (5.2))
    (g d_st : ℕ) (hg : 1 ≤ g) (hd_st : g ≤ d_st)
    (A' B' : Fin g → ℝ) (hA0 : ∀ i, 0 ≤ A' i) (hB0 : ∀ i, 0 ≤ B' i)
    (hA : ∀ i, A' i ≤ (1 + 1 / (2 * (d_st : ℝ))) ^ d_st)
    (hB : ∀ i, B' i ≤ (1 + 2 / (d_st : ℝ)) ^ (2 * g * d_st))
    (C0 : T_c → ℝ) (hC0 : ∀ t, 0 ≤ C0 t) (C_minus C_plus : Fin g → T_c → ℝ)
    (hbridge0 : ∀ t, C_minus ⟨0, hg⟩ t ≤ B' ⟨0, hg⟩ * C0 t)
    (hbridge : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
      C_minus ⟨i.val + 1, hi⟩ t ≤ B' ⟨i.val + 1, hi⟩ * C_plus i t)
    (hcalib : ∀ (i : Fin g), i.val + 1 < g → ∀ (t : T_c), C_plus i t ≤ A' i * C_minus i t)
    (C_g_minus C_final η_ret ρ_plus : ℝ)
    (hjoin : C_g_minus ≤ ∑ t : T_c, C_minus ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ t)
    (hfinal : C_final ≤ A' ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ * C_g_minus + η_ret * ρ_plus)
    -- Section 6 field-of-definition `deg_coord = [P(α) : P]` inputs (TeX 3826–3850)
    (h_deg deg_coord : ℕ) (hh_deg : 1 ≤ h_deg) (hdeg_coord : 1 ≤ deg_coord)
    (π_P π_Pa : ℝ → ℝ) (C_excl : ℝ) (hC_excl : 0 ≤ C_excl)
    (hπ_top : Filter.Tendsto π_P Filter.atTop Filter.atTop)
    (hratio : Filter.Tendsto (fun x => π_Pa x / π_P x) Filter.atTop (nhds 1))
    (hlocal_deg1 : ∀ᶠ x in Filter.atTop,
      ∃ (W_x : Finset γ_pl) (P_w : γ_pl → Finset β_pl) (f : γ_pl → β_pl → ℕ) (κ : γ_pl → β_pl → ℝ),
        (∀ w ∈ W_x,
          (∀ v ∈ P_w w, 1 ≤ f w v) ∧ (∑ v ∈ P_w w, f w v = h_deg * deg_coord) ∧
          (∀ v ∈ P_w w, 0 ≤ κ w v ∧ κ w v ≤ 1) ∧ (∀ v ∈ P_w w, 1 < f w v → κ w v = 0) ∧
          (98 / 100 : ℝ) ≤ (((h_deg * deg_coord : ℕ) : ℝ)⁻¹) * ∑ v ∈ P_w w, (f w v : ℝ) * κ w v) ∧
        π_P x ≤ (h_deg : ℝ) * (W_x.card : ℝ) + C_excl ∧
        (∑ w ∈ W_x, (((P_w w).filter (fun v => f w v = 1)).card : ℝ)) ≤ π_Pa x)
    -- Section 6 equivariant point map `L_E`, order `𝒪`, and `k`-multiple slope comparison (TeX 3875–3883)
    (L_E : (Fin r × H → E) →ₗ[E] W_mw)
    (hequiv : ∀ (g : H) (v : Fin r × H → E), ρE g (L_E v) = L_E (fun p => v (p.1, g⁻¹ * p.2)))
    (𝒪 : Subring E) (h𝒪_clear : HasIntDenominators 𝒪)
    (s0 C0_rel : ℕ) (hC0_rel : 0 < C0_rel) (a2 R_star C_slope : ℝ) (ha2 : 0 < a2)
    (c : Fin r → ℝ) (hc : ∀ i, 8 * (s0 : ℝ) * (C0_rel : ℝ) * R_star < (c i) ^ 2)
    (hslope : ∀ (ξ : Fin r → W) (χ_i : Fin r → (H →* ℂˣ)),
      (∀ i, χ_i i = χ ∨ χ_i i = χ⁻¹) →
      (∀ i, I_op (ξ i) = L_i (ξ i)) →
      let ζ : Fin r × H → W := fun p => cSmulOfIsom L_i ((χ_i p.1 p.2 : ℂ)⁻¹) (ξ p.1)
      (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ → R k (ξ i) = cSmulOfIsom L_i (γ k : ℂ) (ζ (i, a))) →
      (∀ (i j : Fin r) (a b : H), inner ℝ (ζ (i, a)) (ζ (j, b)) = if i = j then (χ (a⁻¹ * b) : ℂ).re else 0) →
      ∀ (v : Fin r × H → 𝒪), L_E (fun p => (v p : E)) = 0 →
        let V := ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2
        let normSq := ‖∑ i : Fin r, ∑ a : H, (c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2
        0 < V →
        ∀ k : ℕ, 1 ≤ k →
          ∃ M_seq : ℕ → ℝ, Filter.Tendsto M_seq Filter.atTop Filter.atTop ∧
            ∀ᶠ n : ℕ in Filter.atTop,
              -2 * (s0 : ℝ) * R_star * M_seq n ≤
                -(1 / 2 : ℝ) * a2 *
                  (2 * (⌊M_seq n / (4 * (C0_rel : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ)) *
                  ((k : ℝ) ^ 2 * normSq) +
                C_slope * (2 * (⌊M_seq n / (4 * (C0_rel : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ))) :
    deg_coord = 1 ∧
    C_final ≤ Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T_c, C0 t) + η_ret * ρ_plus ∧
    Prop64LowerBoundData ρE ν χ r ∧
    r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  have hdeg1 : deg_coord = 1 :=
    prop64_field_of_def_forces_d_eq_one h_deg deg_coord hh_deg hdeg_coord π_P π_Pa C_excl hC_excl
      hπ_top hratio hlocal_deg1
  have hcost : C_final ≤ Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T_c, C0 t) + η_ret * ρ_plus :=
    prop_width_cost_telescoping_full g d_st hg hd_st A' B' hA0 hB0 hA hB C0 hC0 C_minus C_plus
      hbridge0 hbridge hcalib C_g_minus C_final η_ret ρ_plus hjoin hfinal
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨hdeg1, hcost, (prop64_r_zero ρE ν χ).1, (prop64_r_zero ρE ν χ).2⟩
  obtain ⟨ξ, χ_i, hχ_i, hpos, hR_eq, hgram⟩ := sec4_separate_summand_direction_extraction
    W₁ W₂ horth L_i L_j I_op hLi_sq hLj_sq hLij_anti hI_sq hI_comm_i hI_comm_j
    hW₁_Li hW₁_Lj hW₁_I hW₂_Li hW₂_Lj hW₂_I π γ χ R hR₁ hR₂ r hdim_sum
  let ζ : Fin r × H → W := fun p => cSmulOfIsom L_i ((χ_i p.1 p.2 : ℂ)⁻¹) (ξ p.1)
  have hrel : ∀ v : Fin r × H → 𝒪, L_E (fun p => (v p : E)) = 0 →
      ‖∑ i : Fin r, ∑ a : H, (c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2 ≤
        (8 * (s0 : ℝ) * (C0_rel : ℝ) * R_star) *
          ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2 := by
    intro v hv
    set V := ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2
    set normSq := ‖∑ i : Fin r, ∑ a : H, (c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hV0 : V = 0
    · have hall0 : ∀ (i : Fin r) (a : H), ν (v (i, a) : E) = 0 := by
        intro i a
        have h1 : ∑ a' : H, ∑ τ : E →+* ℝ, |τ (v (i, a') : E)| ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hV0 i (Finset.mem_univ i)
        have h2 : ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp
            h1 a (Finset.mem_univ a)
        have h3 : |ν (v (i, a) : E)| ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h2 ν (Finset.mem_univ ν)
        exact abs_eq_zero.mp (sq_eq_zero_iff.mp h3)
      have hnorm0 : normSq = 0 := by simp [normSq, hall0]
      rw [hnorm0, hV0, mul_zero]
    · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      exact (prop_lower_bound_relation_limit s0 C0_rel a2 R_star V normSq C_slope ha2 hV_pos
        hC0_rel (sq_nonneg _)).2 (hslope ξ χ_i hχ_i hpos hR_eq hgram v hv hV_pos)
  have hdata : Prop64LowerBoundData ρE ν χ r := by
    refine Or.inr ⟨W, inferInstance, inferInstance, L_E, 𝒪, ζ, c, 8 * (s0 : ℝ) * (C0_rel : ℝ) * R_star,
      hequiv, h𝒪_clear, hgram, hc, ?_⟩
    intro v hv
    have huniv : @Finset.univ H (Fintype.ofFinite H) = @Finset.univ H inferInstance := by
      congr 1; exact Subsingleton.elim _ _
    rw [huniv]
    exact hrel v hv
  have hmult : r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) :=
    prop_lower_bound_ekernel_to_homMultiplicity ρE ν χ L_E hequiv 𝒪 h𝒪_clear ζ hgram c
      (8 * (s0 : ℝ) * (C0_rel : ℝ) * R_star) hc hrel
  exact ⟨hdeg1, hcost, hdata, hmult⟩

/-- **Block 5 Theorem 2 (`prop64_from_measured_and_slope_real`, Real-Character `r`-Mark Branch for `359` & `485`):**
Real-character counterpart of `prop64_from_measured_and_slope_nonreal`, imposing `hR₁` ONLY on the
positive eigenspace `I_op u = L_i u` (`TeX 2831–2842`) and wiring `sec4_real_summand_direction_extraction`
(`2 * r ≤ finrank ℝ W₁`), `prop_width_cost_telescoping_full`, `prop64_field_of_def_forces_d_eq_one`,
`prop_lower_bound_relation_limit`, and `prop_lower_bound_real_char_rmark` to prove
`Prop64LowerBoundData ρE ν χ r` AND `r ≤ homMultiplicity`. -/
theorem prop64_from_measured_and_slope_real
    {E H W_mw W J γ_pl β_pl T_c : Type}
    [Field E] [NumberField E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [Group J] [Fintype T_c]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ)
    (hreal : ∀ a : H, (χ a : ℂ) = 1 ∨ (χ a : ℂ) = -1) (r : ℕ)
    (W₁ : Submodule ℝ W) (L_i L_j I_op : W →ₗᵢ[ℝ] W)
    (hLi_sq : ∀ w, L_i (L_i w) = -w) (hLj_sq : ∀ w, L_j (L_j w) = -w)
    (hLij_anti : ∀ w, L_j (L_i w) = -(L_i (L_j w)))
    (hI_sq : ∀ w, I_op (I_op w) = -w)
    (hI_comm_i : ∀ w, L_i (I_op w) = I_op (L_i w))
    (hI_comm_j : ∀ w, L_j (I_op w) = I_op (L_j w))
    (hW₁_Li : ∀ u ∈ W₁, L_i u ∈ W₁) (hW₁_Lj : ∀ u ∈ W₁, L_j u ∈ W₁) (hW₁_I : ∀ u ∈ W₁, I_op u ∈ W₁)
    (π : J →* H) (γ : J →* ℂˣ) (R : J → W → W)
    (hR₁ : ∀ (u : W), u ∈ W₁ → I_op u = L_i u →
      ∀ k : J, R k u = cSmulOfIsom L_i ((γ k : ℂ) * (χ (π k) : ℂ)) u)
    (hdim_W₁ : 2 * r ≤ Module.finrank ℝ W₁)
    (g d_st : ℕ) (hg : 1 ≤ g) (hd_st : g ≤ d_st)
    (A' B' : Fin g → ℝ) (hA0 : ∀ i, 0 ≤ A' i) (hB0 : ∀ i, 0 ≤ B' i)
    (hA : ∀ i, A' i ≤ (1 + 1 / (2 * (d_st : ℝ))) ^ d_st)
    (hB : ∀ i, B' i ≤ (1 + 2 / (d_st : ℝ)) ^ (2 * g * d_st))
    (C0 : T_c → ℝ) (hC0 : ∀ t, 0 ≤ C0 t) (C_minus C_plus : Fin g → T_c → ℝ)
    (hbridge0 : ∀ t, C_minus ⟨0, hg⟩ t ≤ B' ⟨0, hg⟩ * C0 t)
    (hbridge : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
      C_minus ⟨i.val + 1, hi⟩ t ≤ B' ⟨i.val + 1, hi⟩ * C_plus i t)
    (hcalib : ∀ (i : Fin g), i.val + 1 < g → ∀ (t : T_c), C_plus i t ≤ A' i * C_minus i t)
    (C_g_minus C_final η_ret ρ_plus : ℝ)
    (hjoin : C_g_minus ≤ ∑ t : T_c, C_minus ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ t)
    (hfinal : C_final ≤ A' ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ * C_g_minus + η_ret * ρ_plus)
    (h_deg deg_coord : ℕ) (hh_deg : 1 ≤ h_deg) (hdeg_coord : 1 ≤ deg_coord)
    (π_P π_Pa : ℝ → ℝ) (C_excl : ℝ) (hC_excl : 0 ≤ C_excl)
    (hπ_top : Filter.Tendsto π_P Filter.atTop Filter.atTop)
    (hratio : Filter.Tendsto (fun x => π_Pa x / π_P x) Filter.atTop (nhds 1))
    (hlocal_deg1 : ∀ᶠ x in Filter.atTop,
      ∃ (W_x : Finset γ_pl) (P_w : γ_pl → Finset β_pl) (f : γ_pl → β_pl → ℕ) (κ : γ_pl → β_pl → ℝ),
        (∀ w ∈ W_x,
          (∀ v ∈ P_w w, 1 ≤ f w v) ∧ (∑ v ∈ P_w w, f w v = h_deg * deg_coord) ∧
          (∀ v ∈ P_w w, 0 ≤ κ w v ∧ κ w v ≤ 1) ∧ (∀ v ∈ P_w w, 1 < f w v → κ w v = 0) ∧
          (98 / 100 : ℝ) ≤ (((h_deg * deg_coord : ℕ) : ℝ)⁻¹) * ∑ v ∈ P_w w, (f w v : ℝ) * κ w v) ∧
        π_P x ≤ (h_deg : ℝ) * (W_x.card : ℝ) + C_excl ∧
        (∑ w ∈ W_x, (((P_w w).filter (fun v => f w v = 1)).card : ℝ)) ≤ π_Pa x)
    (L_E : (Fin r → E) →ₗ[E] W_mw)
    (heigen : ∀ (g : H) (w : Fin r → E),
      ((χ g : ℂ) = 1 → ρE g (L_E w) = L_E w) ∧ ((χ g : ℂ) = -1 → ρE g (L_E w) = -L_E w))
    (𝒪 : Subring E) (h𝒪_clear : HasIntDenominators 𝒪)
    (s0 C0_rel : ℕ) (hC0_rel : 0 < C0_rel) (a2 R_star C_slope : ℝ) (ha2 : 0 < a2)
    (c : Fin r → ℝ) (hc : ∀ i, 8 * (s0 : ℝ) * (C0_rel : ℝ) * R_star < (c i) ^ 2)
    (hslope : ∀ (ζ : Fin r → W),
      (∀ i, I_op (ζ i) = L_i (ζ i)) →
      (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ →
        R k (ζ i) = cSmulOfIsom L_i ((γ k : ℂ) * (χ a : ℂ)⁻¹) (ζ i)) →
      (∀ i j : Fin r, inner ℝ (ζ i) (ζ j) = if i = j then 1 else 0) →
      ∀ (v : Fin r → 𝒪), L_E (fun i => (v i : E)) = 0 →
        let V := ∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i : E)| ^ 2
        let normSq := ‖∑ i : Fin r, (c i * ν (v i : E)) • ζ i‖ ^ 2
        0 < V →
        ∀ k : ℕ, 1 ≤ k →
          ∃ M_seq : ℕ → ℝ, Filter.Tendsto M_seq Filter.atTop Filter.atTop ∧
            ∀ᶠ n : ℕ in Filter.atTop,
              -2 * (s0 : ℝ) * R_star * M_seq n ≤
                -(1 / 2 : ℝ) * a2 *
                  (2 * (⌊M_seq n / (4 * (C0_rel : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ)) *
                  ((k : ℝ) ^ 2 * normSq) +
                C_slope * (2 * (⌊M_seq n / (4 * (C0_rel : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ))) :
    deg_coord = 1 ∧
    C_final ≤ Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T_c, C0 t) + η_ret * ρ_plus ∧
    Prop64LowerBoundData ρE ν χ r ∧
    r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  have hdeg1 : deg_coord = 1 :=
    prop64_field_of_def_forces_d_eq_one h_deg deg_coord hh_deg hdeg_coord π_P π_Pa C_excl hC_excl
      hπ_top hratio hlocal_deg1
  have hcost : C_final ≤ Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T_c, C0 t) + η_ret * ρ_plus :=
    prop_width_cost_telescoping_full g d_st hg hd_st A' B' hA0 hB0 hA hB C0 hC0 C_minus C_plus
      hbridge0 hbridge hcalib C_g_minus C_final η_ret ρ_plus hjoin hfinal
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨hdeg1, hcost, (prop64_r_zero ρE ν χ).1, (prop64_r_zero ρE ν χ).2⟩
  obtain ⟨ζ, hpos, hR_eq, hgram⟩ := sec4_real_summand_direction_extraction
    W₁ L_i L_j I_op hLi_sq hLj_sq hLij_anti hI_sq hI_comm_i hI_comm_j
    hW₁_Li hW₁_Lj hW₁_I π γ χ hreal R hR₁ r hdim_W₁
  have hrel : ∀ v : Fin r → 𝒪, L_E (fun i => (v i : E)) = 0 →
      ‖∑ i : Fin r, (c i * ν (v i : E)) • ζ i‖ ^ 2 ≤
        (8 * (s0 : ℝ) * (C0_rel : ℝ) * R_star) *
          ∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i : E)| ^ 2 := by
    intro v hv
    set V := ∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i : E)| ^ 2
    set normSq := ‖∑ i : Fin r, (c i * ν (v i : E)) • ζ i‖ ^ 2
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hV0 : V = 0
    · have hall0 : ∀ i : Fin r, ν (v i : E) = 0 := by
        intro i
        have h1 : ∑ τ : E →+* ℝ, |τ (v i : E)| ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp
            hV0 i (Finset.mem_univ i)
        have h2 : |ν (v i : E)| ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 ν (Finset.mem_univ ν)
        exact abs_eq_zero.mp (sq_eq_zero_iff.mp h2)
      have hnorm0 : normSq = 0 := by simp [normSq, hall0]
      rw [hnorm0, hV0, mul_zero]
    · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      exact (prop_lower_bound_relation_limit s0 C0_rel a2 R_star V normSq C_slope ha2 hV_pos
        hC0_rel (sq_nonneg _)).2 (hslope ζ hpos hR_eq hgram v hv hV_pos)
  have hdata : Prop64LowerBoundData ρE ν χ r :=
    Or.inl ⟨hreal, W, inferInstance, inferInstance, L_E, 𝒪, ζ, c, 8 * (s0 : ℝ) * (C0_rel : ℝ) * R_star,
      heigen, h𝒪_clear, hgram, hc, hrel⟩
  have hmult : r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) :=
    prop_lower_bound_real_char_rmark ρE ν χ hreal L_E heigen 𝒪 h𝒪_clear ζ hgram c
      (8 * (s0 : ℝ) * (C0_rel : ℝ) * R_star) hc hrel
  exact ⟨hdeg1, hcost, hdata, hmult⟩

end BSDArtinCMRM.Proofs
