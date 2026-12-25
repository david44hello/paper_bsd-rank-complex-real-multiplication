-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.CalibrationDefs
public import BSDArtinCMRM.Proofs.CalibrationRetention
public import BSDArtinCMRM.Proofs.BlockVolumeGerm
public import BSDArtinCMRM.Proofs.DirectionExtraction
public import BSDArtinCMRM.Proofs.MixedExchangeAndNef
public import BSDArtinCMRM.Proofs.GeometricSupportArithmetic
public import BSDArtinCMRM.Proofs.SpreadingAndLift

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Matrix Classical

/-! ### Consolidated Section 3–6 Substep Wrappers (`SectionSubstepWrappers.lean`)

Bundles the pure-Mathlib Section 3–6 substep theorems into **9 concise,
comparator-ready top-level theorems** referencing ONLY Mathlib and `BSDArtinCMRM.Defs.*`. -/

/-- **1. Section 4.1 (`Lemma 4.1`, `sc:action`, `TeX 1835–1860`):**
Choquet level-set characterization, subadditivity, charged `L(w Z) ≤ L(Z) + M L(w)`, and
uncharged class-event weight & convex interpolation bounds. -/
theorem sec4_choquet_submodular_and_class_bounds_proof
    {α : Type*} [Fintype α] [DecidableEq α] {c : Finset α → ℝ} (hc : IsSubmodularCost c) :
    (∀ (Z : α → ℝ) (π : Fin (Fintype.card α) ≃ α), Antitone (Z ∘ π) →
      choquetIntegral c Z =
        ∑ k : Fin (Fintype.card α), choquetGap Z π k * c (choquetPrefixSet π (k.1 + 1))) ∧
    (∀ Z₁ Z₂ : α → ℝ,
      choquetIntegral c (fun a => Z₁ a + Z₂ a) ≤ choquetIntegral c Z₁ + choquetIntegral c Z₂) ∧
    (∀ (Z w : α → ℝ) (M : ℝ),
      (∀ a, 0 ≤ Z a) → (∀ a, Z a ≤ M) → 0 ≤ M → (∀ a, 0 ≤ w a) → (∀ a, w a ≤ 1) →
      choquetIntegral c (fun a => w a * Z a) ≤ choquetIntegral c Z + M * choquetIntegral c w) ∧
    (∀ (Z w : α → ℝ), (∀ a, 0 ≤ Z a) → (∀ a, 0 ≤ w a) → (∀ a, w a ≤ 1) →
      (∀ r : ℝ, let A := Finset.univ.filter fun a : α => r < w a; c A + c Aᶜ = c Finset.univ) →
      choquetIntegral c (fun a => w a * Z a) ≤ choquetIntegral c Z) ∧
    (∀ {ι : Type*} [Fintype ι] (w Z : ι → α → ℝ),
      (∀ v a, 0 ≤ Z v a) → (∀ v a, 0 ≤ w v a) → (∀ v a, w v a ≤ 1) →
      (∀ v (r : ℝ), let A := Finset.univ.filter fun a : α => r < w v a;
        c A + c Aᶜ = c Finset.univ) →
      choquetIntegral c (fun a => ∑ v : ι, w v a * Z v a) ≤ ∑ v : ι, choquetIntegral c (Z v)) :=
  ⟨fun Z _ hπ => choquetIntegral_eq_levelSum hc Z hπ,
   fun Z₁ Z₂ => choquetIntegral_add_le Z₁ Z₂,
   fun _ _ _ hZ0 hZM hM hw0 hw1 => choquetIntegral_mul_weight_le hc hZ0 hZM hM hw0 hw1,
   fun _ _ hZ0 hw0 hw1 hcl => choquetIntegral_mul_class_weight_le hc hZ0 hw0 hw1 hcl,
   fun w Z hZ0 hw0 hw1 hcl => choquetIntegral_class_convex_interp_le hc w Z hZ0 hw0 hw1 hcl⟩

/-- **2. Sections 5.1–5.3 (`Eq. (5.1)`, `Lemmas 5.2–5.3`, `TeX 2974–3155`):**
Lattice submodular mask bound, vertical calibration det `b n`, rank-1 domination rigidity,
ambient ratio, and saturated-quotient / primal-dual retention bound. -/
theorem sec5_calibration_and_retention_bounds_proof :
    (∀ {L : Type*} [Lattice L] (f : L → ℝ),
      (∀ X, 0 ≤ f X) → (∀ X Y, f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y) →
      ∀ X M : L, f (X ⊓ M) ≤ f X + f M - f (X ⊔ M) ∧ f (X ⊓ M) ≤ f X + f M) ∧
    (∀ (n b s : ℝ), s ^ 2 = 1 →
      Matrix.det (n • Matrix.vecMulVec ![1, s] ![1, s] + b • Matrix.vecMulVec ![1, 0] ![1, 0]) =
        b * n) ∧
    (∀ (ϱ : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ), P 0 1 = P 1 0 →
      (∀ v : Fin 2 → ℝ, 0 ≤ dotProduct v (P.mulVec v)) →
      (∀ v : Fin 2 → ℝ,
        dotProduct v (P.mulVec v) ≤ dotProduct v ((calibrationRank1Matrix ϱ).mulVec v)) →
      P.mulVec ![1, -ϱ] = 0 ∧ P = P 1 1 • calibrationRank1Matrix ϱ ∧
      (P 1 1 = 1 → ∀ a c : ℝ, dotProduct ![a, c] (P.mulVec ![a, c]) = (ϱ * a + c) ^ 2)) ∧
    (∀ (f_new f_old n K_passive a c b β δ : ℝ),
      f_new ≤ n * f_old → 0 < K_passive → 0 < a → 0 < c → 0 < b + β → 0 < c + δ →
      f_new / (K_passive * (a * c)) ≤
        (n * (b + β) * (c + δ) / (a * c)) * (f_old / (K_passive * ((b + β) * (c + δ))))) ∧
    (∀ (degS degS' degL degL' degQ degQ' degDual degDual' A B : ℝ),
      degQ = degS - degL → degQ' = degS' - degL' → degS' = degS → degL ≤ degL' →
      -degDual = degQ → -degDual' = degQ' → 0 < A → (-degDual) / A ≤ B →
      degQ' ≤ degQ ∧ (-degDual') / A ≤ B) :=
  ⟨fun f hnn hsub X M => sec5_cost_mask_inter_le f hnn hsub X M,
   fun n b s hs => lem_calibration_vertical_matrix_det n b s hs,
   fun ϱ P hsym hpsd hdom => lem_calibration_rank1_domination ϱ P hsym hpsd hdom,
   fun _ _ _ _ _ _ _ _ _ hf hK ha hc hbβ hcδ =>
     lem_calibration_ambient_ratio hf hK ha hc hbβ hcδ,
   fun _ _ _ _ _ _ _ _ _ _ hQ hQ' hS hL hd hd' hA hb =>
     ⟨lem_retain_saturated_quotient_deg hQ hQ' hS hL,
      lem_retain_cost_upper_bound hQ hQ' hS hL hd hd' hA hb⟩⟩

/-- **3. Section 4.4 (`Lemma 4.3`, `sc:volume`, `TeX 2170–2269`):**
Schur block-probe det, probe germ derivative, rank-1 `det` + `iteratedDeriv` `fallingFact` →
`α ∈ ℕ₊`, Gronwall zero-propagation, and column-attachment PD splitting. -/
theorem lem_block_volume_germ_and_gronwall_proof :
    (∀ {m q : ℕ} (u : Fin m → ℝ) (D : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin m) (Fin q) ℝ)
        (v t b : ℝ), 1 + v * t / b ≠ 0 →
      Matrix.det (Matrix.fromBlocks (1 + Matrix.diagonal u * D) (Matrix.diagonal u * X)
          (v • Xᵀ) ((1 + v * t / b) • (1 : Matrix (Fin q) (Fin q) ℝ))) =
        (1 + v * t / b) ^ q *
          Matrix.det (1 + Matrix.diagonal u * (D - (v / (1 + v * t / b)) • (X * Xᵀ)))) ∧
    (∀ {ι : Type*} (F : Matrix ι ι ℝ → ℝ) (D H : Matrix ι ι ℝ) (t b dH : ℝ), b ≠ 0 →
      HasDerivAt (fun s : ℝ => F (D - s • H)) (-dH) 0 →
      HasDerivAt (fun v : ℝ => (1 + v * t / b) ^ b * F (D - (v / (1 + v * t / b)) • H))
        (t * F D - dH) 0) ∧
    (∀ {m : ℕ} (u : Fin m → ℝ),
      Matrix.det (1 + Matrix.diagonal u * Matrix.of (fun _ _ : Fin m => (1 : ℝ))) =
        1 + ∑ i : Fin m, u i) ∧
    (∀ (α : ℝ) (m : ℕ), iteratedDeriv m (fun x : ℝ => (1 + x) ^ α) 0 = fallingFact α m) ∧
    (∀ (α : ℝ), 0 < α → (∀ m : ℕ, 0 ≤ iteratedDeriv m (fun x : ℝ => (1 + x) ^ α) 0) →
      ∃ k : ℕ, 0 < k ∧ α = (k : ℝ)) ∧
    (∀ (g : ℝ → ℝ) (a b C : ℝ), a ≤ b →
      ContinuousOn g (Set.Icc a b) → DifferentiableOn ℝ g (Set.Ioo a b) →
      (∀ s ∈ Set.Icc a b, 0 ≤ g s) → g a = 0 → (∀ s ∈ Set.Ioo a b, deriv g s ≤ C * g s) →
      ∀ s ∈ Set.Icc a b, g s = 0) ∧
    (∀ {m q : ℕ} (A : Matrix (Fin m × Fin q) (Fin m × Fin q) ℝ)
        (C : Fin m → Matrix (Fin q) (Fin q) ℝ) (δ u lam₀ : ℝ),
      0 < δ → (∀ x, lam₀ * dotProduct x x ≤ dotProduct x (A.mulVec x)) →
      δ < lam₀ → δ⁻¹ * ∑ i : Fin m, ∑ r : Fin q, ∑ s : Fin q, (C i r s) ^ 2 < u →
      let C_col : Matrix (Fin m × Fin q) (Fin q) ℝ := Matrix.of fun p j => C p.1 p.2 j
      ∀ w : (Fin m × Fin q) ⊕ Fin q → ℝ, w ≠ 0 →
        0 < dotProduct w ((Matrix.fromBlocks A C_col C_colᵀ (u • 1)).mulVec w)) :=
  ⟨fun u D X v t b hden => lem_schur_block_det_probe u D X v t b hden,
   fun F D H t b dH hb hF => lem_germ_probe_deriv F D H t b dH hb hF,
   fun u => lem_rank1_all_ones_det u,
   fun α m => lem_rpow_iterated_deriv_at_zero α m,
   fun α hα hnn => lem_rank1_nonneg_forces_nat_pos α hα hnn,
   fun _ _ _ _ hab hc hd hnn ha hder => lem_gronwall_zero_propagation hab hc hd hnn ha hder,
   fun A C δ u lam₀ hδ hA hδl hu w hw =>
     ((lem_schur_column_attachment_split A C δ u hδ).2.2 lam₀ hA hδl hu w hw).2⟩

/-- **4. Section 4.4 (`Lemma 4.5`, `sc:probe-lemma`, `TeX 2453–2456`, `2515–2526`):**
Two-presentation Schur limit `1 - (2/(1+s)) R_j R_jᵀ → X⁻¹` and collected-residual cross-term
cancellation, conditional pivot `r' ε / (r' + ε)`, covariance increment `r'⁻¹ C Cᵀ`, and det
scaling `(r')^{-(b d)}`. -/
theorem lem_probe_presentation_and_residual_proof :
    (∀ {n k : ℕ} (R_j : Matrix (Fin n) (Fin k) ℝ) (X_inv : Matrix (Fin n) (Fin n) ℝ),
      R_j * R_jᵀ = 1 - X_inv →
      (∀ s : ℝ, 1 + s ≠ 0 →
        (1 : Matrix (Fin n) (Fin n) ℝ) - (2 / (1 + s)) • (R_j * R_jᵀ) =
          X_inv + ((s - 1) / (1 + s)) • (1 - X_inv)) ∧
      (∀ a b : Fin n, Filter.Tendsto (fun s : ℝ =>
          ((1 : Matrix (Fin n) (Fin n) ℝ) - (2 / (1 + s)) • (R_j * R_jᵀ)) a b)
        (nhds 1) (nhds (X_inv a b)))) ∧
    (∀ {p q : ℕ}, 0 < q → ∀ (b d : ℕ) (δ : ℝ), δ ≠ 0 → 0 < 1 - δ ^ 2 →
      ∀ (C : Matrix (Fin p) (Fin q) ℝ) (U_N : Matrix (Fin q) (Fin q) ℝ),
        let ε : ℝ := δ ^ 2; let r' : ℝ := 1 - ε
        (r' + ε) - r' * r'⁻¹ * r' = ε ∧ r' - r' * (r' + ε)⁻¹ * r' = r' * ε / (r' + ε) ∧
        C * U_Nᵀ + (r'⁻¹ : ℝ) • (C * ((-r') • U_Nᵀ)) = 0 ∧
        C * (r'⁻¹ • (1 : Matrix (Fin q) (Fin q) ℝ)) * Cᵀ = r'⁻¹ • (C * Cᵀ) ∧
        ((Matrix.det (r' • (1 : Matrix (Fin q) (Fin q) ℝ))) ^ ((b : ℝ) / (q : ℝ))) ^ (-(d : ℝ)) =
          r' ^ (-((b : ℝ) * (d : ℝ)))) :=
  ⟨fun R_j X_inv hR => lem_probe_two_presentation_limit R_j X_inv hR,
   fun hq b d δ hδ hr' C U_N => lem_probe_collected_residual hq b d δ hδ hr' C U_N⟩

/-- **5. Section 4.5 (`sc:count`, `Eq. (4.6)` `sc:gram`, `TeX 2796–2858`):**
Central idempotent `L²` norm, block dim lower bound, and `E_+` real & complex orthonormal
direction extraction proving BOTH equivariance and the Gram law `Eq. (4.6)`. -/
theorem sec4_direction_extraction_eq46_proof :
    (∀ {U : Type*} [Group U] [Fintype U] (s : ℝ), s ≠ 0 →
      ∀ (τ : U → ℝ), τ 1 = 1 → (∀ u : U, s * τ u⁻¹ = s * τ u) →
      (∀ x : U, ((Fintype.card U : ℝ)⁻¹) * ∑ y : U, (s * τ y) * (s * τ (y⁻¹ * x)) = s * τ x) →
      s * (((Fintype.card U : ℝ)⁻¹) * ∑ u : U, (τ u) ^ 2) = 1) ∧
    (∀ {ι : Type*} [Fintype ι] (dimW b τ : ι → ℝ),
      (∀ i, 0 ≤ τ i) → (∀ i, 4 * b i ≤ dimW i) →
      4 * ∑ i : ι, b i * τ i ≤ ∑ i : ι, dimW i * τ i) ∧
    (∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
        (L_i L_j I_op : W →ₗᵢ[ℝ] W),
      (∀ w, L_i (L_i w) = -w) → (∀ w, L_j (L_j w) = -w) →
      (∀ w, L_j (L_i w) = -(L_i (L_j w))) → (∀ w, I_op (I_op w) = -w) →
      (∀ w, L_i (I_op w) = I_op (L_i w)) → (∀ w, L_j (I_op w) = I_op (L_j w)) →
      let cSmul : ℂ → W → W := fun z w => z.re • w + z.im • L_i w
      let E_plus : Submodule ℝ W :=
        LinearMap.ker (-(L_i.toLinearMap ∘ₗ I_op.toLinearMap) - LinearMap.id)
      ∃ dC : ℕ, (∀ w ∈ E_plus, L_i w ∈ E_plus) ∧
        2 * dC = Module.finrank ℝ E_plus ∧ 4 * dC = Module.finrank ℝ W ∧
        (∀ r : ℕ, r ≤ Module.finrank ℝ E_plus → ∃ ξ : Fin r → E_plus,
          (∀ i j : Fin r, inner ℝ (ξ i : W) (ξ j : W) = if i = j then 1 else 0) ∧
          (∀ {H J : Type*} [Group H] [Fintype H] [Group J]
              (π : J →* H) (γ : J →* ℂˣ) (χ : H →* ℂˣ)
              (_ : ∀ a : H, (χ a : ℂ) = 1 ∨ (χ a : ℂ) = -1) (R : J → W → W)
              (_ : ∀ (i : Fin r) (k : J),
                R k (ξ i : W) = cSmul ((γ k : ℂ) * (χ (π k) : ℂ)) (ξ i : W)),
            let ζ : Fin r → H → W := fun i a => cSmul ((χ a : ℂ)⁻¹) (ξ i : W)
            (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ → R k (ξ i : W) = cSmul (γ k : ℂ) (ζ i a)) ∧
            (∀ (i j : Fin r) (a b : H),
              inner ℝ (ζ i a) (ζ j b) = if i = j then (χ (a⁻¹ * b) : ℂ).re else 0))) ∧
        (∀ r : ℕ, r ≤ dC → ∃ ξ : Fin r → E_plus,
          (∀ (i j : Fin r) (z₁ z₂ : ℂ),
            inner ℝ (cSmul z₁ (ξ i : W)) (cSmul z₂ (ξ j : W)) =
              if i = j then (z₁ * star z₂).re else 0) ∧
          (∀ {H J : Type*} [Group H] [Fintype H] [Group J]
              (π : J →* H) (γ : J →* ℂˣ) (χ : H →* ℂˣ)
              (χ_i : Fin r → (H →* ℂˣ)) (_ : ∀ i, χ_i i = χ ∨ χ_i i = χ⁻¹) (R : J → W → W)
              (_ : ∀ (i : Fin r) (k : J),
                R k (ξ i : W) = cSmul ((γ k : ℂ) * (χ_i i (π k) : ℂ)) (ξ i : W)),
            let ζ : Fin r → H → W := fun i a => cSmul ((χ_i i a : ℂ)⁻¹) (ξ i : W)
            (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ → R k (ξ i : W) = cSmul (γ k : ℂ) (ζ i a)) ∧
            (∀ (i j : Fin r) (a b : H),
              inner ℝ (ζ i a) (ζ j b) = if i = j then (χ (a⁻¹ * b) : ℂ).re else 0)))) :=
  ⟨fun s hs τ h1 hsym hidem => sec4_central_idempotent_l2_norm s hs τ h1 hsym hidem,
   fun dimW b τ hτ hdim => sec4_block_dim_lower_bound dimW b τ hτ hdim,
   fun L_i L_j I_op h1 h2 h3 h4 h5 h6 =>
     sec4_direction_extraction_and_gram L_i L_j I_op h1 h2 h3 h4 h5 h6⟩

/-- **6. Sections 4.2, 4.4, 4.5 (`Lemmas 4.2, 4.4, 4.7`):**
CM trace polarization & `j S¹` squaring to `-1`, spreading isometry Schur det, resolvent
derivative `D_j'(s) = -A_j G_s^{-2} A_jᵀ`, Jacobi `log det` derivative & telescoping, and
real-multiplier cosine translate `2 n cos θ = c`. -/
theorem lem_lift_spreading_and_joint_cosine_proof :
    (∀ {K M : Type*} [Field K] [Field M] [Algebra K M], (2 : K) ≠ 0 →
      ∀ (conjM : M ≃ₐ[K] M), (∀ x, conjM (conjM x) = x) → ∀ (δ : M), conjM δ = -δ →
      let ω : M → M → K := fun x y => Algebra.trace K M (δ * x * conjM y)
      (∀ x y, ω y x = -ω x y) ∧ (∀ x, ω x x = 0) ∧ (∀ x y, ω (conjM x) (conjM y) = -ω x y)) ∧
    (∀ (a b u v : ℝ), a ^ 2 + b ^ 2 = 1 →
      let q : Quaternion ℝ := (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨a, b, 0, 0⟩
      q * q = -1 ∧ q⁻¹ = -q ∧ q * (⟨u, v, 0, 0⟩ : Quaternion ℝ) * q⁻¹ = ⟨u, -v, 0, 0⟩) ∧
    (∀ {m n r : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (B' : Matrix (Fin m) (Fin r) ℝ)
        (C : Matrix (Fin r) (Fin r) ℝ), IsUnit C.det →
      ∀ (U0 : Matrix (Fin n) (Fin r) ℝ), U0ᵀ * U0 = 1 →
      (Matrix.fromBlocks D (B' * U0ᵀ) (U0 * B'ᵀ) (1 + U0 * (C - 1) * U0ᵀ)).det =
        C.det * (D - B' * C⁻¹ * B'ᵀ).det) ∧
    (∀ {m r : ℕ} (K0 : Matrix (Fin r) (Fin r) ℝ) (D0 : Matrix (Fin m) (Fin m) ℝ)
        (A : Matrix (Fin m) (Fin r) ℝ) (s : ℝ), IsUnit (1 + s • K0).det →
      let Gs := 1 + s • K0
      HasDerivAt (fun t : ℝ => (1 + t • K0)⁻¹) (-(Gs⁻¹ * K0 * Gs⁻¹)) s ∧
      HasDerivAt (fun t : ℝ => D0 - t • (A * (1 + t • K0)⁻¹ * Aᵀ))
        (-(A * Gs⁻¹ * Gs⁻¹ * Aᵀ)) s) ∧
    (∀ {r : ℕ} (K0 : Matrix (Fin r) (Fin r) ℝ) (s : ℝ), IsUnit (1 + s • K0).det →
      HasDerivAt (fun t : ℝ => Real.log (1 + t • K0).det) (Matrix.trace K0) 0 ∧
      HasDerivAt (fun t : ℝ => Real.log (1 + t • K0).det) (Matrix.trace (K0 * (1 + s • K0)⁻¹)) s) ∧
    (∀ {k : ℕ} (W : ℕ → ℝ → ℝ) (m err : Fin k → ℝ), ∑ j : Fin k, m j = 1 →
      (∀ (j : Fin k) (t : ℝ), |W (j.1 + 1) t - W j.1 (t + m j)| ≤ err j) →
      |W k 0 - W 0 1| ≤ ∑ j : Fin k, err j) ∧
    (∀ c : ℝ, ∃ (n : ℕ) (θ : ℝ), 1 ≤ n ∧ 2 * (n : ℝ) * Real.cos θ = c ∧
      (n : ℕ) • (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) =
        (c : ℂ)) :=
  ⟨fun h2 conjM hinv δ hδ => lem_cm_trace_alternating_conj_flip h2 conjM hinv δ hδ,
   fun a b u v hu => lem_quaternion_jS1_square_neg_one a b u v hu,
   fun D B' C hC U0 hU => (lem_spread_isometry_schur_det D B' C hC U0 hU).2.2.2.1,
   fun K0 D0 A s hs => lem_spread_resolvent_deriv K0 D0 A s hs,
   fun K0 s hs =>
     let h := lem_spread_log_det_deriv_and_telescope K0 s hs 0 0 1 one_ne_zero
       (k := 1) (fun _ _ => 0) (fun _ => 1) (fun _ => 0) (by simp) (by simp)
     ⟨h.1, h.2.2.1⟩,
   fun W m err hm hst =>
     (lem_spread_log_det_deriv_and_telescope (r := 0) (Matrix.of fun i => i.elim0) 0
       (by simp) 0 0 1 one_ne_zero W m err hm hst).2.2.2.2,
   fun c => lem_joint_real_multiplier_cosine c⟩

/-- **7. Section 3 (`Lemma 3.2`, `lem:primitive-all`, `TeX 964–987`):**
Conjugate order symmetry `r_{ν, χ} = r_{ν, χ̄}` and uniform `O(a + 1)` Artin + monodromy
log-conductor bound. -/
theorem lem_primitive_order_and_conductor_proof :
    (∀ (L_chi L_chibar : ℂ → ℂ) (A : ℝ), 0 < A → ∀ (n : ℕ) (ε : ℂ), ‖ε‖ = 1 →
      AnalyticAt ℂ L_chi 1 → AnalyticAt ℂ L_chibar 1 →
      (∀ᶠ s in nhds (1 : ℂ),
        (A : ℂ) ^ (s / 2) * gammaC s ^ n * L_chi s =
          ε * ((A : ℂ) ^ ((2 - s) / 2) * gammaC (2 - s) ^ n * L_chibar (2 - s))) →
      analyticOrderAt L_chi 1 = analyticOrderAt L_chibar 1 ∧
      (analyticOrderAt L_chi 1 ≠ ⊤ →
        analyticOrderAt L_chibar 1 ≠ ⊤ ∧
        analyticOrderNatAt L_chi 1 = analyticOrderNatAt L_chibar 1)) ∧
    (∀ {K G V : Type*} [Field K] [Group G] [Finite G]
        [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        {k : ℕ} (I0 : Subgroup G) (I : Fin (k + 1) → Subgroup G), (∀ i, I i ≤ I0) →
      ∀ (ρ : G →* (V →ₗ[K] V)) (N : V →ₗ[K] V) (a : ℕ), Module.finrank K V = a + 1 →
      let w : Fin (k + 1) → ℝ := fun i => (Nat.card (I i) : ℝ) / (Nat.card I0 : ℝ)
      let Vinv : Subgroup G → Submodule K V := fun H => ⨅ g ∈ H, LinearMap.ker (ρ g - LinearMap.id)
      (∑ i : Fin (k + 1), w i * ((Module.finrank K V - Module.finrank K (Vinv (I i)) : ℕ) : ℝ)) +
        ((Module.finrank K (Vinv I0) - Module.finrank K ↥(Vinv I0 ⊓ LinearMap.ker N) : ℕ) : ℝ) ≤
        ((∑ i : Fin (k + 1), w i) + 1) * ((a + 1 : ℕ) : ℝ)) ∧
    (∀ {ι : Type*} (S : Finset ι) (log_q K_local c_local : ι → ℝ) (a : ℕ),
      (∀ v ∈ S, 0 ≤ log_q v) → (∀ v ∈ S, c_local v ≤ K_local v * ((a + 1 : ℕ) : ℝ)) →
      ∑ v ∈ S, log_q v * c_local v ≤ (∑ v ∈ S, log_q v * K_local v) * ((a + 1 : ℕ) : ℝ)) :=
  ⟨fun L1 L2 A hA n ε hε h1 h2 hfe => lem_primitive_order_conj_eq L1 L2 A hA n ε hε h1 h2 hfe,
   fun I0 I hle ρ N a hdim => (lem_artin_conductor_linear_in_dim I0 I hle ρ N a hdim).2.2.2,
   fun S lq Kl cl a hl hc => lem_artin_log_conductor_uniform_bound S lq Kl cl a hl hc⟩

/-- **8. Section 3 (`Lemma 3.4` & `Proposition 3.5`, `TeX 1213–1560`):**
Dyadic ampleness params, moving real clocks & `Eq. (3.8)` entry ratio, `a_n √q`, `3×3` shear
conjugacy, repeat-marker invariance & baseline saving, and Dirichlet path-resistance + midpoint
sandwich. -/
theorem prop_mixed_dyadic_exchange_and_resistance_proof :
    (∀ {d : ℕ} (ω b r : Fin d → ℝ) (t g δ' s : ℝ) (m : ℕ),
      (∀ i, 0 < ω i) → ∑ i, ω i = 1 → (∀ i, 0 ≤ b i) → (∀ i, 0 < r i) →
      0 ≤ 3 * t + (d : ℝ) * g + δ' + 1 → 1 ≤ s →
      (∀ i, b i * ((2 ^ m : ℕ) : ℝ) ^ 2 / (ω i * r i) + (3 * t + (d : ℝ) * g + δ' + 1) ≤
        4 * s * ((2 ^ m : ℕ) : ℝ) ^ 2) →
      ∃ (k a : Fin d → ℕ), ∀ i : Fin d,
        let M : ℝ := ((2 ^ m : ℕ) : ℝ)
        let B_i : ℝ := b i * M ^ 2 / (ω i * r i) + (3 * t + (d : ℝ) * g + δ' + 1)
        let n_i : ℝ := ((a i * (2 ^ k i) ^ 2 : ℕ) : ℝ)
        2 ^ k i ∣ 2 ^ m ∧ 1 ≤ a i ∧ (a i : ℝ) ≤ 4 * s + 1 ∧ B_i < n_i ∧
        n_i - B_i ≤ 1 + B_i / s ∧
        n_i * r i / M ^ 2 ≤ (b i / ω i) * (1 + 1 / s) +
          (r i / M ^ 2) * ((3 * t + (d : ℝ) * g + δ' + 1) * (1 + 1 / s) + 1)) ∧
    (∀ {g : ℕ}, 0 < g → ∀ (r_base : ℝ), 0 < r_base → ∀ (t u : Fin g → ℝ), (∀ σ, u σ ≠ 0) →
      let r : Fin g → ℝ := fun σ => r_base * Real.exp (-t σ)
      let rbar : ℝ := r_base * Real.exp (-(((g : ℝ)⁻¹) * ∑ σ : Fin g, t σ))
      (∏ σ : Fin g, r σ = rbar ^ g) ∧
      (|∏ σ : Fin g, u σ| = 1 → ∏ σ : Fin g, (rbar / (r σ * (u σ) ^ 2)) = 1) ∧
      (∀ (r_j rbar_j u_j r'_i rbar'_i u'_i P_2 T_ji : ℝ),
        r_j ≠ 0 → r'_i ≠ 0 → rbar'_i ≠ 0 → P_2 ≠ 0 → u_j ≠ 0 → u'_i ≠ 0 →
        (rbar_j / (P_2 ^ 2 * rbar'_i)) * |u_j⁻¹ * T_ji * u'_i| ^ 2 =
          ((rbar_j / (r_j * u_j ^ 2)) / (rbar'_i / (r'_i * u'_i ^ 2))) *
            (r_j / (P_2 ^ 2 * r'_i)) * |T_ji| ^ 2)) ∧
    (∀ (n q : ℝ), 0 < n → 0 < q →
      |((n ^ (70 : ℕ))⁻¹ * (⌊n ^ (70 : ℕ) / Real.sqrt q + 1 / 2⌋ : ℝ)) * Real.sqrt q - 1| ≤
        Real.sqrt q / (2 * n ^ (70 : ℕ))) ∧
    (∀ (θ δ0 δ1 δ2 : ℝ), δ0 ≠ 0 → δ1 ≠ 0 → δ2 ≠ 0 →
      let L : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
      let U : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; -θ, 0, 1]
      let Uinv : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; θ, 0, 1]
      let U' : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, -θ, 1]
      let Δ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![δ0, δ1, δ2]
      let Δ'inv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![δ1⁻¹, δ0⁻¹, δ2⁻¹]
      L * U * Lᵀ = U' ∧ Δ * Uinv * Lᵀ * U' * Δ'inv = Lᵀ) ∧
    (∀ {R : Type*} [CommRing R] {m : ℕ} (H G G' T' : Matrix (Fin m) (Fin m) R) (P_2R t : R),
      H * G * T' = P_2R • G' → ∀ (x w h : Fin m → R),
      H.mulVec (G.mulVec (x + t • T'.mulVec h)) - P_2R • t • G'.mulVec (w + h) =
        H.mulVec (G.mulVec x) - P_2R • t • G'.mulVec w) ∧
    (∀ (g : ℕ) (W P_2 N_0 : ℝ), 0 < P_2 → 0 < N_0 →
      W * Real.log (P_2 ^ (6 * g) / N_0 ^ (3 * g)) / 2 =
        (3 * (g : ℝ) / 2) * W * Real.log (P_2 ^ 2 / N_0)) ∧
    (∀ {k : ℕ} (δ : Fin (k + 1) → ℝ), δ 0 = 0 → ∀ (w : Fin k → ℝ), (∀ j, 0 < w j) →
      ∀ {ι : Type*} (S : Finset ι) (R : ι → ℝ), (∀ i ∈ S, 0 ≤ R i) → ∀ (ΔV : ℝ),
      (∑ i ∈ S, R i) + (1 / 2 : ℝ) * (∑ j : Fin k, w j * (δ j.castSucc - δ j.succ) ^ 2) ≤ ΔV →
      |δ (Fin.last k)| ≤ Real.sqrt (2 * (∑ j : Fin k, (w j)⁻¹) * ΔV)) ∧
    (∀ (d_first d_mid d_last Q : ℝ), d_first = d_last →
      d_last - 6 / Q ≤ d_mid → d_mid ≤ d_first + 6 / Q → |d_mid - d_first| ≤ 6 / Q) :=
  ⟨fun ω b r t g δ' s m hω hsum hb hr hsh hs hM =>
     lem_mixed_dyadic_ampleness_params ω b r t g δ' s m hω hsum hb hr hsh hs hM,
   fun hg rb hrb t u hu => prop_mixed_moving_clocks_and_entry_ratio hg rb hrb t u hu,
   fun n q hn hq => prop_mixed_approx_an_sqrt_q n q hn hq,
   fun θ δ0 δ1 δ2 h0 h1 h2 =>
     let h := prop_mixed_shear_conjugacy θ δ0 δ1 δ2 h0 h1 h2; ⟨h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
   fun H G G' T' P2 t hHGT x w h =>
     (prop_mixed_repeat_marker_and_baseline H G G' T' P2 t hHGT x w h 0 0 1 1 zero_lt_one zero_lt_one).1,
   fun g W P2 N0 hP2 hN0 =>
     (prop_mixed_repeat_marker_and_baseline (R := ℝ) (m := 0)
       (Matrix.of fun i => i.elim0) (Matrix.of fun i => i.elim0)
       (Matrix.of fun i => i.elim0) (Matrix.of fun i => i.elim0) 0 0
       (by ext i; exact i.elim0) Fin.elim0 Fin.elim0 Fin.elim0 g W P2 N0 hP2 hN0).2,
   fun {_} δ hδ0 w hw {_} S R hR ΔV hdir =>
     (prop_mixed_path_resistance_and_midpoint δ hδ0 w hw S R hR ΔV 0 0 0 1).2.1 hdir,
   fun df dm dl Q heq hlo hhi =>
     (prop_mixed_path_resistance_and_midpoint (k := 0) (fun _ => 0) rfl Fin.elim0
       (fun j => j.elim0) (∅ : Finset Unit) (fun _ => 0) (by simp) 0 df dm dl Q).2.2 heq hlo hhi⟩

/-- **9. Section 6 (`Proposition 6.4`, `prop:rm-lower-bound`, `TeX 3745–3886`):**
`7/16` modified-slope prefix rank bound, binary-form prime-sum positivity, `0.98 h d` degree-one
count wired to `d = 1`, and relation cutoff `h_rel` + Cauchy–Schwarz check. -/
theorem prop_lower_bound_support_and_deg_one_proof :
    (∀ {α : Type*} (T : Finset α), T.Nonempty → ∀ (s : α → ℝ), (∀ i ∈ T, s i ≤ 0) →
      ∀ (β D1 b ε : ℝ), 0 < β → 0 < D1 → 0 < b → 0 ≤ ε → ε + 4 * ε / β ≤ β / 4 →
      -(2 * β + ε + 4 * ε / β) * D1 * b ≤ ((T.card : ℝ)⁻¹) * ∑ i ∈ T, s i →
      (7 / 16 : ℝ) * (T.card : ℝ) ≤
        ((T.filter (fun i => -(4 * β * D1 * b) ≤ s i)).card : ℝ)) ∧
    (∀ (a1 N ρ : ℝ), 0 < a1 → 1 ≤ N → 0 < ρ →
      let b' : ℝ := (Nat.ceil (10 * N / ρ) : ℝ)
      let drift : ℝ := (98 / 100 : ℝ) * ρ / (a1 * b' * N) - 2 / (a1 * b' ^ 2)
      0 < drift ∧ (∀ (Q : ℕ → Finset ℕ),
        Filter.Tendsto (fun n => ∑ q ∈ Q n, Real.log (q : ℝ) / (q : ℝ))
          Filter.atTop Filter.atTop →
        ∀ T : ℝ, ∃ n : ℕ, T < drift * ∑ q ∈ Q n, Real.log (q : ℝ) / (q : ℝ))) ∧
    (∀ {γ β : Type*} (h d : ℕ), 1 ≤ h → 1 ≤ d →
      ∀ (π_P π_Pa : ℝ → ℝ) (C_excl : ℝ), 0 ≤ C_excl →
      Filter.Tendsto π_P Filter.atTop Filter.atTop →
      Filter.Tendsto (fun x => π_Pa x / π_P x) Filter.atTop (nhds 1) →
      (∀ᶠ x in Filter.atTop,
        ∃ (W_x : Finset γ) (P_w : γ → Finset β) (f : γ → β → ℕ) (κ : γ → β → ℝ),
          (∀ w ∈ W_x, (∀ v ∈ P_w w, 1 ≤ f w v) ∧ (∑ v ∈ P_w w, f w v = h * d) ∧
            (∀ v ∈ P_w w, 0 ≤ κ w v ∧ κ w v ≤ 1) ∧ (∀ v ∈ P_w w, 1 < f w v → κ w v = 0) ∧
            (98 / 100 : ℝ) ≤ (((h * d : ℕ) : ℝ)⁻¹) * ∑ v ∈ P_w w, (f w v : ℝ) * κ w v) ∧
          π_P x ≤ (h : ℝ) * (W_x.card : ℝ) + C_excl ∧
          (∑ w ∈ W_x, (((P_w w).filter (fun v => f w v = 1)).card : ℝ)) ≤ π_Pa x) →
      d = 1) ∧
    (∀ (g s0 : ℕ) (a2 V eN : ℝ), 0 < a2 → 0 < V → 0 < eN →
      ∀ {κ : Type*} [Fintype κ] (v : κ → Fin s0 → ℝ),
      let C0 : ℕ := 4 * (g + 1) * (g + 2)
      let h_rel : ℝ → ℝ := fun M0 => 2 * (⌊M0 / (4 * (C0 : ℝ) * a2 * V)⌋ : ℝ)
      (∀ᶠ M0 : ℝ in Filter.atTop, 4 * (s0 : ℝ) * eN < h_rel M0) ∧
      (∀ M0 : ℝ, h_rel M0 * (2 * (C0 : ℝ) * a2 * V) ≤ M0) ∧
      (∀ τ : κ, ∑ idx : Fin s0, |v τ idx| ≤
        Real.sqrt (s0 : ℝ) * Real.sqrt (∑ idx : Fin s0, (v τ idx) ^ 2))) :=
  ⟨fun T hT s hs β D1 b ε hβ hD1 hb hε hsm havg =>
     (prop64_prefix_cut_rank_bound T hT s hs β D1 b ε hβ hD1 hb hε hsm havg).1,
   fun a1 N ρ ha1 hN hρ =>
     let h := prop64_binary_form_prime_sum_positivity a1 N ρ ha1 hN hρ; ⟨h.2.1, h.2.2⟩,
   fun h d hh hd π_P π_Pa C hC htop hrat hloc =>
     prop64_field_of_def_forces_d_eq_one h d hh hd π_P π_Pa C hC htop hrat hloc,
   fun g s0 a2 V eN ha2 hV heN {_} _ v =>
     let h := prop64_relation_cutoff_and_cauchy_schwarz g s0 a2 V eN ha2 hV heN v
     ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩⟩

end BSDArtinCMRM.Proofs
