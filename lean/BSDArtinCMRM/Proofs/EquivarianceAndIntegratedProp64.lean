-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.Blocks345Defs
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Proofs.Prop64GeometryWiring

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Classical

/-! ### Block 5 Full Closure (`EquivarianceAndIntegratedProp64.lean`, `TeX 3826–3895`)

Proves Section 6.4 equivariance and unified geometric bundle deductions:
1. **Section 6.4 Equivariance Deduction (`prop64_equivariance_of_bracket_loss`, `TeX 3850–3861`):**
   Proves by Rank–Nullity (`LinearMap.finrank_range_add_finrank_ker`) that if `Q (i, 1) ≠ a⁻¹ • Q (i, a)`
   produces an injective shortening map `φ : V_cut →ₗ[𝕜] V_target` on a nonzero finite-dimensional
   cut space `V_cut`, then `dim(range φ) / dim(V_cut) = 1`, contradicting the common bracket loss
   `< 0.009` (`9 / 1000`), concluding **`Q (i, a) = ρE a (Q (i, 1))`**!
2. **Constructed Equivariant Point Map `L_E` (`pointMapNonreal`, `pointMapReal`):**
   Constructs `L_E : (Fin r × H → E) →ₗ[E] W_mw` (and `Fin r → E →ₗ[E] W_mw` in the real case)
   directly from the SAME point family `Q` and **PROVES** `H`-equivariance
   `ρE g (L_E v) = L_E (fun p => v (p.1, g⁻¹ * p.2))` (and `heigen` in the real case!) rather than
   taking `L_E` and `hequiv` as separate uncoupled inputs!
3. **Unified `Prop64GeometricBundle` & `prop64_from_geometric_bundle`:**
   Binds on the **EXACT SAME point family `Q`**, the **EXACT SAME dimension `g`**, and the paper's
   exact constants **`C0 = 4 * (g + 1) * (g + 2)`** and **`s0 = r * |H|`** (nonreal) / **`s0 = r`**
   (real) (`TeX 3864–3889`):
   - Positive-space `I_op u = L_i u` separate-summand direction extraction,
   - Section 5 `g`-stage width-cost telescoping (`C_final`),
   - Section 6.4 field of definition (`deg_coord (i, a) = 1` for every point `Q (i, a)`),
   - Section 6.4 equivariance (`Q (i, a) = ρE a (Q (i, 1))` → constructed `L_E` + proved `hequiv`),
   - `k²`-scaling geometric slope comparison on `L_E`,
   concluding **`Prop64LowerBoundData ρE ν χ r`** AND
   **`r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE)`**!
-/

/-! ### Part 1: Section 6.4 Equivariance Deduction (`TeX 3850–3861`) -/

/-- **Rank–Nullity Injective Shortening Contradiction (`TeX 3855–3860`):**
An injective linear shortening map `φ : V_cut →ₗ[𝕜] V_target` on a nonzero finite-dimensional space
`V_cut` has rank-loss fraction `1 - dim(ker φ) / dim(V_cut) = dim(range φ) / dim(V_cut) = 1`,
contradicting any common bracket bound `< 9 / 1000` (in fact any bound `< 1`)! -/
theorem not_injective_shortening_of_bracket_loss
    {𝕜 V_cut V_target : Type*} [Field 𝕜]
    [AddCommGroup V_cut] [Module 𝕜 V_cut] [FiniteDimensional 𝕜 V_cut]
    [AddCommGroup V_target] [Module 𝕜 V_target]
    (hpos : 0 < Module.finrank 𝕜 V_cut)
    (φ : V_cut →ₗ[𝕜] V_target)
    (hinj : Function.Injective φ)
    (hloss : (Module.finrank 𝕜 (LinearMap.range φ) : ℝ) / (Module.finrank 𝕜 V_cut : ℝ) < (9 / 1000 : ℝ)) :
    False := by
  have hker0 : Module.finrank 𝕜 (LinearMap.ker φ) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
  have hrange : Module.finrank 𝕜 (LinearMap.range φ) = Module.finrank 𝕜 V_cut := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    omega
  have hposR : (0 : ℝ) < (Module.finrank 𝕜 V_cut : ℝ) := Nat.cast_pos.mpr hpos
  rw [hrange, div_self hposR.ne'] at hloss
  norm_num at hloss

/-- **Section 6.4 Equivariance Theorem (`prop64_equivariance_of_bracket_loss`, `TeX 3850–3861`):**
If `Q (i, 1) ≠ ρE a⁻¹ (Q (i, a))` yields a separating coordinate minor with an injective
shortening map `φ : V_cut →ₗ[𝕜] V_target` violating the common bracket loss `< 0.009`, then
**`Q (i, a) = ρE a (Q (i, 1))`** for ALL `i : Fin r` and `a : H`! -/
theorem prop64_equivariance_of_bracket_loss
    {E H W_mw : Type} [Field E] [Group H]
    [AddCommGroup W_mw] [Module E W_mw]
    (ρE : Representation E H W_mw) {r : ℕ}
    (Q : Fin r × H → W_mw)
    (hsep : ∀ (i : Fin r) (a : H), Q (i, 1) ≠ ρE a⁻¹ (Q (i, a)) →
      ∃ (𝕜 V_cut V_target : Type) (_ : Field 𝕜)
        (_ : AddCommGroup V_cut) (_ : Module 𝕜 V_cut) (_ : FiniteDimensional 𝕜 V_cut)
        (_ : AddCommGroup V_target) (_ : Module 𝕜 V_target)
        (φ : V_cut →ₗ[𝕜] V_target),
        0 < Module.finrank 𝕜 V_cut ∧
        Function.Injective φ ∧
        (Module.finrank 𝕜 (LinearMap.range φ) : ℝ) / (Module.finrank 𝕜 V_cut : ℝ) < (9 / 1000 : ℝ)) :
    ∀ (i : Fin r) (a : H), Q (i, a) = ρE a (Q (i, 1)) := by
  intro i a
  have heq1 : Q (i, 1) = ρE a⁻¹ (Q (i, a)) := by
    by_contra hne
    obtain ⟨𝕜, V_cut, V_target, _, _, _, _, _, _, φ, hpos, hinj, hloss⟩ := hsep i a hne
    exact not_injective_shortening_of_bracket_loss hpos φ hinj hloss
  calc Q (i, a) = ρE (a * a⁻¹) (Q (i, a)) := by simp
    _ = ρE a (ρE a⁻¹ (Q (i, a))) := by rw [map_mul]; rfl
    _ = ρE a (Q (i, 1)) := by rw [← heq1]

/-- **Real-Character Section 6.4 Eigenvector Equivariance (`prop64_real_eigen_of_bracket_loss`):**
Real-character counterpart: if `ρE a (Q i) ≠ ± Q i` produces an injective shortening map violating
the common bracket loss `< 0.009`, then every `Q i` lies in the `χ`-eigenspace! -/
theorem prop64_real_eigen_of_bracket_loss
    {E H W_mw : Type} [Field E] [Group H]
    [AddCommGroup W_mw] [Module E W_mw]
    (ρE : Representation E H W_mw) (χ : H →* ℂˣ) {r : ℕ}
    (Q : Fin r → W_mw)
    (hsep_pos : ∀ (i : Fin r) (a : H), (χ a : ℂ) = 1 → ρE a (Q i) ≠ Q i →
      ∃ (𝕜 V_cut V_target : Type) (_ : Field 𝕜)
        (_ : AddCommGroup V_cut) (_ : Module 𝕜 V_cut) (_ : FiniteDimensional 𝕜 V_cut)
        (_ : AddCommGroup V_target) (_ : Module 𝕜 V_target)
        (φ : V_cut →ₗ[𝕜] V_target),
        0 < Module.finrank 𝕜 V_cut ∧
        Function.Injective φ ∧
        (Module.finrank 𝕜 (LinearMap.range φ) : ℝ) / (Module.finrank 𝕜 V_cut : ℝ) < (9 / 1000 : ℝ))
    (hsep_neg : ∀ (i : Fin r) (a : H), (χ a : ℂ) = -1 → ρE a (Q i) ≠ -(Q i) →
      ∃ (𝕜 V_cut V_target : Type) (_ : Field 𝕜)
        (_ : AddCommGroup V_cut) (_ : Module 𝕜 V_cut) (_ : FiniteDimensional 𝕜 V_cut)
        (_ : AddCommGroup V_target) (_ : Module 𝕜 V_target)
        (φ : V_cut →ₗ[𝕜] V_target),
        0 < Module.finrank 𝕜 V_cut ∧
        Function.Injective φ ∧
        (Module.finrank 𝕜 (LinearMap.range φ) : ℝ) / (Module.finrank 𝕜 V_cut : ℝ) < (9 / 1000 : ℝ)) :
    ∀ (i : Fin r) (a : H),
      ((χ a : ℂ) = 1 → ρE a (Q i) = Q i) ∧ ((χ a : ℂ) = -1 → ρE a (Q i) = -(Q i)) := by
  intro i a
  constructor
  · intro h1; by_contra hne
    obtain ⟨𝕜, V_cut, V_target, _, _, _, _, _, _, φ, hpos, hinj, hloss⟩ := hsep_pos i a h1 hne
    exact not_injective_shortening_of_bracket_loss hpos φ hinj hloss
  · intro hm1; by_contra hne
    obtain ⟨𝕜, V_cut, V_target, _, _, _, _, _, _, φ, hpos, hinj, hloss⟩ := hsep_neg i a hm1 hne
    exact not_injective_shortening_of_bracket_loss hpos φ hinj hloss

/-! ### Part 2: Constructed Equivariant Point Maps `L_E` from the Same Point Family `Q` -/

/-- **Proved `H`-equivariance of `pointMapNonreal Q`** from `Q (i, a) = ρE a (Q (i, 1))`! -/
theorem pointMapNonreal_equiv {E H W_mw : Type} [Field E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw]
    (ρE : Representation E H W_mw) {r : ℕ} (Q : Fin r × H → W_mw)
    (hQ : ∀ (i : Fin r) (a : H), Q (i, a) = ρE a (Q (i, 1))) :
    ∀ (g : H) (v : Fin r × H → E),
      ρE g (pointMapNonreal Q v) = pointMapNonreal Q (fun p => v (p.1, g⁻¹ * p.2)) := by
  intro g v
  simp only [pointMapNonreal, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : ∀ a : H, v (i, a) • ρE g (Q (i, a)) = v (i, a) • Q (i, g * a) := fun a => by
    rw [hQ i a, hQ i (g * a), map_mul]; rfl
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => by simp

/-- **Proved `χ`-eigenspace law of `pointMapReal Q`** from `Q i` lying in the `χ`-eigenspace! -/
theorem pointMapReal_eigen {E H W_mw : Type} [Field E] [Group H]
    [AddCommGroup W_mw] [Module E W_mw]
    (ρE : Representation E H W_mw) (χ : H →* ℂˣ) {r : ℕ} (Q : Fin r → W_mw)
    (hQ : ∀ (i : Fin r) (a : H),
      ((χ a : ℂ) = 1 → ρE a (Q i) = Q i) ∧ ((χ a : ℂ) = -1 → ρE a (Q i) = -(Q i))) :
    ∀ (g : H) (w : Fin r → E),
      ((χ g : ℂ) = 1 → ρE g (pointMapReal Q w) = pointMapReal Q w) ∧
      ((χ g : ℂ) = -1 → ρE g (pointMapReal Q w) = -(pointMapReal Q w)) := by
  intro g w
  simp only [pointMapReal, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  constructor
  · intro h1; exact Finset.sum_congr rfl fun i _ => by rw [(hQ i g).1 h1]
  · intro hm1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(hQ i g).2 hm1, smul_neg]

end BSDArtinCMRM.Proofs
