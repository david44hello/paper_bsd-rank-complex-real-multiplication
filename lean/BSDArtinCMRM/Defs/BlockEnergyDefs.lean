-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators Matrix ComplexConjugate

/-! ### Statement-Level Definitions for Sections 3.2 and 4.3–4.4 (`BlockEnergyDefs.lean`)

`Challenge`-independent helper definitions for:
1. Scaled-subgroup convolution algebra, star involution, elementary real projection, and finite
   `⟨Φ⟩`-orbit return Frobenius (`RealBlockEnergyA.lean`, `TeX 1035–1038`, `TeX 2008–2040`);
2. Real-part star algebras (`ℝ`, `ℂ`, `Quaternion ℝ`) and normalized real matrix trace
   (`RealBlockEnergyB.lean`, `Eq. (4.2)` `sc:tracial`, `TeX 2060–2088`);
3. Finite-group block Gram bilinear form (`RealBlockEnergyC.lean`, Lemma 4.6 `sc:trace`,
   `Eq. (4.5)` `sc:comp`, `TeX 2690–2715`).

Imports ONLY `BSDArtinCMRM.Defs.CoreMath` and Mathlib (ZERO `Proofs/` imports).
-/

/-- Normalized convolution `(f * g)(x) = |K|⁻¹ ∑_{y ∈ K} f(y) g(y⁻¹ x)` on a finite group `K`. -/
noncomputable def groupConv {K : Type*} [Group K] [Fintype K] (f g : K → ℝ) (x : K) : ℝ :=
  ((Fintype.card K : ℝ)⁻¹) * ∑ y : K, f y * g (y⁻¹ * x)

/-- Star involution `f*(x) = f(x⁻¹)` on real-valued functions on a group `K`. -/
def groupStar {K : Type*} [Group K] (f : K → ℝ) (x : K) : ℝ :=
  f x⁻¹

/-- Scaled extension `[K : J] · 1_J · f` from a subgroup `J ≤ K` to a finite group `K` (`TeX 2008`). -/
noncomputable def scaledExt {K : Type*} [Group K] [Fintype K]
    (J : Subgroup K) (f : J → ℝ) (k : K) : ℝ := by
  classical exact if hk : k ∈ J then (J.index : ℝ) * f ⟨k, hk⟩ else 0

/-- Elementary real projection `e(k) = 2 d [K : J] · 1_J(k) · Re(γ(k)) · Re(χ(k))` (`TeX 2020`). -/
noncomputable def elemRealProj {K : Type*} [Group K] [Fintype K]
    (J : Subgroup K) (γ χ : J →* ℂˣ) (d : ℕ) : K → ℝ :=
  scaledExt J (fun k => 2 * (d : ℝ) * (γ k : ℂ).re * (χ k : ℂ).re)

/-- Scaled matrix function `U_{ν,χ}(k) = χ(k) · ρ(k)` for `k ∈ J` and `0` outside `J` (`TeX 1035`). -/
noncomputable def subgroupMatrixExt {K : Type*} [Group K] {m : ℕ}
    (J : Subgroup K) (χ : J →* ℂˣ) (ρ : J →* Matrix (Fin m) (Fin m) ℂ)
    (k : K) : Matrix (Fin m) (Fin m) ℂ := by
  classical exact if hk : k ∈ J then (χ ⟨k, hk⟩ : ℂ) • ρ ⟨k, hk⟩ else 0

/-- Orbit period `f_ω` of a coset `q ∈ K ⧸ J` under left multiplication by `Φ : K`. -/
noncomputable def cosetOrbitLen {K : Type*} [Group K] (J : Subgroup K) (Φ : K) (q : K ⧸ J) : ℕ :=
  Function.minimalPeriod (fun x : K ⧸ J => Φ • x) q

lemma iterate_smul_eq_pow_smul {K : Type*} [Group K] (J : Subgroup K) (Φ : K)
    (n : ℕ) (q : K ⧸ J) :
    ((fun x : K ⧸ J => Φ • x)^[n]) q = (Φ ^ n) • q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]

lemma smul_coset_eq_self_iff {K : Type*} [Group K] (J : Subgroup K) (g l : K) :
    g • (l : K ⧸ J) = (l : K ⧸ J) ↔ l⁻¹ * g * l ∈ J := by
  change ((g * l : K) : K ⧸ J) = (l : K ⧸ J) ↔ l⁻¹ * g * l ∈ J
  rw [QuotientGroup.eq]
  have h1 : (g * l)⁻¹ * l = (l⁻¹ * g * l)⁻¹ := by group
  rw [h1, Subgroup.inv_mem_iff]

lemma cosetOrbitLen_pos {K : Type*} [Group K] [Fintype K]
    (J : Subgroup K) (Φ : K) (q : K ⧸ J) : 0 < cosetOrbitLen J Φ q := by
  unfold cosetOrbitLen
  have hper : Function.IsPeriodicPt (fun x : K ⧸ J => Φ • x) (Fintype.card K) q := by
    change ((fun x : K ⧸ J => Φ • x)^[Fintype.card K]) q = q
    rw [iterate_smul_eq_pow_smul, pow_card_eq_one, one_smul]
  exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨Fintype.card K, Fintype.card_pos, hper⟩

lemma pow_smul_eq_self_iff_orbitLen_dvd {K : Type*} [Group K] [Fintype K]
    (J : Subgroup K) (Φ : K) (q : K ⧸ J) (j : ℕ) :
    (Φ ^ j) • q = q ↔ cosetOrbitLen J Φ q ∣ j := by
  rw [← iterate_smul_eq_pow_smul]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

/-- Proof that `l₀⁻¹ Φ^{f_q} l₀ ∈ J` for `l₀ = q.out` and `f_q = cosetOrbitLen J Φ q`. -/
lemma return_mem_subgroup_of_orbitLen {K : Type*} [Group K] [Fintype K]
    (J : Subgroup K) (Φ : K) (q : K ⧸ J) :
    (q.out)⁻¹ * Φ ^ cosetOrbitLen J Φ q * q.out ∈ J := by
  rw [← smul_coset_eq_self_iff, QuotientGroup.out_eq', pow_smul_eq_self_iff_orbitLen_dvd]

/-- Return Frobenius `σ_q = l₀⁻¹ Φ^{f_q} l₀ ∈ J` at a coset `q ∈ K ⧸ J` (`l₀ = q.out`). -/
noncomputable def cosetReturnFrob {K : Type*} [Group K] [Fintype K]
    (J : Subgroup K) (Φ : K) (q : K ⧸ J) : J :=
  ⟨(q.out)⁻¹ * Φ ^ cosetOrbitLen J Φ q * q.out,
    return_mem_subgroup_of_orbitLen J Φ q⟩

/-- A real `⋆`-algebra `D` equipped with an `ℝ`-linear real-part functional `reD : D →ₗ[ℝ] ℝ`
satisfying `d + star d = algebraMap ℝ D (2 * reD d)` and `reD 1 = 1` (covering all three real
Wedderburn division algebras `ℝ`, `ℂ`, and `Quaternion ℝ`). -/
class HasRealPartStar (D : Type*) [Ring D] [StarRing D] [Algebra ℝ D] where
  reD : D →ₗ[ℝ] ℝ
  reD_one : reD 1 = 1
  reD_star : ∀ d : D, reD (star d) = reD d
  star_smul_real : ∀ (r : ℝ) (d : D), star (r • d) = r • star d
  add_star_eq : ∀ d : D, d + star d = algebraMap ℝ D (2 * reD d)

instance : HasRealPartStar ℝ where
  reD := LinearMap.id
  reD_one := rfl
  reD_star := fun _ => rfl
  star_smul_real := fun _ _ => rfl
  add_star_eq := fun r => by simp; ring

instance : HasRealPartStar ℂ where
  reD := Complex.reLm
  reD_one := rfl
  reD_star := fun z => by simp
  star_smul_real := fun r z => by simp
  add_star_eq := fun z => by
    rw [Complex.star_def, Complex.add_conj]
    simp [Complex.reLm]

instance : HasRealPartStar (Quaternion ℝ) where
  reD :=
    { toFun := QuaternionAlgebra.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  reD_one := rfl
  reD_star := fun q => by cases q; simp
  star_smul_real := fun r q => by cases q; ext <;> simp
  add_star_eq := fun q => by
    rcases q with ⟨a, b, c, d⟩
    ext <;> simp [two_mul]

/-- Normalized real trace `τ(X) = q⁻¹ ∑_{i : Fin q} reD (X i i)` on `Matrix (Fin q) (Fin q) D`
(`TeX 2067`). Works uniformly for `M_q(ℝ)`, `M_q(ℂ)`, and `M_q(ℍ)`. -/
noncomputable def matNormRealTrace {q : ℕ} {D : Type*}
    [Ring D] [StarRing D] [Algebra ℝ D] [HasRealPartStar D]
    (X : Matrix (Fin q) (Fin q) D) : ℝ :=
  ((q : ℝ)⁻¹) * ∑ i : Fin q, HasRealPartStar.reD (X i i)

/-- Block Gram bilinear form `B_M(f, g) = ∑_{u, v ∈ U} ⟨f u, M u v *ᵥ g v⟩` on `U → (Fin d → ℝ)`. -/
def blockGramForm {U : Type*} [Fintype U] {d : ℕ}
    (M : U → U → Matrix (Fin d) (Fin d) ℝ) (f g : U → (Fin d → ℝ)) : ℝ :=
  ∑ u : U, ∑ v : U, dotProduct (f u) ((M u v).mulVec (g v))

end BSDArtinCMRM
