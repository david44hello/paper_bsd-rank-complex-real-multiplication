-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.BlockEnergyDefs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Matrix

universe u

/-! ### Lemma 4.6 (`sc:trace`, `Eq. (4.5)` `sc:comp`) Compressed-Trace Radical Quotient (`RealBlockEnergyC.lean`)

For a finite-group Gram kernel `M : U → U → Matrix (Fin d) (Fin d) ℝ` modeling the finite-label
quotient (`TeX 2684–2705`), constructs one real inner-product space `W`, isometric copy
`V_S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)`, and right isometric `U`-action `R` (`R_h ∘ R_g = R_{g h}`)
spanning `W` and realizing `M` simultaneously for all `a ∈ U`; proves compression
`pr_{V_S} ∘ R_u |_{V_S} = M 1 u`, kernel triviality `Tr(M 1 g) = d → M 1 g = 1 ∧ R_g|_{V_S} = id`
(and normal-subgroup triviality on all of `W`), and derives `Eq. (4.5)` (`sc:comp`) from the
explicit event-calculation trace input (`TeX 2691–2700`).

Scope note: the identification `α = τ(T_S(a))`, the event calculation (`TeX 2691–2700`), and the
continuous extension to infinite `U / ker λ` remain separate from this finite-group quotient step.
The signature accepts any transversal map `rep : U ⧸ T → U`, specializing to the paper's lifts.
-/

private lemma blockGramForm_symm {U : Type*} [Fintype U] {d : ℕ}
    (M : U → U → Matrix (Fin d) (Fin d) ℝ) (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (f g : U → (Fin d → ℝ)) :
    blockGramForm M f g = blockGramForm M g f := by
  unfold blockGramForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  calc
    dotProduct (f u) ((M u v).mulVec (g v))
        = dotProduct ((M u v)ᵀ.mulVec (f u)) (g v) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = dotProduct (g v) ((M v u).mulVec (f u)) := by
          rw [hM_symm u v, dotProduct_comm]

private lemma blockGramForm_add_left {U : Type*} [Fintype U] {d : ℕ}
    (M : U → U → Matrix (Fin d) (Fin d) ℝ) (f₁ f₂ g : U → (Fin d → ℝ)) :
    blockGramForm M (f₁ + f₂) g = blockGramForm M f₁ g + blockGramForm M f₂ g := by
  simp only [blockGramForm, Pi.add_apply, add_dotProduct, Finset.sum_add_distrib]

private lemma blockGramForm_smul_left {U : Type*} [Fintype U] {d : ℕ}
    (M : U → U → Matrix (Fin d) (Fin d) ℝ) (r : ℝ) (f g : U → (Fin d → ℝ)) :
    blockGramForm M (r • f) g = r * blockGramForm M f g := by
  simp only [blockGramForm, Pi.smul_apply, smul_dotProduct, smul_eq_mul, Finset.mul_sum]

private lemma blockGramForm_add_right {U : Type*} [Fintype U] {d : ℕ}
    (M : U → U → Matrix (Fin d) (Fin d) ℝ) (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (f g₁ g₂ : U → (Fin d → ℝ)) :
    blockGramForm M f (g₁ + g₂) = blockGramForm M f g₁ + blockGramForm M f g₂ := by
  rw [blockGramForm_symm M hM_symm, blockGramForm_add_left,
    blockGramForm_symm M hM_symm g₁, blockGramForm_symm M hM_symm g₂]

private lemma blockGramForm_smul_right {U : Type*} [Fintype U] {d : ℕ}
    (M : U → U → Matrix (Fin d) (Fin d) ℝ) (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (r : ℝ) (f g : U → (Fin d → ℝ)) :
    blockGramForm M f (r • g) = r * blockGramForm M f g := by
  rw [blockGramForm_symm M hM_symm, blockGramForm_smul_left, blockGramForm_symm M hM_symm]

private lemma blockGramForm_zero_left {U : Type*} [Fintype U] {d : ℕ}
    (M : U → U → Matrix (Fin d) (Fin d) ℝ) (g : U → (Fin d → ℝ)) :
    blockGramForm M 0 g = 0 := by
  simpa using blockGramForm_smul_left M 0 0 g

private lemma blockGramForm_cauchy_schwarz {U : Type*} [Fintype U] {d : ℕ}
    (M : U → U → Matrix (Fin d) (Fin d) ℝ)
    (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (hM_psd : ∀ f, 0 ≤ blockGramForm M f f) (f g : U → (Fin d → ℝ)) :
    (blockGramForm M f g) ^ 2 ≤ blockGramForm M f f * blockGramForm M g g := by
  set a := blockGramForm M f f
  set b := blockGramForm M f g
  set c := blockGramForm M g g
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    have h0 := hM_psd (t • f + g)
    have hexp : blockGramForm M (t • f + g) (t • f + g) = a * t ^ 2 + 2 * b * t + c := by
      rw [blockGramForm_add_left, blockGramForm_add_right M hM_symm,
        blockGramForm_add_right M hM_symm, blockGramForm_smul_left, blockGramForm_smul_left,
        blockGramForm_smul_right M hM_symm, blockGramForm_smul_right M hM_symm,
        blockGramForm_symm M hM_symm g f]
      ring
    linarith
  have ha_nonneg : 0 ≤ a := hM_psd f
  rcases eq_or_lt_of_le ha_nonneg with ha0 | ha_pos
  · have hb0 : b = 0 := by
      by_contra hne
      have hval := hquad (-(c + 1) / (2 * b))
      rw [← ha0] at hval
      have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcalc : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
        field_simp [h2b]
        ring
      linarith
    rw [hb0, ← ha0]
    norm_num
  · have hval := hquad (-b / a)
    have hmul : 0 ≤ a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c) :=
      mul_nonneg (le_of_lt ha_pos) hval
    have hcalc : a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c) = a * c - b ^ 2 := by
      field_simp [ha_pos.ne']
      ring
    linarith

private lemma blockGramForm_mem_rad_iff {U : Type*} [Fintype U] {d : ℕ}
    (M : U → U → Matrix (Fin d) (Fin d) ℝ)
    (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (hM_psd : ∀ f, 0 ≤ blockGramForm M f f) (f : U → (Fin d → ℝ)) :
    blockGramForm M f f = 0 ↔ ∀ g, blockGramForm M f g = 0 := by
  constructor
  · intro hf g
    have hcs := blockGramForm_cauchy_schwarz M hM_symm hM_psd f g
    rw [hf, zero_mul] at hcs
    have hsq : (blockGramForm M f g) ^ 2 = 0 := le_antisymm hcs (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  · intro hall
    exact hall f

private def blockGramRad {U : Type*} [Fintype U] {d : ℕ}
    (M : U → U → Matrix (Fin d) (Fin d) ℝ)
    (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (hM_psd : ∀ f, 0 ≤ blockGramForm M f f) : Submodule ℝ (U → (Fin d → ℝ)) where
  carrier := { f | blockGramForm M f f = 0 }
  zero_mem' := blockGramForm_zero_left M 0
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    rw [Set.mem_ofPred_eq, blockGramForm_mem_rad_iff M hM_symm hM_psd] at hf₁ hf₂ ⊢
    intro g
    rw [blockGramForm_add_left, hf₁ g, hf₂ g, add_zero]
  smul_mem' r {f} hf := by
    rw [Set.mem_ofPred_eq, blockGramForm_mem_rad_iff M hM_symm hM_psd] at hf ⊢
    intro g
    rw [blockGramForm_smul_left, hf g, mul_zero]

private def GramQuot {U : Type*} [Fintype U] {d : ℕ}
    (M : U → U → Matrix (Fin d) (Fin d) ℝ)
    (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (hM_psd : ∀ f, 0 ≤ blockGramForm M f f) : Type _ :=
  (U → (Fin d → ℝ)) ⧸ blockGramRad M hM_symm hM_psd

private instance instAddCommGroupGramQuot {U : Type*} [Fintype U] {d : ℕ}
    (M : U → U → Matrix (Fin d) (Fin d) ℝ)
    (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (hM_psd : ∀ f, 0 ≤ blockGramForm M f f) :
    AddCommGroup (GramQuot M hM_symm hM_psd) :=
  inferInstanceAs (AddCommGroup ((U → (Fin d → ℝ)) ⧸ blockGramRad M hM_symm hM_psd))

private instance instModuleGramQuot {U : Type*} [Fintype U] {d : ℕ}
    (M : U → U → Matrix (Fin d) (Fin d) ℝ)
    (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (hM_psd : ∀ f, 0 ≤ blockGramForm M f f) :
    Module ℝ (GramQuot M hM_symm hM_psd) :=
  inferInstanceAs (Module ℝ ((U → (Fin d → ℝ)) ⧸ blockGramRad M hM_symm hM_psd))

/-- **Lemma 4.6 (`sc:trace`, `TeX 2690–2715`) Quotient-by-Radical Isometry & Compression:**
For a finite group `U` (modeling the finite-label quotient `TeX 2684–2705`), dimension `d`, and a
symmetric PSD right-translation-invariant block Gram kernel `M : U → U → Matrix (Fin d) (Fin d) ℝ`
with `M 1 1 = 1`:
1. Quotienting `U → (Fin d → ℝ)` by the radical of `blockGramForm M` yields a finite-dimensional real
   inner-product space `W`, an isometric copy `V_S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)` (`e₀`), and a
   right isometric `U`-action `R : U → (W ≃ₗᵢ[ℝ] W)` (`R 1 = 1`, `R (g₁ * g₂) = (R g₁).trans (R g₂)`,
   i.e., `R_{g₂} ∘ R_{g₁} = R_{g₁ g₂}`) whose translates of `V_S` span `W`.
2. The compression `pr_{V_S} ∘ R_u |_{V_S}` has matrix `M 1 u` in the `e₀`-coordinates and
   exact trace `LinearMap.trace ℝ V_S (pr_{V_S} ∘ R_u |_{V_S}) = Matrix.trace (M 1 u)`.
3. For every `u : U`, `Matrix.trace (M 1 u⁻¹) = Matrix.trace (M 1 u)`.
4. **Kernel triviality (`TeX 2705–2708`):** any `g ∈ U` with `Matrix.trace (M 1 g) = d` satisfies
   `M 1 g = 1` and `R g v = v` for all `v ∈ V_S`; moreover, any normal subgroup `N ◁ U` on which
   `Matrix.trace (M 1 h) = d` acts as the identity on all of `W`.
5. **Compressed-trace formula `Eq. (4.5)` (`sc:comp`, `TeX 2562–2574` & `2691–2700`):** for any
   subgroup `T ≤ U` with coset transversal `rep : U ⧸ T → U` and any `a : U`, the normalized
   compressed trace of the symmetrized conjugate average
   `(2 [U : T])⁻¹ ∑_{q ∈ U/T} (R_{rep q · a · (rep q)⁻¹} + R_{rep q · a⁻¹ · (rep q)⁻¹})`
   equals `d⁻¹ (2 [U : T])⁻¹ ∑_q (Tr(M 1 (rep q · a · (rep q)⁻¹)) + Tr(M 1 (rep q · a⁻¹ · (rep q)⁻¹)))`
   (which equals `α` whenever the event-calculation trace sum equals `d · α`, in particular for
   `d = 4 * b` and `α = τ(T_S(a))`). -/
theorem lem_compressed_trace_radical_quotient {U : Type u} [Group U] [Fintype U]
    {d : ℕ} (M : U → U → Matrix (Fin d) (Fin d) ℝ)
    (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (hM_psd : ∀ f : U → (Fin d → ℝ), 0 ≤ blockGramForm M f f)
    (hM_trans : ∀ u v g : U, M (u * g) (v * g) = M u v)
    (hM_one : M 1 1 = 1) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (V_S : Submodule ℝ W)
      (e₀ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] V_S)
      (R : U → (W ≃ₗᵢ[ℝ] W)),
      -- (1) Right action and span of translates
      R 1 = LinearIsometryEquiv.refl ℝ W ∧
      (∀ g₁ g₂ : U, R (g₁ * g₂) = (R g₁).trans (R g₂)) ∧
      (⨆ u : U, V_S.map (R u).toLinearMap) = ⊤ ∧
      -- (2) Compression matrix and trace
      (∀ (u : U) (x y : EuclideanSpace ℝ (Fin d)),
        inner ℝ (e₀ x : W) (R u (e₀ y : W)) = dotProduct x.ofLp ((M 1 u).mulVec y.ofLp)) ∧
      (∀ (u : U) (y : EuclideanSpace ℝ (Fin d)),
        (e₀.symm (V_S.orthogonalProjectionOnto (R u (e₀ y : W)))).ofLp = (M 1 u).mulVec y.ofLp) ∧
      (∀ u : U,
        LinearMap.trace ℝ V_S
          (V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ (R u).toLinearMap ∘ₗ V_S.subtype) =
          Matrix.trace (M 1 u)) ∧
      -- (3) Trace symmetry under inversion
      (∀ u : U, Matrix.trace (M 1 u⁻¹) = Matrix.trace (M 1 u)) ∧
      -- (4) Kernel triviality (TeX 2705–2708)
      (∀ g : U, Matrix.trace (M 1 g) = (d : ℝ) →
        M 1 g = 1 ∧ ∀ v : V_S, R g (v : W) = (v : W)) ∧
      (∀ (N : Subgroup U) [N.Normal],
        (∀ h ∈ N, Matrix.trace (M 1 h) = (d : ℝ)) →
        ∀ h ∈ N, ∀ w : W, R h w = w) ∧
      -- (5) Compressed-trace formula Eq. (4.5) (sc:comp) from event-calculation trace input
      (∀ (T : Subgroup U) [Fintype (U ⧸ T)] (rep : U ⧸ T → U) (a : U),
        let avgOp : W →ₗ[ℝ] W :=
          ((2 * (T.index : ℝ))⁻¹) •
            ∑ q : U ⧸ T,
              ((R (rep q * a * (rep q)⁻¹)).toLinearMap +
               (R (rep q * a⁻¹ * (rep q)⁻¹)).toLinearMap)
        ((d : ℝ)⁻¹) * LinearMap.trace ℝ V_S
            (V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ avgOp ∘ₗ V_S.subtype) =
          ((d : ℝ)⁻¹) * ((2 * (T.index : ℝ))⁻¹) *
            ∑ q : U ⧸ T,
              (Matrix.trace (M 1 (rep q * a * (rep q)⁻¹)) +
               Matrix.trace (M 1 (rep q * a⁻¹ * (rep q)⁻¹)))) := by
  classical
  let F := U → (Fin d → ℝ)
  let Rad : Submodule ℝ F := blockGramRad M hM_symm hM_psd
  let W := GramQuot M hM_symm hM_psd
  -- Descend blockGramForm M to W = GramQuot M hM_symm hM_psd
  let : Setoid F := Submodule.quotientRel Rad
  have hwell : ∀ a₁ b₁ a₂ b₂ : F,
      a₁ ≈ a₂ → b₁ ≈ b₂ → blockGramForm M a₁ b₁ = blockGramForm M a₂ b₂ := by
    intro f₁ g₁ f₂ g₂ hf hg
    have hf_sub : f₁ - f₂ ∈ Rad := by
      have hmem : -f₁ + f₂ ∈ Rad := (QuotientAddGroup.leftRel_apply).mp hf
      have hneg : -(-f₁ + f₂) ∈ Rad := Rad.neg_mem hmem
      convert hneg using 1
      abel
    have hg_sub : g₁ - g₂ ∈ Rad := by
      have hmem : -g₁ + g₂ ∈ Rad := (QuotientAddGroup.leftRel_apply).mp hg
      have hneg : -(-g₁ + g₂) ∈ Rad := Rad.neg_mem hmem
      convert hneg using 1
      abel
    have hf' : ∀ h, blockGramForm M (f₁ - f₂) h = 0 :=
      (blockGramForm_mem_rad_iff M hM_symm hM_psd _).mp hf_sub
    have hg' : ∀ h, blockGramForm M (g₁ - g₂) h = 0 :=
      (blockGramForm_mem_rad_iff M hM_symm hM_psd _).mp hg_sub
    have h1 : blockGramForm M f₁ g₁ - blockGramForm M f₂ g₁ = 0 := by
      have := hf' g₁
      rw [sub_eq_add_neg, blockGramForm_add_left,
        show -f₂ = (-1 : ℝ) • f₂ by simp, blockGramForm_smul_left] at this
      linarith
    have h2 : blockGramForm M f₂ g₁ - blockGramForm M f₂ g₂ = 0 := by
      have := hg' f₂
      rw [blockGramForm_symm M hM_symm, sub_eq_add_neg, blockGramForm_add_right M hM_symm,
        show -g₂ = (-1 : ℝ) • g₂ by simp, blockGramForm_smul_right M hM_symm] at this
      linarith
    linarith
  let innerW : W → W → ℝ := Quotient.lift₂ (blockGramForm M) hwell
  let mkQ : F →ₗ[ℝ] W := Rad.mkQ
  have hmk_surj : Function.Surjective mkQ := Submodule.mkQ_surjective Rad
  have hinnerW_mk : ∀ f g : F, innerW (mkQ f) (mkQ g) = blockGramForm M f g :=
    fun _ _ => rfl
  let cd : InnerProductSpace.Core ℝ W :=
    { inner := innerW
      conj_inner_symm := fun x y => by
        refine Quotient.inductionOn₂' x y fun f g => ?_
        exact blockGramForm_symm M hM_symm g f
      re_inner_nonneg := fun x => by
        refine Quotient.inductionOn' x fun f => ?_
        exact hM_psd f
      definite := fun x hx => by
        refine Quotient.inductionOn' x (fun f hf => ?_) hx
        exact (Submodule.Quotient.mk_eq_zero Rad).mpr hf
      add_left := fun x y z => by
        refine Quotient.inductionOn₃' x y z fun f₁ f₂ g => ?_
        exact blockGramForm_add_left M f₁ f₂ g
      smul_left := fun x y r => by
        refine Quotient.inductionOn₂' x y fun f g => ?_
        exact blockGramForm_smul_left M r f g }
  let : InnerProductSpace.Core ℝ W := cd
  let : NormedAddCommGroup W := cd.toNormedAddCommGroup
  let : InnerProductSpace ℝ W := InnerProductSpace.ofCore _
  have hfinW : FiniteDimensional ℝ W :=
    Module.Finite.of_surjective mkQ (Submodule.mkQ_surjective Rad)
  have hinner_eq : ∀ f g : F, inner ℝ (mkQ f) (mkQ g) = blockGramForm M f g :=
    fun _ _ => rfl
  -- Copy 1 embedding: Fin d → ℝ -> F -> W
  let copy₁ : (Fin d → ℝ) →ₗ[ℝ] F := LinearMap.single ℝ (fun _ : U => Fin d → ℝ) 1
  have hgram_single : ∀ (u v : U) (x y : Fin d → ℝ),
      blockGramForm M (Pi.single u x) (Pi.single v y) = dotProduct x ((M u v).mulVec y) := by
    intro u v x y
    unfold blockGramForm
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro v' _ hv'
        simp [Pi.single_eq_of_ne hv']
      · intro hv; exact (hv (Finset.mem_univ v)).elim
    · intro u' _ hu'
      refine Finset.sum_eq_zero fun v' _ => ?_
      simp [Pi.single_eq_of_ne hu']
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  let embLin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] W :=
    mkQ ∘ₗ copy₁ ∘ₗ (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap
  have hemb_inner : ∀ x y : EuclideanSpace ℝ (Fin d),
      inner ℝ (embLin x) (embLin y) = inner ℝ x y := by
    intro x y
    change inner ℝ (mkQ (Pi.single 1 x.ofLp)) (mkQ (Pi.single 1 y.ofLp)) = inner ℝ x y
    rw [hinner_eq, hgram_single, hM_one, Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  have hemb_norm : ∀ x : EuclideanSpace ℝ (Fin d), ‖embLin x‖ = ‖x‖ := by
    intro x
    have hsq : ‖embLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hemb_inner]
    nlinarith [norm_nonneg (embLin x), norm_nonneg x]
  let emb : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] W :=
    { toLinearMap := embLin
      norm_map' := hemb_norm }
  let V_S : Submodule ℝ W := LinearMap.range embLin
  have hfinVS : FiniteDimensional ℝ V_S := inferInstance
  have : CompleteSpace V_S := FiniteDimensional.complete ℝ V_S
  let e₀ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] V_S :=
    { toLinearEquiv := LinearEquiv.ofInjective embLin emb.injective
      norm_map' := fun x => by
        change ‖embLin x‖ = ‖x‖
        exact hemb_norm x }
  have he₀_coe : ∀ x : EuclideanSpace ℝ (Fin d), (e₀ x : W) = mkQ (Pi.single 1 x.ofLp) :=
    fun _ => rfl
  -- Right shift action on F and quotient W
  let shiftR : U → (F →ₗ[ℝ] F) := fun g =>
    { toFun := fun f u => f (u * g⁻¹)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hshift_single : ∀ (g u : U) (x : Fin d → ℝ),
      shiftR g (Pi.single u x) = Pi.single (u * g) x := by
    intro g u x
    ext w i
    simp only [shiftR, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : w * g⁻¹ = u
    · have hw : w = u * g := by rw [← h, inv_mul_cancel_right]
      subst hw
      simp
    · have hw : w ≠ u * g := fun h' => h (by simp [h'])
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hw]
  have hshift_gram : ∀ (g : U) (f₁ f₂ : F),
      blockGramForm M (shiftR g f₁) (shiftR g f₂) = blockGramForm M f₁ f₂ := by
    intro g f₁ f₂
    unfold blockGramForm
    refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun u => ?_
    refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun v => ?_
    have hM : M u v = M (u * g⁻¹) (v * g⁻¹) := by
      simpa using hM_trans (u * g⁻¹) (v * g⁻¹) g
    change dotProduct (f₁ (u * g⁻¹)) ((M u v).mulVec (f₂ (v * g⁻¹))) =
      dotProduct (f₁ (u * g⁻¹)) ((M (u * g⁻¹) (v * g⁻¹)).mulVec (f₂ (v * g⁻¹)))
    rw [hM]
  have hshift_rad : ∀ g : U, Rad ≤ Rad.comap (shiftR g) := by
    intro g f hf
    show blockGramForm M (shiftR g f) (shiftR g f) = 0
    rw [hshift_gram]
    exact hf
  let R_lin : U → (W →ₗ[ℝ] W) := fun g => Rad.mapQ Rad (shiftR g) (hshift_rad g)
  have hR_mk : ∀ (g : U) (f : F), R_lin g (mkQ f) = mkQ (shiftR g f) :=
    fun _ _ => rfl
  have hR_one : R_lin 1 = LinearMap.id := by
    ext x
    obtain ⟨f, rfl⟩ := hmk_surj x
    change mkQ (shiftR 1 f) = mkQ f
    congr 1; ext u i; simp [shiftR]
  have hR_mul : ∀ g₁ g₂ : U, R_lin (g₁ * g₂) = (R_lin g₂).comp (R_lin g₁) := by
    intro g₁ g₂
    ext x
    obtain ⟨f, rfl⟩ := hmk_surj x
    change mkQ (shiftR (g₁ * g₂) f) = mkQ (shiftR g₂ (shiftR g₁ f))
    congr 1; ext u i; simp [shiftR, mul_assoc]
  have hR_norm : ∀ (g : U) (w : W), ‖R_lin g w‖ = ‖w‖ := by
    intro g w
    obtain ⟨f, rfl⟩ := hmk_surj w
    have hsq : ‖R_lin g (mkQ f)‖ ^ 2 = ‖mkQ f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hR_mk, hinner_eq, hinner_eq,
        hshift_gram]
    nlinarith [norm_nonneg (R_lin g (mkQ f)), norm_nonneg (mkQ f)]
  let R : U → (W ≃ₗᵢ[ℝ] W) := fun g =>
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
  -- (1) Right action and span of translates
  have hR1 : R 1 = LinearIsometryEquiv.refl ℝ W := by
    ext w; exact LinearMap.congr_fun hR_one w
  have hRmul : ∀ g₁ g₂ : U, R (g₁ * g₂) = (R g₁).trans (R g₂) := by
    intro g₁ g₂; ext w; exact LinearMap.congr_fun (hR_mul g₁ g₂) w
  have hmk_decomp : ∀ f : F, mkQ f = ∑ u : U, R u (e₀ (WithLp.toLp 2 (f u)) : W) := by
    intro f
    have hf_sum : f = ∑ u : U, shiftR u (Pi.single 1 (f u)) := by
      ext u i
      simp_rw [hshift_single, one_mul]
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single u]
      · simp
      · intro w _ hwu
        simp [Pi.single_eq_of_ne hwu.symm]
      · intro hu; exact (hu (Finset.mem_univ u)).elim
    conv_lhs => rw [hf_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => rfl
  have hspan : (⨆ u : U, V_S.map (R u).toLinearMap) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨f, rfl⟩ := hmk_surj w
    rw [hmk_decomp f]
    refine Submodule.sum_mem _ fun u _ => ?_
    exact Submodule.mem_iSup_of_mem u ⟨(e₀ (WithLp.toLp 2 (f u)) : W), (e₀ _).2, rfl⟩
  -- (2) Compression matrix and trace
  have hcomp_inner : ∀ (u : U) (x y : EuclideanSpace ℝ (Fin d)),
      inner ℝ (e₀ x : W) (R u (e₀ y : W)) = dotProduct x.ofLp ((M 1 u).mulVec y.ofLp) := by
    intro u x y
    rw [he₀_coe, he₀_coe]
    change inner ℝ (mkQ (Pi.single 1 x.ofLp)) (mkQ (shiftR u (Pi.single 1 y.ofLp))) = _
    rw [hshift_single, one_mul, hinner_eq, hgram_single]
  have hcomp_vec : ∀ (u : U) (y : EuclideanSpace ℝ (Fin d)),
      (e₀.symm (V_S.orthogonalProjectionOnto (R u (e₀ y : W)))).ofLp = (M 1 u).mulVec y.ofLp := by
    intro u y
    ext i
    let ei : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i 1)
    have h1 : inner ℝ ei (e₀.symm (V_S.orthogonalProjectionOnto (R u (e₀ y : W)))) =
        (e₀.symm (V_S.orthogonalProjectionOnto (R u (e₀ y : W)))).ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [ei, dotProduct, Pi.single_apply]
    have h2 : inner ℝ ei (e₀.symm (V_S.orthogonalProjectionOnto (R u (e₀ y : W)))) =
        inner ℝ (e₀ ei : W) (R u (e₀ y : W)) := by
      calc
        inner ℝ ei (e₀.symm (V_S.orthogonalProjectionOnto (R u (e₀ y : W))))
            = inner ℝ (e₀ ei) (V_S.orthogonalProjectionOnto (R u (e₀ y : W))) := by
              rw [← e₀.inner_map_map, e₀.apply_symm_apply]
        _ = inner ℝ (e₀ ei : W) (R u (e₀ y : W)) :=
              Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (e₀ ei) _
    rw [← h1, h2, hcomp_inner]
    simp [ei, dotProduct, Pi.single_apply]
  have hcomp_trace : ∀ u : U,
      LinearMap.trace ℝ V_S
        (V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ (R u).toLinearMap ∘ₗ V_S.subtype) =
        Matrix.trace (M 1 u) := by
    intro u
    let e₁ : (Fin d → ℝ) ≃ₗ[ℝ] V_S :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv.trans e₀.toLinearEquiv
    have htr := LinearMap.trace_conj'
      (V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ (R u).toLinearMap ∘ₗ V_S.subtype) e₁.symm
    rw [← htr]
    have heq : (e₁.symm.conj
        (V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ (R u).toLinearMap ∘ₗ V_S.subtype)) =
        Matrix.toLin' (M 1 u) := by
      refine LinearMap.ext fun v => ?_
      exact hcomp_vec u (WithLp.toLp 2 v)
    have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
        (Matrix.toLin' (M 1 u)) = M 1 u := by
      ext i j
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [heq, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin d)), hmat]
  -- (3) Trace symmetry under inversion
  have htrace_inv : ∀ u : U, Matrix.trace (M 1 u⁻¹) = Matrix.trace (M 1 u) := by
    intro u
    have hM_inv : M 1 u⁻¹ = (M 1 u)ᵀ := by
      calc
        M 1 u⁻¹ = M (1 * u) (u⁻¹ * u) := (hM_trans 1 u⁻¹ u).symm
        _ = M u 1 := by simp
        _ = (M 1 u)ᵀ := (hM_symm 1 u).symm
    rw [hM_inv, Matrix.trace_transpose]
  -- (4) Kernel triviality
  have hker : ∀ g : U, Matrix.trace (M 1 g) = (d : ℝ) →
      M 1 g = 1 ∧ ∀ v : V_S, R g (v : W) = (v : W) := by
    intro g htr
    let bi : Fin d → W := fun i => (e₀ (WithLp.toLp 2 (Pi.single i 1)) : W)
    have hnorm_bi : ∀ i : Fin d, ‖bi i‖ ^ 2 = 1 := by
      intro i
      rw [← real_inner_self_eq_norm_sq]
      have h1 := hcomp_inner 1 (WithLp.toLp 2 (Pi.single i 1)) (WithLp.toLp 2 (Pi.single i 1))
      rw [hR1, hM_one, Matrix.one_mulVec] at h1
      simpa [bi, dotProduct, Pi.single_apply] using h1
    have hinner_bi : ∀ i : Fin d, inner ℝ (bi i) (R g (bi i)) = M 1 g i i := by
      intro i
      have h1 := hcomp_inner g (WithLp.toLp 2 (Pi.single i 1)) (WithLp.toLp 2 (Pi.single i 1))
      simpa [bi, dotProduct, Matrix.mulVec, Pi.single_apply] using h1
    have hsum_zero : ∑ i : Fin d, ‖bi i - R g (bi i)‖ ^ 2 = 0 := by
      have hexp : ∀ i : Fin d, ‖bi i - R g (bi i)‖ ^ 2 = 2 - 2 * M 1 g i i := by
        intro i
        rw [norm_sub_sq_real, (R g).norm_map (bi i), hnorm_bi i, hinner_bi i]
        ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      change (d : ℝ) * 2 - 2 * Matrix.trace (M 1 g) = 0
      rw [htr]; ring
    have hfix_bi : ∀ i : Fin d, R g (bi i) = bi i := by
      intro i
      have h0 : ‖bi i - R g (bi i)‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum_zero i (Finset.mem_univ i)
      have hsub : bi i - R g (bi i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      exact (sub_eq_zero.mp hsub).symm
    have hfix_VS : ∀ v : V_S, R g (v : W) = (v : W) := by
      intro v
      let x : EuclideanSpace ℝ (Fin d) := e₀.symm v
      have hx : (v : W) = ∑ i : Fin d, x.ofLp i • bi i := by
        have h1 : x = ∑ i : Fin d, x.ofLp i • (WithLp.toLp 2 (Pi.single i 1)) := by
          ext i
          simp [Finset.sum_apply, Pi.single_apply]
        have h2 : (v : W) = (e₀ x : W) := by simp [x]
        conv_lhs => rw [h2, h1, map_sum]
        simp only [AddSubmonoidClass.coe_finsetSum, map_smul, SetLike.val_smul]
        rfl
      rw [hx, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hfix_bi i]
    have hM_eq : M 1 g = 1 := by
      ext i j
      have h1 := hcomp_inner g (WithLp.toLp 2 (Pi.single i 1)) (WithLp.toLp 2 (Pi.single j 1))
      have h2 := hcomp_inner 1 (WithLp.toLp 2 (Pi.single i 1)) (WithLp.toLp 2 (Pi.single j 1))
      rw [hfix_bi j] at h1
      rw [hR1, hM_one, Matrix.one_mulVec] at h2
      have h1' : inner ℝ (bi i) (bi j) = M 1 g i j := by
        simpa [bi, dotProduct, Matrix.mulVec, Pi.single_apply] using h1
      have h2' : inner ℝ (bi i) (bi j) = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
        simpa [bi, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using h2
      rw [← h1', h2']
    exact ⟨hM_eq, hfix_VS⟩
  have hker_normal : ∀ (N : Subgroup U) [N.Normal],
      (∀ h ∈ N, Matrix.trace (M 1 h) = (d : ℝ)) →
      ∀ h ∈ N, ∀ w : W, R h w = w := by
    intro N hN htrN h hhN w
    obtain ⟨f, rfl⟩ := hmk_surj w
    rw [hmk_decomp f, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    let v : V_S := e₀ (WithLp.toLp 2 (f u))
    have hconj : u * h * u⁻¹ ∈ N := hN.conj_mem h hhN u
    have hfix_c : R (u * h * u⁻¹) (v : W) = (v : W) := (hker (u * h * u⁻¹) (htrN _ hconj)).2 v
    calc
      R h (R u (v : W)) = ((R u).trans (R h)) (v : W) := rfl
      _ = R (u * h) (v : W) := by rw [← hRmul]
      _ = R ((u * h * u⁻¹) * u) (v : W) := by rw [inv_mul_cancel_right]
      _ = R u (R (u * h * u⁻¹) (v : W)) := by rw [hRmul]; rfl
      _ = R u (v : W) := by rw [hfix_c]
  -- (5) Compressed-trace formula Eq. (4.5) (sc:comp)
  have hcomp_avg : ∀ (T : Subgroup U) [Fintype (U ⧸ T)] (rep : U ⧸ T → U) (a : U),
      let avgOp : W →ₗ[ℝ] W :=
        ((2 * (T.index : ℝ))⁻¹) •
          ∑ q : U ⧸ T,
            ((R (rep q * a * (rep q)⁻¹)).toLinearMap +
             (R (rep q * a⁻¹ * (rep q)⁻¹)).toLinearMap)
      ((d : ℝ)⁻¹) * LinearMap.trace ℝ V_S
          (V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ avgOp ∘ₗ V_S.subtype) =
        ((d : ℝ)⁻¹) * ((2 * (T.index : ℝ))⁻¹) *
          ∑ q : U ⧸ T,
            (Matrix.trace (M 1 (rep q * a * (rep q)⁻¹)) +
             Matrix.trace (M 1 (rep q * a⁻¹ * (rep q)⁻¹))) := by
    intro T _ rep a
    dsimp only
    rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul, smul_eq_mul, mul_assoc]
    congr 2
    have hlin : V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ
        (∑ q : U ⧸ T,
          ((R (rep q * a * (rep q)⁻¹)).toLinearMap +
           (R (rep q * a⁻¹ * (rep q)⁻¹)).toLinearMap)) ∘ₗ V_S.subtype =
        ∑ q : U ⧸ T,
          (V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ (R (rep q * a * (rep q)⁻¹)).toLinearMap ∘ₗ
              V_S.subtype +
           V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ (R (rep q * a⁻¹ * (rep q)⁻¹)).toLinearMap ∘ₗ
              V_S.subtype) := by
      ext v
      simp [LinearMap.sum_apply, map_sum, map_add]
    rw [hlin, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_add, hcomp_trace, hcomp_trace]
  exact ⟨W, inferInstance, inferInstance, hfinW, V_S, e₀, R,
    hR1, hRmul, hspan, hcomp_inner, hcomp_vec, hcomp_trace, htrace_inv, hker, hker_normal,
    hcomp_avg⟩

/-- **Corollary (`Eq. (4.5)` / `sc:comp` in Lemma 4.6, `TeX 2569–2573` & `2691–2700`):**
Specializing `lem_compressed_trace_radical_quotient` to `d = 4 * b` (`b > 0`), given the
event-calculation average trace input
`(2 [U : T])⁻¹ ∑_{q ∈ U/T} (Tr(M 1 (rep q · a · (rep q)⁻¹)) + Tr(M 1 (rep q · a⁻¹ · (rep q)⁻¹))) = 4 b · α`
(`TeX 2691–2700`, where `α = τ(T_S(a))`), the normalized compressed trace of the averaged right
action on `V_S` equals `α`. -/
theorem lem_compressed_trace_eq_alpha {U : Type u} [Group U] [Fintype U]
    {b : ℕ} (hb : 0 < b) (M : U → U → Matrix (Fin (4 * b)) (Fin (4 * b)) ℝ)
    (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (hM_psd : ∀ f : U → (Fin (4 * b) → ℝ), 0 ≤ blockGramForm M f f)
    (hM_trans : ∀ u v g : U, M (u * g) (v * g) = M u v)
    (hM_one : M 1 1 = 1)
    (T : Subgroup U) [Fintype (U ⧸ T)] (rep : U ⧸ T → U) (a : U) (α : ℝ)
    (hevent : ((2 * (T.index : ℝ))⁻¹) *
      ∑ q : U ⧸ T,
        (Matrix.trace (M 1 (rep q * a * (rep q)⁻¹)) +
         Matrix.trace (M 1 (rep q * a⁻¹ * (rep q)⁻¹))) = (4 * b : ℝ) * α) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (V_S : Submodule ℝ W)
      (_ : EuclideanSpace ℝ (Fin (4 * b)) ≃ₗᵢ[ℝ] V_S)
      (R : U → (W ≃ₗᵢ[ℝ] W)),
      R 1 = LinearIsometryEquiv.refl ℝ W ∧
      (∀ g₁ g₂ : U, R (g₁ * g₂) = (R g₁).trans (R g₂)) ∧
      ((4 * b : ℝ)⁻¹) * LinearMap.trace ℝ V_S
        (V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ
          (((2 * (T.index : ℝ))⁻¹) •
            ∑ q : U ⧸ T,
              ((R (rep q * a * (rep q)⁻¹)).toLinearMap +
               (R (rep q * a⁻¹ * (rep q)⁻¹)).toLinearMap)) ∘ₗ
          V_S.subtype) = α := by
  obtain ⟨W, hN, hI, hF, V_S, e₀, R, hR1, hRmul, _, _, _, _, _, _, _, hcomp_avg⟩ :=
    lem_compressed_trace_radical_quotient M hM_symm hM_psd hM_trans hM_one
  refine ⟨W, hN, hI, hF, V_S, e₀, R, hR1, hRmul, ?_⟩
  have h4b_ne : ((4 * b : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < 4 * b := Nat.mul_pos (by norm_num) hb
    exact_mod_cast hpos.ne'
  have havg := hcomp_avg T rep a
  have hcast : ((4 * b : ℕ) : ℝ) = (4 * b : ℝ) := by push_cast; rfl
  rw [← hcast, havg, mul_assoc, hcast, hevent, ← hcast]
  field_simp [h4b_ne]

end BSDArtinCMRM.Proofs
