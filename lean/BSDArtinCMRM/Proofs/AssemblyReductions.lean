-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Proofs.AlgebraicReductionsA
public import BSDArtinCMRM.Proofs.RepTheoryCore
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators Classical
open CategoryTheory

/-! ### Assembly Reductions: Theorem 2.4 Steps 1–2 & Theorem 2.6(ii) (`C = M`)

1. **Theorem 2.4 Step 1 (`cm_step1_idempotent_orbit_iso` & `cm_step1_idempotent_orbit_iso_rat`):**
   Proves the Weil-restriction isotypic decomposition `V ≅ ⨁_i Ind_{H₁}^H (e_{i,1} V)` directly
   from orthogonal `H`-equivariant central idempotents (both over `ℂ` and via `ℚ → ℂ` base change).
2. **Theorem 2.4 Step 2 (`cm_step2_hasTwistedAut_of_complexTensorAction` &
   `cm_step2_hasTwistedAut_of_semilinear`):**
   Wires `Proofs.cm_step2_character_shift_unit` (`z_η ∈ (ℂ ⊗_ℚ M)ˣ`) directly to `HasTwistedAut`
   on ANY `FDRep ℂ D` carrying a `ℂ`-linear `D`-equivariant ring action of `ℂ ⊗_ℚ M` (requiring
   ZERO `ℚ`-form on local `ℓ`-adic Weil representations!), and specializes via `complexTensorAction`
   to the Mordell–Weil `ℚ`-representation `ratBaseChangeFDRep ρQ`.
3. **Theorem 2.6(ii) `C = M` (`exists_skew_unit_of_quad_galois`, `quadCharOfAct`,
   `rm_cm_branch_hasTwistedAut_of_ringAction`, `rm_cm_branch_hasTwistedAut_of_cm_field`):**
   Produces a nonzero skew unit `α ∈ Mˣ` with `c(α) = -α` from any quadratic Galois extension
   `M/E` (`finrank E M = 2`), defines the quadratic character `δ : G →* ℂˣ`, and proves
   `HasTwistedAut V δ` for ANY `FDRep ℂ D` carrying a `D`-semilinear `M`-ring action (requiring
   ZERO `E`-form on local `ℓ`-adic Weil representations!), specializing to `baseChangeFDRep` of
   the Mordell–Weil `E`-representation `mwRepE` for every `σ : E →+* ℝ`.
-/

/-! #### Part 1: Theorem 2.4 Step 1 — Orthogonal Central Idempotent Orbit Decomposition -/

/-- Subrepresentation of `V : FDRep ℂ H` on the range of an `H₁`-invariant projection `p`. -/
noncomputable def idempotentRangeFDRep {H : Type} [Group H]
    (V : FDRep ℂ H) (H₁ : Subgroup H) (p : Module.End ℂ V)
    (hp_comm : ∀ (h : H₁) (v : V), V.ρ (h : H) (p v) = p (V.ρ (h : H) v)) :
    FDRep ℂ H₁ :=
  FDRep.of
    ({ toFun := fun h =>
        { toFun := fun x =>
            ⟨V.ρ (h : H) x.1, by
              rcases x.2 with ⟨v, hv⟩
              refine ⟨V.ρ (h : H) v, ?_⟩
              rw [← hp_comm h v, hv]⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
       map_one' := by ext ⟨x, hx⟩; simp
       map_mul' := fun h₁ h₂ => by ext ⟨x, hx⟩; simp [map_mul] } :
      Representation ℂ H₁ (LinearMap.range p))

/-- **Theorem 2.4 Step 1 (Central-Idempotent Decomposition `V ≅ ⨁_i Ind_{H₁}^H (e_{i,1} V)`):**
Given a finite cyclic group `H`, `V : FDRep ℂ H`, and `numFactors` `H`-orbits of pairwise-orthogonal
idempotent projections `proj i : (H ⧸ stabSub i) → Module.End ℂ V` summing to `id` with
`H`-equivariance `h · proj i q v = proj i (h · q) (h · v)`, constructs an explicit isomorphism
`V ≅ piFDRep fun i => indSubgroupFDRep (stabSub i) (range (proj i 1))`. -/
noncomputable def cm_step1_idempotent_orbit_iso
    {H : Type} [Group H] [Fintype H] [IsCyclic H]
    (V : FDRep ℂ H) (numFactors : ℕ) (stabSub : Fin numFactors → Subgroup H)
    (proj : (i : Fin numFactors) → (H ⧸ stabSub i) → Module.End ℂ V)
    (hproj_idem : ∀ i q, proj i q ∘ₗ proj i q = proj i q)
    (hproj_orth : ∀ i q j r, (i ≠ j ∨ ¬ HEq q r) → proj i q ∘ₗ proj j r = 0)
    (hproj_sum : (∑ i : Fin numFactors,
      letI : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
      letI : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
      ∑ q : H ⧸ stabSub i, proj i q) = LinearMap.id)
    (hproj_equiv : ∀ (h : H) (i : Fin numFactors) (q : H ⧸ stabSub i) (v : V),
      letI : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
      V.ρ h (proj i q v) = proj i ((h : H ⧸ stabSub i) * q) (V.ρ h v)) :
    let factor : (i : Fin numFactors) → FDRep ℂ (stabSub i) := fun i =>
      idempotentRangeFDRep V (stabSub i) (proj i 1) (fun h v => by
        have : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
        have h1 : ((h : H) : H ⧸ stabSub i) = 1 := (QuotientGroup.eq_one_iff (h : H)).mpr h.2
        simpa [h1] using hproj_equiv (h : H) i 1 v)
    V ≅ piFDRep fun i : Fin numFactors => indSubgroupFDRep (stabSub i) (factor i) := by
  classical
  have hnormal : ∀ i : Fin numFactors, (stabSub i).Normal :=
    fun i => Subgroup.normal_of_isMulCommutative (stabSub i)
  have hcomm : ∀ (i : Fin numFactors) (h : stabSub i) (v : V),
      V.ρ (h : H) (proj i 1 v) = proj i 1 (V.ρ (h : H) v) := by
    intro i h v
    have := hnormal i
    have h1 : ((h : H) : H ⧸ stabSub i) = 1 := (QuotientGroup.eq_one_iff (h : H)).mpr h.2
    simpa [h1] using hproj_equiv (h : H) i 1 v
  let factor : (i : Fin numFactors) → FDRep ℂ (stabSub i) := fun i =>
    idempotentRangeFDRep V (stabSub i) (proj i 1) (hcomm i)
  have hproj_conj : ∀ (h : H) (i : Fin numFactors) (q : H ⧸ stabSub i) (v : V),
      letI := hnormal i
      V.ρ h⁻¹ (proj i q (V.ρ h v)) = proj i (((h : H ⧸ stabSub i)⁻¹) * q) v := by
    intro h i q v
    have := hnormal i
    have heq := hproj_equiv h⁻¹ i q (V.ρ h v)
    have hinv : V.ρ h⁻¹ (V.ρ h v) = v := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    have hqinv : ((h⁻¹ : H) : H ⧸ stabSub i) = ((h : H ⧸ stabSub i))⁻¹ := rfl
    rw [heq, hinv, hqinv]
  have hproj_fix : ∀ (i : Fin numFactors) (x : LinearMap.range (proj i 1)),
      proj i 1 x.1 = x.1 := by
    intro i x
    rcases x with ⟨x, v, hv⟩
    dsimp only
    rw [← hv]
    exact LinearMap.congr_fun (hproj_idem i 1) v
  have hproj_orth_apply : ∀ (i j : Fin numFactors) (q : H ⧸ stabSub i) (r : H ⧸ stabSub j) (v : V),
      (i ≠ j ∨ ¬ HEq q r) → proj i q (proj j r v) = 0 := fun i j q r v h =>
    LinearMap.congr_fun (hproj_orth i q j r h) v
  let toFunLin : V → (piFDRep fun i : Fin numFactors => indSubgroupFDRep (stabSub i) (factor i)) :=
    fun v i =>
      ⟨fun h => ⟨proj i 1 (V.ρ h v), ⟨V.ρ h v, rfl⟩⟩, fun h₁ h => by
        apply Subtype.ext
        change proj i 1 (V.ρ ((h₁ : H) * h) v) = V.ρ (h₁ : H) (proj i 1 (V.ρ h v))
        rw [map_mul, Module.End.mul_apply, hcomm i h₁ (V.ρ h v)]⟩
  let invFunLin : (piFDRep fun i : Fin numFactors => indSubgroupFDRep (stabSub i) (factor i)) → V :=
    fun fs =>
      ∑ i : Fin numFactors,
        letI := hnormal i
        letI : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
        ∑ q : H ⧸ stabSub i, V.ρ (Quotient.out q)⁻¹ ((fs i).1 (Quotient.out q)).1
  have hrep_indep : ∀ (i : Fin numFactors)
      (f : indSubgroupFDRep (stabSub i) (factor i)) (g₁ g₂ : H),
      (g₁ : H ⧸ stabSub i) = (g₂ : H ⧸ stabSub i) →
      V.ρ g₁⁻¹ (f.1 g₁).1 = V.ρ g₂⁻¹ (f.1 g₂).1 := by
    intro i f g₁ g₂ hq
    have := hnormal i
    have hmem : g₁ * g₂⁻¹ ∈ stabSub i := by
      rw [← QuotientGroup.eq_one_iff]
      change (g₁ : H ⧸ stabSub i) * (g₂ : H ⧸ stabSub i)⁻¹ = 1
      rw [hq, mul_inv_cancel]
    let h₁ : stabSub i := ⟨g₁ * g₂⁻¹, hmem⟩
    have hg1 : g₁ = (h₁ : H) * g₂ := by simp [h₁]
    have hf := congrArg Subtype.val (f.2 h₁ g₂)
    change (f.1 ((h₁ : H) * g₂)).1 = V.ρ (h₁ : H) (f.1 g₂).1 at hf
    rw [hg1, hf, ← Module.End.mul_apply, ← map_mul]
    have hgrp : ((h₁ : H) * g₂)⁻¹ * (h₁ : H) = g₂⁻¹ := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [hgrp]
  let eLin : (V : Type) ≃ₗ[ℂ]
      (piFDRep fun i : Fin numFactors => indSubgroupFDRep (stabSub i) (factor i) : Type) :=
    { toFun := toFunLin
      invFun := invFunLin
      map_add' := fun u v => funext fun i => Subtype.ext (funext fun h => Subtype.ext (by
        change proj i 1 (V.ρ h (u + v)) = proj i 1 (V.ρ h u) + proj i 1 (V.ρ h v)
        simp [map_add]))
      map_smul' := fun c v => funext fun i => Subtype.ext (funext fun h => Subtype.ext (by
        change proj i 1 (V.ρ h (c • v)) = c • proj i 1 (V.ρ h v)
        simp [map_smul]))
      left_inv := fun v => by
        dsimp only [toFunLin, invFunLin]
        have hinner : ∀ i : Fin numFactors,
            letI := hnormal i
            letI : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
            ∑ q : H ⧸ stabSub i, V.ρ (Quotient.out q)⁻¹ (proj i 1 (V.ρ (Quotient.out q) v)) =
              ∑ q : H ⧸ stabSub i, proj i q v := by
          intro i
          have := hnormal i
          let : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
          have hterm : ∀ q : H ⧸ stabSub i,
              V.ρ (Quotient.out q)⁻¹ (proj i 1 (V.ρ (Quotient.out q) v)) = proj i q⁻¹ v := by
            intro q
            rw [hproj_conj (Quotient.out q) i 1 v, mul_one]
            have hq : ((Quotient.out q : H) : H ⧸ stabSub i) = q := QuotientGroup.out_eq' q
            rw [hq]
          simp_rw [hterm]
          exact Fintype.sum_equiv (Equiv.inv (H ⧸ stabSub i)) _ _ fun _ => rfl
        have hsum_eq :
            ∑ i : Fin numFactors,
              (letI := hnormal i
               letI : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
               ∑ q : H ⧸ stabSub i, V.ρ (Quotient.out q)⁻¹ (proj i 1 (V.ρ (Quotient.out q) v))) =
            ∑ i : Fin numFactors,
              (letI := hnormal i
               letI : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
               ∑ q : H ⧸ stabSub i, proj i q v) :=
          Finset.sum_congr rfl fun i _ => hinner i
        rw [hsum_eq]
        have hsum_v := LinearMap.congr_fun hproj_sum v
        simp only [LinearMap.sum_apply, LinearMap.id_apply] at hsum_v
        exact hsum_v
      right_inv := fun fs => funext fun i => Subtype.ext (funext fun h => Subtype.ext (by
        dsimp only [toFunLin, invFunLin]
        have := hnormal i
        let : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
        rw [map_sum, map_sum]
        have houter : ∀ j : Fin numFactors,
            letI := hnormal j
            letI : Fintype (H ⧸ stabSub j) := Fintype.ofFinite (H ⧸ stabSub j)
            proj i 1 (V.ρ h (∑ q : H ⧸ stabSub j,
              V.ρ (Quotient.out q)⁻¹ ((fs j).1 (Quotient.out q)).1)) =
            if j = i then ((fs i).1 h).1 else 0 := by
          intro j
          have := hnormal j
          let : Fintype (H ⧸ stabSub j) := Fintype.ofFinite (H ⧸ stabSub j)
          rw [map_sum, map_sum]
          have hterm : ∀ q : H ⧸ stabSub j,
              proj i 1 (V.ρ h (V.ρ (Quotient.out q)⁻¹ ((fs j).1 (Quotient.out q)).1)) =
              if hj : j = i then
                if q = (h : H ⧸ stabSub j) then ((fs i).1 h).1 else 0
              else 0 := by
            intro q
            have hfix : ((fs j).1 (Quotient.out q)).1 =
                proj j 1 ((fs j).1 (Quotient.out q)).1 := (hproj_fix j _).symm
            have hmul_act : V.ρ h (V.ρ (Quotient.out q)⁻¹ ((fs j).1 (Quotient.out q)).1) =
                V.ρ (h * (Quotient.out q)⁻¹) ((fs j).1 (Quotient.out q)).1 := by
              rw [map_mul]; rfl
            rw [hmul_act]
            conv_lhs => rw [hfix]
            rw [hproj_equiv (h * (Quotient.out q)⁻¹) j 1, mul_one]
            have hqout : (((Quotient.out q : H) : H ⧸ stabSub j)) = q := QuotientGroup.out_eq' q
            have hqshift : ((h * (Quotient.out q)⁻¹ : H) : H ⧸ stabSub j) =
                (h : H ⧸ stabSub j) * q⁻¹ := by
              change (h : H ⧸ stabSub j) * ((Quotient.out q : H) : H ⧸ stabSub j)⁻¹ = _
              rw [hqout]
            rw [hqshift]
            by_cases hj : j = i
            · subst hj
              simp only [↓reduceDIte]
              by_cases hqh : q = (h : H ⧸ stabSub j)
              · subst hqh
                simp only [↓reduceIte, mul_inv_cancel]
                have hidem1 : proj j 1 (proj j 1 (V.ρ (h * (Quotient.out (h : H ⧸ stabSub j))⁻¹)
                    ((fs j).1 (Quotient.out (h : H ⧸ stabSub j))).1)) =
                    proj j 1 (V.ρ (h * (Quotient.out (h : H ⧸ stabSub j))⁻¹)
                    ((fs j).1 (Quotient.out (h : H ⧸ stabSub j))).1) :=
                  LinearMap.congr_fun (hproj_idem j 1) _
                rw [hidem1, ← hmul_act]
                have h1 := hrep_indep j (fs j) (Quotient.out (h : H ⧸ stabSub j)) h
                  (QuotientGroup.out_eq' _)
                rw [h1]
                have hhh : V.ρ h (V.ρ h⁻¹ ((fs j).1 h).1) = ((fs j).1 h).1 := by
                  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
                rw [hhh]
                exact hproj_fix j ((fs j).1 h)
              · simp only [hqh, ↓reduceIte]
                have hne1 : (1 : H ⧸ stabSub j) ≠ (h : H ⧸ stabSub j) * q⁻¹ := by
                  intro heq
                  apply hqh
                  exact (mul_inv_eq_one.mp heq.symm).symm
                exact hproj_orth_apply j j 1 ((h : H ⧸ stabSub j) * q⁻¹) _
                  (Or.inr fun hheq => hne1 (eq_of_heq hheq))
            · simp only [hj, ↓reduceDIte]
              exact hproj_orth_apply i j 1 ((h : H ⧸ stabSub j) * q⁻¹) _ (Or.inl (Ne.symm hj))
          simp_rw [hterm]
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        have houter_sum :
            ∑ j : Fin numFactors,
              (letI := hnormal j
               letI : Fintype (H ⧸ stabSub j) := Fintype.ofFinite (H ⧸ stabSub j)
               proj i 1 (V.ρ h (∑ q : H ⧸ stabSub j,
                 V.ρ (Quotient.out q)⁻¹ ((fs j).1 (Quotient.out q)).1))) =
            ∑ j : Fin numFactors, (if j = i then ((fs i).1 h).1 else 0) :=
          Finset.sum_congr rfl fun j _ => houter j
        rw [houter_sum]
        simp)) }
  refine mkFDRepIso eLin (fun g v => funext fun i => Subtype.ext (funext fun h => Subtype.ext ?_))
  change proj i 1 (V.ρ h (V.ρ g v)) = proj i 1 (V.ρ (h * g) v)
  rw [map_mul]; rfl

/-- Helper: two `ℂ`-linear maps `TensorProduct ℚ ℂ W →ₗ[ℂ] U` agreeing on pure tensors `c ⊗ w`
are equal. -/
lemma linearMap_ratTensor_ext {W U : Type*} [AddCommGroup W] [Module ℚ W]
    [AddCommGroup U] [Module ℂ U]
    {f g : TensorProduct ℚ ℂ W →ₗ[ℂ] U}
    (h : ∀ (c : ℂ) (w : W), f (TensorProduct.tmul ℚ c w) = g (TensorProduct.tmul ℚ c w)) :
    f = g := by
  ext x
  refine TensorProduct.inductionOn x h fun x₁ x₂ h₁ h₂ => ?_
  rw [map_add, map_add, h₁, h₂]

/-- Base-change commutes with taking the range of a `ℚ`-linear idempotent `p`:
`ℂ ⊗_ℚ (range p) ≅ range (id_ℂ ⊗ p)` as `FDRep ℂ H₁`. -/
noncomputable def baseChangeIdempotentRangeIso {H : Type} [Group H] {W : Type}
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (ρQ : Representation ℚ H W) (H₁ : Subgroup H) (p : Module.End ℚ W)
    (hp_idem : p ∘ₗ p = p)
    (hp_comm : ∀ (h : H₁) (w : W), ρQ (h : H) (p w) = p (ρQ (h : H) w)) :
    let pC : Module.End ℂ (ratBaseChangeFDRep ρQ) := LinearMap.baseChange ℂ p
    have hpC_comm : ∀ (h : H₁) (v : ratBaseChangeFDRep ρQ),
        (ratBaseChangeFDRep ρQ).ρ (h : H) (pC v) =
          pC ((ratBaseChangeFDRep ρQ).ρ (h : H) v) := by
      intro h
      exact LinearMap.congr_fun
        (linearMap_ratTensor_ext (f := ((ratBaseChangeFDRep ρQ).ρ (h : H)).comp pC)
          (g := pC.comp ((ratBaseChangeFDRep ρQ).ρ (h : H))) fun c w => by
          change TensorProduct.tmul ℚ c (ρQ (h : H) (p w)) = TensorProduct.tmul ℚ c (p (ρQ (h : H) w))
          rw [hp_comm h w])
    idempotentRangeFDRep (ratBaseChangeFDRep ρQ) H₁ pC hpC_comm ≅
      ratBaseChangeFDRep (idempotentRangeRepQ ρQ H₁ p hp_comm) := by
  let pC : Module.End ℂ (ratBaseChangeFDRep ρQ) := LinearMap.baseChange ℂ p
  have hpC_comm : ∀ (h : H₁) (v : ratBaseChangeFDRep ρQ),
      (ratBaseChangeFDRep ρQ).ρ (h : H) (pC v) =
        pC ((ratBaseChangeFDRep ρQ).ρ (h : H) v) := fun h =>
    LinearMap.congr_fun
      (linearMap_ratTensor_ext (f := ((ratBaseChangeFDRep ρQ).ρ (h : H)).comp pC)
        (g := pC.comp ((ratBaseChangeFDRep ρQ).ρ (h : H))) fun c w => by
        change TensorProduct.tmul ℚ c (ρQ (h : H) (p w)) = TensorProduct.tmul ℚ c (p (ρQ (h : H) w))
        rw [hp_comm h w])
  let pToRange : W →ₗ[ℚ] LinearMap.range p := LinearMap.rangeRestrict p
  let incl : LinearMap.range p →ₗ[ℚ] W := (LinearMap.range p).subtype
  let toMap : TensorProduct ℚ ℂ W →ₗ[ℂ] TensorProduct ℚ ℂ (LinearMap.range p) :=
    LinearMap.baseChange ℂ pToRange
  let fromMap : TensorProduct ℚ ℂ (LinearMap.range p) →ₗ[ℂ] TensorProduct ℚ ℂ W :=
    LinearMap.baseChange ℂ incl
  have hfrom_mem : ∀ u : TensorProduct ℚ ℂ (LinearMap.range p), fromMap u ∈ LinearMap.range pC := by
    intro u
    refine ⟨fromMap u, ?_⟩
    exact LinearMap.congr_fun
      (linearMap_ratTensor_ext (f := pC.comp fromMap) (g := fromMap) fun c x => by
        rcases x with ⟨x, w, hw⟩
        have hpx : p x = x := by rw [← hw]; exact LinearMap.congr_fun hp_idem w
        change TensorProduct.tmul ℚ c (p x) = TensorProduct.tmul ℚ c x
        rw [hpx]) u
  have hleft : fromMap.comp (toMap.comp pC) = pC :=
    linearMap_ratTensor_ext fun c w => by
      have hpp : p (p w) = p w := LinearMap.congr_fun hp_idem w
      change TensorProduct.tmul ℚ c (p (p w)) = TensorProduct.tmul ℚ c (p w)
      rw [hpp]
  have hright : toMap.comp fromMap = LinearMap.id :=
    linearMap_ratTensor_ext fun c x => by
      rcases x with ⟨x, w, hw⟩
      have hpx : p x = x := by rw [← hw]; exact LinearMap.congr_fun hp_idem w
      change TensorProduct.tmul ℚ c (⟨p x, ⟨x, rfl⟩⟩ : LinearMap.range p) =
        TensorProduct.tmul ℚ c (⟨x, ⟨w, hw⟩⟩ : LinearMap.range p)
      congr 1; exact Subtype.ext hpx
  let eLin : (idempotentRangeFDRep (ratBaseChangeFDRep ρQ) H₁ pC hpC_comm : Type) ≃ₗ[ℂ]
      (ratBaseChangeFDRep (idempotentRangeRepQ ρQ H₁ p hp_comm) : Type) :=
    { toFun := fun x => toMap x.1
      invFun := fun u => ⟨fromMap u, hfrom_mem u⟩
      map_add' := fun _ _ => toMap.map_add _ _
      map_smul' := fun _ _ => toMap.map_smul _ _
      left_inv := fun x => by
        rcases x with ⟨x, v, hv⟩
        apply Subtype.ext
        change fromMap (toMap x) = x
        rw [← hv]
        exact LinearMap.congr_fun hleft v
      right_inv := fun u => LinearMap.congr_fun hright u }
  refine mkFDRepIso eLin (fun h x => ?_)
  have hall : toMap.comp ((ratBaseChangeFDRep ρQ).ρ (h : H)) =
      ((ratBaseChangeFDRep (idempotentRangeRepQ ρQ H₁ p hp_comm)).ρ h).comp toMap :=
    linearMap_ratTensor_ext fun c w => by
      change TensorProduct.tmul ℚ c (⟨p (ρQ (h : H) w), ⟨ρQ (h : H) w, rfl⟩⟩ : LinearMap.range p) =
        TensorProduct.tmul ℚ c (⟨ρQ (h : H) (p w), ⟨ρQ (h : H) w, (hp_comm h w).symm⟩⟩ : LinearMap.range p)
      congr 1; exact Subtype.ext (hp_comm h w).symm
  exact LinearMap.congr_fun hall x.1

/-- Local functoriality of `indSubgroupFDRep` on isomorphisms (avoids importing `CyclicDescentScaling`). -/
noncomputable def indMapIsoLocal {G : Type} [Group G] [Fintype G] (H : Subgroup G)
    {τ₁ τ₂ : FDRep ℂ H} (e : τ₁ ≅ τ₂) :
    indSubgroupFDRep H τ₁ ≅ indSubgroupFDRep H τ₂ :=
  let eInd : (indSubgroupFDRep H τ₁ : Type) ≃ₗ[ℂ] (indSubgroupFDRep H τ₂ : Type) :=
    { toFun := fun f =>
        ⟨fun g => fdrepHomLinear e.hom (f.1 g), fun h g => by
          change fdrepHomLinear e.hom (f.1 ((h : G) * g)) =
            τ₂.ρ h (fdrepHomLinear e.hom (f.1 g))
          rw [f.2 h g, fdrep_hom_comm e.hom h (f.1 g)]⟩
      invFun := fun f =>
        ⟨fun g => fdrepHomLinear e.inv (f.1 g), fun h g => by
          change fdrepHomLinear e.inv (f.1 ((h : G) * g)) =
            τ₁.ρ h (fdrepHomLinear e.inv (f.1 g))
          rw [f.2 h g, fdrep_hom_comm e.inv h (f.1 g)]⟩
      map_add' := fun _ _ => Subtype.ext (funext fun g => (fdrepHomLinear e.hom).map_add _ _)
      map_smul' := fun c _ => Subtype.ext (funext fun g => (fdrepHomLinear e.hom).map_smul c _)
      left_inv := fun f => Subtype.ext (funext fun g => by
        have h : fdrepHomLinear (e.hom ≫ e.inv) (f.1 g) = f.1 g := by rw [e.hom_inv_id]; rfl
        exact h)
      right_inv := fun f => Subtype.ext (funext fun g => by
        have h : fdrepHomLinear (e.inv ≫ e.hom) (f.1 g) = f.1 g := by rw [e.inv_hom_id]; rfl
        exact h) }
  mkFDRepIso eInd (fun _ _ => Subtype.ext rfl)

/-- **Theorem 2.4 Step 1 over `ℚ`:** Orthogonal `H`-equivariant `ℚ`-idempotents on `ρQ` directly
prove `ratBaseChangeFDRep ρQ ≅ ⨁_i Ind_{H₁}^H (ratBaseChangeFDRep (range (projQ i 1)))`! -/
noncomputable def cm_step1_idempotent_orbit_iso_rat
    {H W : Type} [Group H] [Fintype H] [IsCyclic H]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (ρQ : Representation ℚ H W) (numFactors : ℕ) (stabSub : Fin numFactors → Subgroup H)
    (projQ : (i : Fin numFactors) → (H ⧸ stabSub i) → Module.End ℚ W)
    (hproj_idem : ∀ i q, projQ i q ∘ₗ projQ i q = projQ i q)
    (hproj_orth : ∀ i q j r, (i ≠ j ∨ ¬ HEq q r) → projQ i q ∘ₗ projQ j r = 0)
    (hproj_sum : (∑ i : Fin numFactors,
      letI : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
      letI : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
      ∑ q : H ⧸ stabSub i, projQ i q) = LinearMap.id)
    (hproj_equiv : ∀ (h : H) (i : Fin numFactors) (q : H ⧸ stabSub i) (w : W),
      letI : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
      ρQ h (projQ i q w) = projQ i ((h : H ⧸ stabSub i) * q) (ρQ h w)) :
    let factorQ : (i : Fin numFactors) → Representation ℚ (stabSub i) (LinearMap.range (projQ i 1)) :=
      fun i => idempotentRangeRepQ ρQ (stabSub i) (projQ i 1) (fun h w => by
        have : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
        have h1 : ((h : H) : H ⧸ stabSub i) = 1 := (QuotientGroup.eq_one_iff (h : H)).mpr h.2
        simpa [h1] using hproj_equiv (h : H) i 1 w)
    ratBaseChangeFDRep ρQ ≅
      piFDRep fun i : Fin numFactors =>
        indSubgroupFDRep (stabSub i) (ratBaseChangeFDRep (factorQ i)) := by
  classical
  let projC : (i : Fin numFactors) → (H ⧸ stabSub i) → Module.End ℂ (TensorProduct ℚ ℂ W) :=
    fun i q => LinearMap.baseChange ℂ (projQ i q)
  have hidemC : ∀ i q, projC i q ∘ₗ projC i q = projC i q := fun i q =>
    linearMap_ratTensor_ext fun c w => by
      have hpp : projQ i q (projQ i q w) = projQ i q w := LinearMap.congr_fun (hproj_idem i q) w
      change TensorProduct.tmul ℚ c (projQ i q (projQ i q w)) = TensorProduct.tmul ℚ c (projQ i q w)
      rw [hpp]
  have horthC : ∀ i q j r, (i ≠ j ∨ ¬ HEq q r) → projC i q ∘ₗ projC j r = 0 := fun i q j r h =>
    linearMap_ratTensor_ext fun c w => by
      have h0 : projQ i q (projQ j r w) = 0 := LinearMap.congr_fun (hproj_orth i q j r h) w
      change TensorProduct.tmul ℚ c (projQ i q (projQ j r w)) = 0
      rw [h0, TensorProduct.tmul_zero]
  have hsumC : (∑ i : Fin numFactors,
      letI : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
      letI : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
      ∑ q : H ⧸ stabSub i, projC i q) = LinearMap.id :=
    linearMap_ratTensor_ext fun c w => by
      simp only [LinearMap.sum_apply, LinearMap.id_apply]
      have htmul : ∀ (i : Fin numFactors),
          letI : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
          letI : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
          ∑ q : H ⧸ stabSub i, projC i q (TensorProduct.tmul ℚ c w) =
            TensorProduct.tmul ℚ c (∑ q : H ⧸ stabSub i, projQ i q w) := by
        intro i
        have : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
        let : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
        rw [TensorProduct.tmul_sum]; rfl
      have h1 :
          ∑ i : Fin numFactors,
            (letI : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
             letI : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
             ∑ q : H ⧸ stabSub i, projC i q (TensorProduct.tmul ℚ c w)) =
          ∑ i : Fin numFactors,
            (letI : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
             letI : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
             TensorProduct.tmul ℚ c (∑ q : H ⧸ stabSub i, projQ i q w)) :=
        Finset.sum_congr rfl fun i _ => htmul i
      rw [h1, ← TensorProduct.tmul_sum]
      have hw := LinearMap.congr_fun hproj_sum w
      simp only [LinearMap.sum_apply, LinearMap.id_apply] at hw
      rw [hw]
  have hequivC : ∀ (h : H) (i : Fin numFactors) (q : H ⧸ stabSub i) (v : ratBaseChangeFDRep ρQ),
      letI : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
      (ratBaseChangeFDRep ρQ).ρ h (projC i q v) =
        projC i ((h : H ⧸ stabSub i) * q) ((ratBaseChangeFDRep ρQ).ρ h v) := by
    intro h i q
    have : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
    exact LinearMap.congr_fun
      (linearMap_ratTensor_ext (f := ((ratBaseChangeFDRep ρQ).ρ h).comp (projC i q))
        (g := (projC i ((h : H ⧸ stabSub i) * q)).comp ((ratBaseChangeFDRep ρQ).ρ h)) fun c w => by
        change TensorProduct.tmul ℚ c (ρQ h (projQ i q w)) =
          TensorProduct.tmul ℚ c (projQ i ((h : H ⧸ stabSub i) * q) (ρQ h w))
        rw [hproj_equiv h i q w])
  have hcommC : ∀ (i : Fin numFactors) (h : stabSub i) (v : ratBaseChangeFDRep ρQ),
      (ratBaseChangeFDRep ρQ).ρ (h : H) (projC i 1 v) =
        projC i 1 ((ratBaseChangeFDRep ρQ).ρ (h : H) v) := by
    intro i h v
    have : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
    have h1 : ((h : H) : H ⧸ stabSub i) = 1 := (QuotientGroup.eq_one_iff (h : H)).mpr h.2
    have h2 := hequivC (h : H) i 1 v
    rw [h1, one_mul] at h2
    exact h2
  have hstep1 := cm_step1_idempotent_orbit_iso (ratBaseChangeFDRep ρQ) numFactors stabSub projC
    hidemC horthC hsumC hequivC
  have hcomp : ∀ i : Fin numFactors,
      indSubgroupFDRep (stabSub i)
        (idempotentRangeFDRep (ratBaseChangeFDRep ρQ) (stabSub i) (projC i 1) (hcommC i)) ≅
      indSubgroupFDRep (stabSub i)
        (ratBaseChangeFDRep
          (idempotentRangeRepQ ρQ (stabSub i) (projQ i 1) (fun h w => by
            have : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
            have h1 : ((h : H) : H ⧸ stabSub i) = 1 := (QuotientGroup.eq_one_iff (h : H)).mpr h.2
            simpa [h1] using hproj_equiv (h : H) i 1 w))) := fun i =>
    indMapIsoLocal (stabSub i) (baseChangeIdempotentRangeIso ρQ (stabSub i) (projQ i 1) (hproj_idem i 1) _)
  let hpiIso :
      piFDRep (fun i : Fin numFactors =>
        indSubgroupFDRep (stabSub i)
          (idempotentRangeFDRep (ratBaseChangeFDRep ρQ) (stabSub i) (projC i 1) (hcommC i))) ≅
      piFDRep (fun i : Fin numFactors =>
        indSubgroupFDRep (stabSub i)
          (ratBaseChangeFDRep
            (idempotentRangeRepQ ρQ (stabSub i) (projQ i 1) (fun h w => by
              have : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
              have h1 : ((h : H) : H ⧸ stabSub i) = 1 := (QuotientGroup.eq_one_iff (h : H)).mpr h.2
              simpa [h1] using hproj_equiv (h : H) i 1 w)))) :=
    mkFDRepIso
      { toFun := fun v i => fdrepHomLinear (hcomp i).hom (v i)
        invFun := fun w i => fdrepHomLinear (hcomp i).inv (w i)
        map_add' := fun _ _ => funext fun i => (fdrepHomLinear (hcomp i).hom).map_add _ _
        map_smul' := fun _ _ => funext fun i => (fdrepHomLinear (hcomp i).hom).map_smul _ _
        left_inv := fun v => funext fun i => by
          have h : fdrepHomLinear ((hcomp i).hom ≫ (hcomp i).inv) (v i) = v i := by
            rw [(hcomp i).hom_inv_id]; rfl
          exact h
        right_inv := fun w => funext fun i => by
          have h : fdrepHomLinear ((hcomp i).inv ≫ (hcomp i).hom) (w i) = w i := by
            rw [(hcomp i).inv_hom_id]; rfl
          exact h }
      (fun g v => funext fun i => fdrep_hom_comm (hcomp i).hom g (v i))
  exact hstep1 ≪≫ hpiIso

/-! #### Part 2: Theorem 2.4 Step 2 — Wiring `cm_step2_character_shift_unit` to `HasTwistedAut` -/

/-- **Theorem 2.4 Step 2 (Pure Complex Version — ZERO `ℚ`-form assumed on `V`):**
Given a finite cyclic group `H₁`, subgroup `H₀ ≤ H₁`, Galois number field extension `M / M₀`
with `[M : M₀] = H₀.index`, `act : H₁ →* (M ≃ₐ[M₀] M)` with `act.ker = H₀`, and ANY group `D`
mapping via `φ : D →* H₁` with ANY complex representation `V : FDRep ℂ D` carrying a `ℂ`-linear
ring action `actAlg : TensorProduct ℚ ℂ M →+* Module.End ℂ V` (`actAlg (a • t) = a • actAlg t`)
intertwining `D` with `id ⊗ act (φ d)`, proves `HasTwistedAut V (η.1.comp φ)` for EVERY
`η : QuotChars H₀`!

Applies directly to local `ℓ`-adic Weil representations `D.localV v` over `ℂ` WITHOUT assuming any
rational form of `H¹_ét`, as well as to Mordell–Weil `ℂ ⊗_ℚ (A₁(K) ⊗ ℚ)` below. -/
theorem cm_step2_hasTwistedAut_of_complexTensorAction
    {H₁ M₀ M D : Type} [Group H₁] [Fintype H₁] [IsCyclic H₁]
    [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] [IsGalois M₀ M]
    [Group D]
    (H₀ : Subgroup H₁)
    (hfin : Module.finrank M₀ M = H₀.index)
    (act : H₁ →* (M ≃ₐ[M₀] M))
    (hker : act.ker = H₀)
    (φ : D →* H₁)
    (V : FDRep ℂ D)
    (actAlg : TensorProduct ℚ ℂ M →+* Module.End ℂ V)
    (hact_smul : ∀ (a : ℂ) (t : TensorProduct ℚ ℂ M) (v : V), actAlg (a • t) v = a • actAlg t v)
    (hact_equiv : ∀ (d : D) (t : TensorProduct ℚ ℂ M) (v : V),
      V.ρ d (actAlg t v) =
        actAlg (Algebra.TensorProduct.map (AlgHom.id ℚ ℂ) ((act (φ d)).toAlgHom.restrictScalars ℚ) t)
          (V.ρ d v))
    (η : QuotChars H₀) :
    HasTwistedAut V (η.1.comp φ) := by
  classical
  have : H₀.Normal := Subgroup.normal_of_isMulCommutative H₀
  let : Fintype (H₁ ⧸ H₀) := Fintype.ofFinite (H₁ ⧸ H₀)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H₁)
  set m : ℕ := H₀.index
  have hm_pos : 0 < m := by
    rw [Nat.pos_iff_ne_zero]
    exact Subgroup.index_ne_zero_of_finite
  have hcardQ : Fintype.card (H₁ ⧸ H₀) = m := by
    rw [← Nat.card_eq_fintype_card]
    exact (Subgroup.index_eq_card H₀).symm
  have hg_pow_mem : g ^ m ∈ H₀ := by
    rw [← QuotientGroup.eq_one_iff]
    change (g : H₁ ⧸ H₀) ^ m = 1
    rw [← hcardQ, pow_card_eq_one]
  have hord_act : orderOf (act g) = m := by
    apply orderOf_eq_of_pow_and_pow_div_prime hm_pos
    · rw [← map_pow]
      change g ^ m ∈ act.ker
      rw [hker]
      exact hg_pow_mem
    · intro p hp hdvd hpow
      have hmem : g ^ (m / p) ∈ H₀ := by
        rw [← hker, MonoidHom.mem_ker, map_pow]
        exact hpow
      have hq1 : (g : H₁ ⧸ H₀) ^ (m / p) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
      have hgenQ : ∀ q : H₁ ⧸ H₀, q ∈ Subgroup.zpowers (g : H₁ ⧸ H₀) := by
        intro q
        refine QuotientGroup.induction_on q fun x => ?_
        rcases Subgroup.mem_zpowers_iff.mp (hg x) with ⟨k, rfl⟩
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
      have hordQ : orderOf (g : H₁ ⧸ H₀) = m := by
        rw [← hcardQ, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hgenQ]
      have hdvd2 : orderOf (g : H₁ ⧸ H₀) ∣ m / p := orderOf_dvd_of_pow_eq_one hq1
      rw [hordQ] at hdvd2
      have hlt : m / p < m := Nat.div_lt_self hm_pos hp.one_lt
      have hpos2 : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) hp.pos
      exact absurd (Nat.le_of_dvd hpos2 hdvd2) (not_le.mpr hlt)
  have hζ_pow : (η.1 g) ^ m = 1 := by
    rw [← map_pow]
    exact η.2 (g ^ m) hg_pow_mem
  obtain ⟨z, hz_g⟩ := Proofs.cm_step2_character_shift_unit m hm_pos (act g) hord_act hfin (η.1 g) hζ_pow
  have hz_all : ∀ h : H₁,
      Algebra.TensorProduct.map (AlgHom.id ℚ ℂ) ((act h).toAlgHom.restrictScalars ℚ)
        (z : TensorProduct ℚ ℂ M) = (η.1 h : ℂ) • (z : TensorProduct ℚ ℂ M) := by
    let stepMap : H₁ → (TensorProduct ℚ ℂ M →ₗ[ℚ] TensorProduct ℚ ℂ M) := fun h =>
      (Algebra.TensorProduct.map (AlgHom.id ℚ ℂ) ((act h).toAlgHom.restrictScalars ℚ)).toLinearMap
    have hstep_mul : ∀ h₁ h₂ : H₁, stepMap (h₁ * h₂) = (stepMap h₁).comp (stepMap h₂) := by
      intro h₁ h₂
      apply TensorProduct.ext'
      intro c x
      change TensorProduct.tmul ℚ c (act (h₁ * h₂) x) = TensorProduct.tmul ℚ c (act h₁ (act h₂ x))
      rw [map_mul]; rfl
    have hstep_one : stepMap 1 = LinearMap.id := by
      apply TensorProduct.ext'
      intro c x
      change TensorProduct.tmul ℚ c (act 1 x) = TensorProduct.tmul ℚ c x
      rw [map_one]; rfl
    have hstep_smulC : ∀ (h : H₁) (a : ℂ) (t : TensorProduct ℚ ℂ M),
        stepMap h (a • t) = a • stepMap h t := by
      intro h a t
      refine TensorProduct.inductionOn t ?_ ?_
      · intro c x
        change TensorProduct.tmul ℚ (a * c) (act h x) = a • TensorProduct.tmul ℚ c (act h x)
        rw [TensorProduct.smul_tmul', smul_eq_mul]
      · intro t₁ t₂ h₁ h₂
        rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
    have hz_nat : ∀ n : ℕ, stepMap (g ^ n) (z : TensorProduct ℚ ℂ M) =
        ((η.1 (g ^ n) : ℂˣ) : ℂ) • (z : TensorProduct ℚ ℂ M) := by
      intro n
      induction n with
      | zero => simp [hstep_one]
      | succ k ih =>
        rw [pow_succ', hstep_mul, LinearMap.comp_apply, ih, hstep_smulC,
          show stepMap g (z : TensorProduct ℚ ℂ M) = (η.1 g : ℂ) • (z : TensorProduct ℚ ℂ M) from hz_g,
          smul_smul, map_mul, Units.val_mul, mul_comm]
    intro h
    rcases Subgroup.mem_zpowers_iff.mp (hg h) with ⟨k, rfl⟩
    have hfin_pow : ∃ n : ℕ, g ^ k = g ^ n := by
      let r : ℕ := Int.natMod k (Fintype.card H₁)
      refine ⟨r, ?_⟩
      have hdiv : (Fintype.card H₁ : ℤ) ∣ k - (r : ℤ) := by
        have h0 : 0 ≤ k % (Fintype.card H₁ : ℤ) :=
          Int.emod_nonneg k (Int.natCast_ne_zero.mpr Fintype.card_ne_zero)
        have hr : (r : ℤ) = k % (Fintype.card H₁ : ℤ) := Int.toNat_of_nonneg h0
        refine ⟨k / (Fintype.card H₁ : ℤ), ?_⟩
        have := Int.mul_ediv_add_emod k (Fintype.card H₁ : ℤ)
        linarith
      rcases hdiv with ⟨q, hq⟩
      have hk : k = (r : ℤ) + (Fintype.card H₁ : ℤ) * q := by linarith
      rw [hk, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, pow_card_eq_one, one_zpow, mul_one]
    rcases hfin_pow with ⟨n, hn⟩
    rw [hn]
    exact hz_nat n
  let α : (V : Type) ≃ₗ[ℂ] (V : Type) :=
    { toFun := actAlg (z : TensorProduct ℚ ℂ M)
      invFun := actAlg ((z⁻¹ : (TensorProduct ℚ ℂ M)ˣ) : TensorProduct ℚ ℂ M)
      map_add' := (actAlg (z : TensorProduct ℚ ℂ M)).map_add
      map_smul' := (actAlg (z : TensorProduct ℚ ℂ M)).map_smul
      left_inv := fun v => by
        change (actAlg (z⁻¹ : (TensorProduct ℚ ℂ M)ˣ) * actAlg (z : TensorProduct ℚ ℂ M)) v = v
        rw [← map_mul, Units.inv_mul, map_one]; rfl
      right_inv := fun v => by
        change (actAlg (z : TensorProduct ℚ ℂ M) * actAlg (z⁻¹ : (TensorProduct ℚ ℂ M)ˣ)) v = v
        rw [← map_mul, Units.mul_inv, map_one]; rfl }
  refine ⟨α, fun d v => ?_⟩
  change V.ρ d (actAlg (z : TensorProduct ℚ ℂ M) v) =
    ((η.1 (φ d) : ℂˣ) : ℂ) • actAlg (z : TensorProduct ℚ ℂ M) (V.ρ d v)
  rw [hact_equiv d (z : TensorProduct ℚ ℂ M) v, hz_all (φ d), hact_smul]

/-- Left multiplication by `x : M` as a `ℚ`-linear endomorphism of `W`. -/
noncomputable def mulByMLinearQ {M W : Type} [Field M] [Algebra ℚ M]
    [AddCommGroup W] [Module ℚ W] [Module M W] [IsScalarTower ℚ M W] (x : M) :
    Module.End ℚ W where
  toFun w := x • w
  map_add' _ _ := smul_add x _ _
  map_smul' q w := by
    change x • (q • w) = q • (x • w)
    rw [← algebraMap_smul M q w, ← algebraMap_smul M q (x • w), smul_smul, smul_smul, mul_comm]

/-- Canonical `ℚ`-linear map `ℂ ⊗_ℚ M →ₗ[ℚ] End_ℂ(ℂ ⊗_ℚ W)` sending `c ⊗ x` to `c • (id ⊗ (x • -))`. -/
noncomputable def complexTensorActionLin {M W : Type} [Field M] [Algebra ℚ M]
    [AddCommGroup W] [Module ℚ W] [Module M W] [IsScalarTower ℚ M W] :
    TensorProduct ℚ ℂ M →ₗ[ℚ] Module.End ℂ (TensorProduct ℚ ℂ W) :=
  TensorProduct.lift
    { toFun := fun c =>
        { toFun := fun x => c • LinearMap.baseChange ℂ (mulByMLinearQ x)
          map_add' := fun x y => by
            apply linearMap_ratTensor_ext; intro c' w
            change c • TensorProduct.tmul ℚ c' ((x + y) • w) =
              c • TensorProduct.tmul ℚ c' (x • w) + c • TensorProduct.tmul ℚ c' (y • w)
            rw [add_smul, TensorProduct.tmul_add, smul_add]
          map_smul' := fun q x => by
            apply linearMap_ratTensor_ext; intro c' w
            change c • TensorProduct.tmul ℚ c' ((q • x) • w) =
              q • (c • TensorProduct.tmul ℚ c' (x • w))
            rw [smul_assoc, TensorProduct.tmul_smul, smul_comm] }
      map_add' := fun c₁ c₂ => LinearMap.ext fun x => by
        apply linearMap_ratTensor_ext; intro c' w
        change (c₁ + c₂) • TensorProduct.tmul ℚ c' (x • w) =
          c₁ • TensorProduct.tmul ℚ c' (x • w) + c₂ • TensorProduct.tmul ℚ c' (x • w)
        rw [add_smul]
      map_smul' := fun q c => LinearMap.ext fun x => by
        apply linearMap_ratTensor_ext; intro c' w
        change (q • c) • TensorProduct.tmul ℚ c' (x • w) =
          q • (c • TensorProduct.tmul ℚ c' (x • w))
        rw [smul_assoc] }

/-- Canonical ring action `ℂ ⊗_ℚ M →+* End_ℂ(ℂ ⊗_ℚ W)` induced by an `M`-module structure on `W`. -/
noncomputable def complexTensorAction {M W : Type} [Field M] [Algebra ℚ M]
    [AddCommGroup W] [Module ℚ W] [Module M W] [IsScalarTower ℚ M W] :
    TensorProduct ℚ ℂ M →+* Module.End ℂ (TensorProduct ℚ ℂ W) where
  toFun := complexTensorActionLin
  map_one' := by
    apply linearMap_ratTensor_ext; intro c w
    change (1 : ℂ) • TensorProduct.tmul ℚ c ((1 : M) • w) = TensorProduct.tmul ℚ c w
    rw [one_smul, one_smul]
  map_mul' t₁ t₂ := by
    refine TensorProduct.inductionOn t₁ ?_ ?_
    · intro c₁ x₁
      refine TensorProduct.inductionOn t₂ ?_ ?_
      · intro c₂ x₂
        apply linearMap_ratTensor_ext; intro c w
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change (c₁ * c₂) • TensorProduct.tmul ℚ c ((x₁ * x₂) • w) =
          c₁ • LinearMap.baseChange ℂ (mulByMLinearQ x₁) (c₂ • TensorProduct.tmul ℚ c (x₂ • w))
        rw [map_smul, smul_smul]
        change (c₁ * c₂) • TensorProduct.tmul ℚ c ((x₁ * x₂) • w) =
          (c₁ * c₂) • TensorProduct.tmul ℚ c (x₁ • (x₂ • w))
        rw [mul_smul x₁ x₂ w]
      · intro s₁ s₂ h₁ h₂
        rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
    · intro r₁ r₂ h₁ h₂
      rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
  map_zero' := complexTensorActionLin.map_zero
  map_add' := complexTensorActionLin.map_add

/-- `complexTensorAction` respects `ℂ`-scalar multiplication on `ℂ ⊗_ℚ M`. -/
lemma complexTensorAction_smul {M W : Type} [Field M] [Algebra ℚ M]
    [AddCommGroup W] [Module ℚ W] [Module M W] [IsScalarTower ℚ M W]
    (a : ℂ) (t : TensorProduct ℚ ℂ M) (v : TensorProduct ℚ ℂ W) :
    complexTensorAction (a • t) v = a • complexTensorAction t v := by
  refine TensorProduct.inductionOn t ?_ ?_
  · intro c x
    refine TensorProduct.inductionOn v ?_ ?_
    · intro c' w
      change (a * c) • TensorProduct.tmul ℚ c' (x • w) =
        a • (c • TensorProduct.tmul ℚ c' (x • w))
      rw [mul_smul]
    · intro v₁ v₂ h₁ h₂
      rw [map_add, map_add, smul_add, h₁, h₂]
  · intro t₁ t₂ h₁ h₂
    rw [smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, smul_add, h₁, h₂]

/-- Equivariance of `complexTensorAction` under any `σ`-semilinear `ℚ`-linear map `T : W →ₗ[ℚ] W`. -/
lemma complexTensorAction_semilinear {M W : Type} [Field M] [Algebra ℚ M]
    [AddCommGroup W] [Module ℚ W] [Module M W] [IsScalarTower ℚ M W]
    (σ : M ≃ₐ[ℚ] M) (T : Module.End ℚ W)
    (hsemi : ∀ (x : M) (w : W), T (x • w) = σ x • T w)
    (t : TensorProduct ℚ ℂ M) (v : TensorProduct ℚ ℂ W) :
    LinearMap.baseChange ℂ T (complexTensorAction t v) =
      complexTensorAction (Algebra.TensorProduct.map (AlgHom.id ℚ ℂ) σ.toAlgHom t)
        (LinearMap.baseChange ℂ T v) := by
  refine TensorProduct.inductionOn t ?_ ?_
  · intro c x
    refine TensorProduct.inductionOn v ?_ ?_
    · intro c' w
      change LinearMap.baseChange ℂ T (c • TensorProduct.tmul ℚ c' (x • w)) =
        c • TensorProduct.tmul ℚ c' (σ x • T w)
      rw [map_smul]
      change c • TensorProduct.tmul ℚ c' (T (x • w)) = c • TensorProduct.tmul ℚ c' (σ x • T w)
      rw [hsemi x w]
    · intro v₁ v₂ h₁ h₂
      rw [map_add, map_add, map_add, map_add, h₁, h₂]
  · intro t₁ t₂ h₁ h₂
    rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂]

/-- **Theorem 2.4 Step 2 (Mordell–Weil `ℚ`-Representation Corollary):**
Specializes `cm_step2_hasTwistedAut_of_complexTensorAction` to `ratBaseChangeFDRep ρD` via
`complexTensorAction`! -/
theorem cm_step2_hasTwistedAut_of_semilinear
    {H₁ M₀ M D W : Type} [Group H₁] [Fintype H₁] [IsCyclic H₁]
    [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] [IsGalois M₀ M]
    [Group D]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    [Module M W] [IsScalarTower ℚ M W]
    (H₀ : Subgroup H₁)
    (hfin : Module.finrank M₀ M = H₀.index)
    (act : H₁ →* (M ≃ₐ[M₀] M))
    (hker : act.ker = H₀)
    (φ : D →* H₁)
    (ρD : Representation ℚ D W)
    (hsemi : ∀ (d : D) (x : M) (w : W), ρD d (x • w) = (act (φ d) x) • (ρD d w))
    (η : QuotChars H₀) :
    HasTwistedAut (ratBaseChangeFDRep ρD) (η.1.comp φ) :=
  cm_step2_hasTwistedAut_of_complexTensorAction H₀ hfin act hker φ
    (ratBaseChangeFDRep ρD) complexTensorAction
    complexTensorAction_smul
    (fun d t v => complexTensorAction_semilinear ((act (φ d)).restrictScalars ℚ) (ρD d) (hsemi d) t v)
    η

/-! #### Part 3: Theorem 2.6(ii) (`C = M` Branch) — CM `α ∈ Mˣ` and `HasTwistedAut` -/

/-- In any quadratic Galois extension `M / E` (`finrank E M = 2`), there is a unique nontrivial
`E`-automorphism `conjM : M ≃ₐ[E] M` (`∀ σ, σ = 1 ∨ σ = conjM`, `conjM^2 = 1`) and a nonzero
skew element `α ∈ Mˣ` with `conjM α = -α`. -/
theorem exists_skew_unit_of_quad_galois
    {E M : Type} [Field E] [Field M] [Algebra E M] [IsGalois E M]
    (hdeg : Module.finrank E M = 2) :
    ∃ (conjM : M ≃ₐ[E] M) (α : Mˣ),
      conjM ≠ 1 ∧
      (∀ σ : M ≃ₐ[E] M, σ = 1 ∨ σ = conjM) ∧
      conjM (α : M) = -(α : M) := by
  classical
  have : FiniteDimensional E M := Module.finite_of_finrank_eq_succ hdeg
  have hcard : Fintype.card (M ≃ₐ[E] M) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank E M, hdeg]
  have hex : ∃ conjM : M ≃ₐ[E] M, conjM ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton (M ≃ₐ[E] M) := ⟨fun a b => by rw [hall a, hall b]⟩
    have hle := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨conjM, hconj_ne⟩ := hex
  have hall : ∀ σ : M ≃ₐ[E] M, σ = 1 ∨ σ = conjM := by
    have hpair : ({(1 : M ≃ₐ[E] M), conjM} : Finset (M ≃ₐ[E] M)).card = 2 :=
      Finset.card_pair hconj_ne.symm
    have huniv : ({(1 : M ≃ₐ[E] M), conjM} : Finset (M ≃ₐ[E] M)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hpair, hcard])
    intro σ
    have hmem : σ ∈ ({(1 : M ≃ₐ[E] M), conjM} : Finset (M ≃ₐ[E] M)) := by
      rw [huniv]; exact Finset.mem_univ σ
    simpa using hmem
  have hsq : conjM * conjM = 1 := by
    rcases hall (conjM * conjM) with h1 | h2
    · exact h1
    · exfalso
      have := mul_left_cancel (a := conjM) (b := conjM) (c := 1) (by simpa using h2)
      exact hconj_ne this
  have hex_x : ∃ x : M, conjM x ≠ x := by
    by_contra hallx
    push Not at hallx
    apply hconj_ne
    ext x
    exact hallx x
  obtain ⟨x, hx⟩ := hex_x
  let α₀ : M := x - conjM x
  have hα0 : α₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  refine ⟨conjM, Units.mk0 α₀ hα0, hconj_ne, hall, ?_⟩
  change conjM (x - conjM x) = -(x - conjM x)
  have hcc : conjM (conjM x) = x := by
    have := congrArg (fun f : M ≃ₐ[E] M => f x) hsq
    simpa using this
  rw [map_sub, hcc]
  ring

/-- Quadratic character `δ : G →* ℂˣ` attached to an action `cmAct : G →* (M ≃ₐ[E] M)` on a
quadratic Galois extension `M / E` (`finrank E M = 2`): sends `g ↦ 1` if `cmAct g = 1`, else `-1`. -/
noncomputable def quadCharOfAct
    {E M G : Type} [Field E] [Field M] [Algebra E M] [IsGalois E M] [Group G]
    (hdeg : Module.finrank E M = 2) (cmAct : G →* (M ≃ₐ[E] M)) : G →* ℂˣ := by
  classical
  have hspec := exists_skew_unit_of_quad_galois hdeg
  exact
    { toFun := fun g => if cmAct g = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        obtain ⟨conjM, _, hconj_ne, hall, _⟩ := hspec
        have hsq : conjM * conjM = 1 := by
          rcases hall (conjM * conjM) with h1 | h2
          · exact h1
          · exact absurd (mul_left_cancel (a := conjM) (b := conjM) (c := 1) (by simpa using h2))
              hconj_ne
        rcases hall (cmAct g₁) with h1 | h1 <;> rcases hall (cmAct g₂) with h2 | h2 <;>
          simp [map_mul, h1, h2, hconj_ne, hsq] }

/-- `quadCharOfAct` is quadratic (`∀ g, δ g ^ 2 = 1`). -/
lemma quadCharOfAct_sq {E M G : Type} [Field E] [Field M] [Algebra E M] [IsGalois E M] [Group G]
    (hdeg : Module.finrank E M = 2) (cmAct : G →* (M ≃ₐ[E] M)) (g : G) :
    quadCharOfAct hdeg cmAct g ^ 2 = 1 := by
  classical
  unfold quadCharOfAct
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs <;> norm_num

/-- `quadCharOfAct` equals its own inverse (`δ⁻¹ = δ`). -/
lemma quadCharOfAct_inv {E M G : Type} [Field E] [Field M] [Algebra E M] [IsGalois E M] [Group G]
    (hdeg : Module.finrank E M = 2) (cmAct : G →* (M ≃ₐ[E] M)) :
    (quadCharOfAct hdeg cmAct)⁻¹ = quadCharOfAct hdeg cmAct := by
  ext g
  have hsq : (quadCharOfAct hdeg cmAct g : ℂ) ^ 2 = 1 :=
    congrArg Units.val (quadCharOfAct_sq hdeg cmAct g)
  have hmul : (quadCharOfAct hdeg cmAct g : ℂ) * (quadCharOfAct hdeg cmAct g : ℂ) = 1 := by
    simpa [sq] using hsq
  change ((quadCharOfAct hdeg cmAct g)⁻¹ : ℂˣ).val = (quadCharOfAct hdeg cmAct g : ℂ)
  rw [Units.val_inv_eq_inv_val]
  exact inv_eq_of_mul_eq_one_right hmul

/-- Composition compatibility `quadCharOfAct hdeg (cmAct.comp φ) = (quadCharOfAct hdeg cmAct).comp φ`. -/
lemma quadCharOfAct_comp {E M G D : Type} [Field E] [Field M] [Algebra E M] [IsGalois E M]
    [Group G] [Group D]
    (hdeg : Module.finrank E M = 2) (cmAct : G →* (M ≃ₐ[E] M)) (φ : D →* G) :
    quadCharOfAct hdeg (cmAct.comp φ) = (quadCharOfAct hdeg cmAct).comp φ := by
  classical
  ext d
  simp [quadCharOfAct]

/-- **Theorem 2.6(ii) `C = M` (Pure Complex Version — ZERO `E`-form assumed on `V`):**
For ANY quadratic Galois extension `M / E` (`finrank E M = 2`), ANY group `D` acting on `M` via
`cmAct : D →* (M ≃ₐ[E] M)`, and ANY complex representation `V : FDRep ℂ D` carrying a `D`-semilinear
ring homomorphism `actM : M →+* Module.End ℂ V` (`V.ρ d (actM x v) = actM (cmAct d x) (V.ρ d v)`),
multiplication by the skew unit `α ∈ Mˣ` (`conjM α = -α`) proves
`HasTwistedAut V (quadCharOfAct hdeg cmAct)`!

Applies directly to local `ℓ`-adic Weil representations `D.localV v` over `ℂ` WITHOUT assuming any
`E`-form of `H¹_ét`, as well as to `mwRepSigmaK σ` below. -/
theorem rm_cm_branch_hasTwistedAut_of_ringAction
    {E M D : Type} [Field E] [Field M] [Algebra E M] [IsGalois E M] [Group D]
    (hdeg : Module.finrank E M = 2)
    (cmAct : D →* (M ≃ₐ[E] M))
    (V : FDRep ℂ D)
    (actM : M →+* Module.End ℂ V)
    (hsemi : ∀ (d : D) (x : M) (v : V), V.ρ d (actM x v) = actM (cmAct d x) (V.ρ d v)) :
    HasTwistedAut V (quadCharOfAct hdeg cmAct) := by
  classical
  obtain ⟨conjM, α, hconj_ne, hall, hα_skew⟩ := exists_skew_unit_of_quad_galois hdeg
  let mulα : (V : Type) ≃ₗ[ℂ] (V : Type) :=
    { toFun := actM (α : M)
      invFun := actM ((α⁻¹ : Mˣ) : M)
      map_add' := (actM (α : M)).map_add
      map_smul' := (actM (α : M)).map_smul
      left_inv := fun v => by
        change (actM ((α⁻¹ : Mˣ) : M) * actM (α : M)) v = v
        rw [← map_mul, Units.inv_mul, map_one]; rfl
      right_inv := fun v => by
        change (actM (α : M) * actM ((α⁻¹ : Mˣ) : M)) v = v
        rw [← map_mul, Units.mul_inv, map_one]; rfl }
  refine ⟨mulα, fun d v => ?_⟩
  rcases hall (cmAct d) with h1 | h2
  · have hδ1 : ((quadCharOfAct hdeg cmAct d : ℂˣ) : ℂ) = 1 := by simp [quadCharOfAct, h1]
    change V.ρ d (actM (α : M) v) =
      ((quadCharOfAct hdeg cmAct d : ℂˣ) : ℂ) • actM (α : M) (V.ρ d v)
    rw [hsemi d (α : M) v, h1, hδ1, one_smul]; rfl
  · have hδneg : ((quadCharOfAct hdeg cmAct d : ℂˣ) : ℂ) = -1 := by
      simp [quadCharOfAct, h2, hconj_ne]
    change V.ρ d (actM (α : M) v) =
      ((quadCharOfAct hdeg cmAct d : ℂˣ) : ℂ) • actM (α : M) (V.ρ d v)
    rw [hsemi d (α : M) v, h2, hα_skew, map_neg, LinearMap.neg_apply, hδneg, neg_one_smul]

/-- **Theorem 2.6(ii) `C = M` (Mordell–Weil `E`-Representation Corollary):**
Specializes `rm_cm_branch_hasTwistedAut_of_ringAction` to `baseChangeFDRep (Complex.ofRealHom.comp σ) ρE`
for every `σ : E →+* ℝ` simultaneously! -/
theorem rm_cm_branch_hasTwistedAut_of_cm_field
    {E M D W : Type} [Field E] [Field M] [Algebra E M] [IsGalois E M] [Group D]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    [Module M W] [IsScalarTower E M W]
    (hdeg : Module.finrank E M = 2)
    (cmAct : D →* (M ≃ₐ[E] M))
    (ρE : Representation E D W)
    (hsemi : ∀ (d : D) (x : M) (w : W), ρE d (x • w) = (cmAct d x) • (ρE d w))
    (σ : E →+* ℝ) :
    HasTwistedAut (baseChangeFDRep (Complex.ofRealHom.comp σ) ρE)
      (quadCharOfAct hdeg cmAct) := by
  let : Algebra E ℂ := (Complex.ofRealHom.comp σ).toAlgebra
  have hExt : ∀ {f g : TensorProduct E ℂ W →ₗ[ℂ] TensorProduct E ℂ W},
      (∀ (c : ℂ) (w : W), f (TensorProduct.tmul E c w) = g (TensorProduct.tmul E c w)) →
      f = g := fun {f g} h =>
    LinearMap.ext fun v => TensorProduct.inductionOn v h fun x y hx hy => by
      rw [map_add, map_add, hx, hy]
  let mulME : M → (W →ₗ[E] W) := fun x =>
    { toFun := fun w => x • w
      map_add' := fun _ _ => smul_add x _ _
      map_smul' := fun c w => by
        change x • (c • w) = c • (x • w)
        rw [← algebraMap_smul M c w, ← algebraMap_smul M c (x • w), smul_smul, smul_smul,
          mul_comm] }
  let actM : M →+* Module.End ℂ (baseChangeFDRep (Complex.ofRealHom.comp σ) ρE) :=
    { toFun := fun x => LinearMap.baseChange ℂ (mulME x)
      map_one' := hExt fun c w => by
        change TensorProduct.tmul E c ((1 : M) • w) = TensorProduct.tmul E c w
        rw [one_smul]
      map_mul' := fun x y => hExt fun c w => by
        change TensorProduct.tmul E c ((x * y) • w) = TensorProduct.tmul E c (x • (y • w))
        rw [mul_smul]
      map_zero' := hExt fun c w => by
        change TensorProduct.tmul E c ((0 : M) • w) = 0
        rw [zero_smul, TensorProduct.tmul_zero]
      map_add' := fun x y => hExt fun c w => by
        change TensorProduct.tmul E c ((x + y) • w) =
          TensorProduct.tmul E c (x • w) + TensorProduct.tmul E c (y • w)
        rw [add_smul, TensorProduct.tmul_add] }
  refine rm_cm_branch_hasTwistedAut_of_ringAction hdeg cmAct
    (baseChangeFDRep (Complex.ofRealHom.comp σ) ρE) actM (fun d x => ?_)
  exact LinearMap.congr_fun
    (hExt (f := ((baseChangeFDRep (Complex.ofRealHom.comp σ) ρE).ρ d).comp (actM x))
      (g := (actM (cmAct d x)).comp ((baseChangeFDRep (Complex.ofRealHom.comp σ) ρE).ρ d))
      fun c w => by
        change TensorProduct.tmul E c (ρE d (x • w)) = TensorProduct.tmul E c ((cmAct d x) • ρE d w)
        rw [hsemi d x w])

end BSDArtinCMRM
