-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Proofs.RepTheoryCore
public import BSDArtinCMRM.Proofs.BaseChangeInvariants
public import BSDArtinCMRM.Proofs.CyclicDescentScaling
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators
open CategoryTheory

/-! ### Part 1: Character of Induced 1-Dim Rep & Cyclic Multiplicity Sum -/

/-- Right-coset setoid for `H ≤ G`: `x ~ y ↔ x * y⁻¹ ∈ H`. -/
def rightCosetSetoid {G : Type} [Group G] (H : Subgroup G) : Setoid G where
  r x y := x * y⁻¹ ∈ H
  iseqv :=
    ⟨fun x => by simp,
     fun {x y} h => by
       have := H.inv_mem h
       simpa [mul_assoc] using this,
     fun {x y z} hxy hyz => by
       have := H.mul_mem hxy hyz
       simpa [mul_assoc] using this⟩

/-- Character of `indSubgroupFDRep H (oneDimFDRep χ)` equals `inducedClassFunCF H χ`. -/
theorem characterCF_indSubgroup_oneDim {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (χ : H →* ℂˣ) :
    characterCF (indSubgroupFDRep H (oneDimFDRep χ)) = inducedClassFunCF H χ := by
  classical
  apply Subtype.ext; funext g
  let S := rightCosetSetoid H
  let Q := Quotient S
  have _ : Fintype Q := inferInstance
  let rep : Q → G := fun q => Quotient.out q
  have hrep_mk : ∀ q : Q, Quotient.mk S (rep q) = q := fun q => Quotient.out_eq q
  let eFun : Q → indSubmodule H (oneDimFDRep χ) := fun q =>
    ⟨fun x => if h : x * (rep q)⁻¹ ∈ H then (χ ⟨x * (rep q)⁻¹, h⟩ : ℂ) else 0,
     fun h x => by
       have hiff : ((h : G) * x) * (rep q)⁻¹ ∈ H ↔ x * (rep q)⁻¹ ∈ H := by
         rw [mul_assoc]
         exact H.mul_mem_cancel_left h.2
       by_cases hx : x * (rep q)⁻¹ ∈ H
       · have h' : ((h : G) * x) * (rep q)⁻¹ ∈ H := hiff.mpr hx
         simp only [h', hx, ↓reduceDIte]
         change (χ ⟨((h : G) * x) * (rep q)⁻¹, h'⟩ : ℂ) = (χ h : ℂ) * (χ ⟨x * (rep q)⁻¹, hx⟩ : ℂ)
         have hmul : (⟨((h : G) * x) * (rep q)⁻¹, h'⟩ : H) = h * ⟨x * (rep q)⁻¹, hx⟩ := by
           ext; simp [mul_assoc]
         rw [hmul, map_mul, Units.val_mul]
       · have h' : ¬ ((h : G) * x) * (rep q)⁻¹ ∈ H := fun hc => hx (hiff.mp hc)
         simp only [h', hx, ↓reduceDIte]
         change (0 : ℂ) = (χ h : ℂ) * 0
         simp⟩
  let toC : (oneDimFDRep χ : Type) ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  have hsum_eval : ∀ (c : Q → ℂ) (x : G),
      toC ((∑ q : Q, c q • eFun q).1 x) = ∑ q : Q, c q * toC ((eFun q).1 x) := by
    intro c x
    induction (Finset.univ : Finset Q) using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change toC (c a • (eFun a).1 x + (∑ q ∈ s, c q • eFun q).1 x) = _
      rw [map_add, map_smul, ih]
      rfl
  let hbasis_equiv : indSubmodule H (oneDimFDRep χ) ≃ₗ[ℂ] (Q → ℂ) :=
    { toFun := fun f q => toC (f.1 (rep q))
      invFun := fun c => ∑ q : Q, c q • eFun q
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl
      left_inv := fun f => by
        apply Subtype.ext; funext x
        apply toC.injective
        change toC ((∑ q : Q, toC (f.1 (rep q)) • eFun q).1 x) = toC (f.1 x)
        rw [hsum_eval]
        let q₀ : Q := Quotient.mk S x
        have hmem : x * (rep q₀)⁻¹ ∈ H := Quotient.exact (hrep_mk q₀).symm
        have hsingle : ∀ q : Q,
            toC (f.1 (rep q)) * toC ((eFun q).1 x) = if q = q₀ then toC (f.1 x) else 0 := by
          intro q
          by_cases hq : q = q₀
          · subst hq
            simp only [↓reduceIte]
            have hevalq : toC ((eFun q₀).1 x) = (χ ⟨x * (rep q₀)⁻¹, hmem⟩ : ℂ) := by
              change (if h : x * (rep q₀)⁻¹ ∈ H then (χ ⟨x * (rep q₀)⁻¹, h⟩ : ℂ) else 0) = _
              simp only [hmem, ↓reduceDIte]
            rw [hevalq]
            have hx_eq : x = (⟨x * (rep q₀)⁻¹, hmem⟩ : H).1 * rep q₀ := by group
            conv_rhs => rw [hx_eq]
            have hf2 := f.2 ⟨x * (rep q₀)⁻¹, hmem⟩ (rep q₀)
            change toC (f.1 (rep q₀)) * (χ ⟨x * (rep q₀)⁻¹, hmem⟩ : ℂ) =
              toC (f.1 ((⟨x * (rep q₀)⁻¹, hmem⟩ : H).1 * rep q₀))
            rw [hf2]
            change toC (f.1 (rep q₀)) * (χ ⟨x * (rep q₀)⁻¹, hmem⟩ : ℂ) =
              (χ ⟨x * (rep q₀)⁻¹, hmem⟩ : ℂ) * toC (f.1 (rep q₀))
            exact mul_comm _ _
          · simp only [hq, ↓reduceIte]
            have hnot : x * (rep q)⁻¹ ∉ H := by
              intro hxq
              apply hq
              have hrel : Quotient.mk S x = Quotient.mk S (rep q) := Quotient.sound hxq
              rw [hrep_mk] at hrel
              exact hrel.symm
            have hevalq : toC ((eFun q).1 x) = 0 := by
              change (if h : x * (rep q)⁻¹ ∈ H then (χ ⟨x * (rep q)⁻¹, h⟩ : ℂ) else 0) = 0
              simp only [hnot, ↓reduceDIte]
            rw [hevalq, mul_zero]
        rw [Finset.sum_congr rfl fun q _ => hsingle q, Finset.sum_ite_eq']
        simp
      right_inv := fun c => by
        funext q₀
        change toC ((∑ q : Q, c q • eFun q).1 (rep q₀)) = c q₀
        rw [hsum_eval]
        have hsingle : ∀ q : Q,
            c q * toC ((eFun q).1 (rep q₀)) = if q = q₀ then c q₀ else 0 := by
          intro q
          by_cases hq : q = q₀
          · subst hq
            have h1 : rep q * (rep q)⁻¹ ∈ H := by simp
            have hevalq : toC ((eFun q).1 (rep q)) = 1 := by
              change (if h : rep q * (rep q)⁻¹ ∈ H then (χ ⟨rep q * (rep q)⁻¹, h⟩ : ℂ) else 0) = 1
              simp only [h1, ↓reduceDIte]
              have h1eq : (⟨rep q * (rep q)⁻¹, h1⟩ : H) = 1 := by ext; simp
              rw [h1eq, map_one]; rfl
            rw [hevalq, mul_one, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          · simp only [hq, ↓reduceIte]
            have hnot : rep q₀ * (rep q)⁻¹ ∉ H := by
              intro hrel
              apply hq
              have := Quotient.sound (s := S) hrel
              rw [hrep_mk, hrep_mk] at this
              exact this.symm
            have hevalq : toC ((eFun q).1 (rep q₀)) = 0 := by
              change (if h : rep q₀ * (rep q)⁻¹ ∈ H then (χ ⟨rep q₀ * (rep q)⁻¹, h⟩ : ℂ) else 0) = 0
              simp only [hnot, ↓reduceDIte]
            rw [hevalq, mul_zero]
        rw [Finset.sum_congr rfl fun q _ => hsingle q, Finset.sum_ite_eq']
        simp }
  let b : Module.Basis Q ℂ (indSubmodule H (oneDimFDRep χ)) :=
    Module.Basis.ofEquivFun hbasis_equiv
  have htrace : (indSubgroupFDRep H (oneDimFDRep χ)).character g =
      ∑ q : Q, if h : rep q * g * (rep q)⁻¹ ∈ H then (χ ⟨rep q * g * (rep q)⁻¹, h⟩ : ℂ) else 0 := by
    change LinearMap.trace ℂ (indSubmodule H (oneDimFDRep χ))
      ((indSubgroupRep H (oneDimFDRep χ)) g) = _
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hbq : b q = eFun q := by
      apply hbasis_equiv.injective
      funext q'
      have hrepr : hbasis_equiv (b q) q' = (b.repr (b q)) q' := by
        rw [Module.Basis.ofEquivFun_repr_apply]
      rw [hrepr, b.repr_self]
      dsimp only [hbasis_equiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hqq : q = q'
      · subst hqq
        have h1 : rep q * (rep q)⁻¹ ∈ H := by simp
        have hevalq : toC ((eFun q).1 (rep q)) = 1 := by
          change (if h : rep q * (rep q)⁻¹ ∈ H then (χ ⟨rep q * (rep q)⁻¹, h⟩ : ℂ) else 0) = 1
          simp only [h1, ↓reduceDIte]
          have h1eq : (⟨rep q * (rep q)⁻¹, h1⟩ : H) = 1 := by ext; simp
          rw [h1eq, map_one]; rfl
        simp [hevalq]
      · simp only [Finsupp.single_apply, hqq, ↓reduceIte]
        have hnot : rep q' * (rep q)⁻¹ ∉ H := by
          intro hrel
          apply hqq
          have := Quotient.sound (s := S) hrel
          rw [hrep_mk, hrep_mk] at this
          exact this.symm
        change (0 : ℂ) = if h : rep q' * (rep q)⁻¹ ∈ H then (χ ⟨rep q' * (rep q)⁻¹, h⟩ : ℂ) else 0
        simp only [hnot, ↓reduceDIte]
    rw [hbq, Module.Basis.ofEquivFun_repr_apply]
    dsimp only [hbasis_equiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  change (indSubgroupFDRep H (oneDimFDRep χ)).character g = inducedClassFun H χ g
  rw [htrace]
  unfold inducedClassFun
  let eHQ : H × Q ≃ G :=
    { toFun := fun p => (p.1 : G) * rep p.2
      invFun := fun x =>
        (⟨x * (rep (Quotient.mk S x))⁻¹, Quotient.exact (hrep_mk (Quotient.mk S x)).symm⟩,
          Quotient.mk S x)
      left_inv := fun ⟨h, q⟩ => by
        have hmk : Quotient.mk S ((h : G) * rep q) = q := by
          have : Quotient.mk S ((h : G) * rep q) = Quotient.mk S (rep q) :=
            Quotient.sound (by show ((h : G) * rep q) * (rep q)⁻¹ ∈ H; simp [h.2])
          rw [this, hrep_mk]
        exact Prod.ext (Subtype.ext (by simp [hmk])) hmk
      right_inv := fun x => by group }
  have hsumG : ∑ x : G, (if h : x * g * x⁻¹ ∈ H then (χ ⟨x * g * x⁻¹, h⟩ : ℂ) else 0) =
      (Fintype.card H : ℂ) *
        ∑ q : Q, if h : rep q * g * (rep q)⁻¹ ∈ H then (χ ⟨rep q * g * (rep q)⁻¹, h⟩ : ℂ) else 0 := by
    rw [← Fintype.sum_equiv eHQ _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hconst : ∀ h : H,
        (if h' : ((h : G) * rep q) * g * ((h : G) * rep q)⁻¹ ∈ H then
            (χ ⟨((h : G) * rep q) * g * ((h : G) * rep q)⁻¹, h'⟩ : ℂ)
          else 0) =
        if h' : rep q * g * (rep q)⁻¹ ∈ H then (χ ⟨rep q * g * (rep q)⁻¹, h'⟩ : ℂ) else 0 := by
      intro h
      have hconj : ((h : G) * rep q) * g * ((h : G) * rep q)⁻¹ =
          (h : G) * (rep q * g * (rep q)⁻¹) * (h : G)⁻¹ := by group
      have hiff : ((h : G) * rep q) * g * ((h : G) * rep q)⁻¹ ∈ H ↔ rep q * g * (rep q)⁻¹ ∈ H := by
        rw [hconj]
        constructor
        · intro hx
          have := H.mul_mem (H.mul_mem (H.inv_mem h.2) hx) h.2
          simpa [mul_assoc] using this
        · intro hx
          exact H.mul_mem (H.mul_mem h.2 hx) (H.inv_mem h.2)
      by_cases hq : rep q * g * (rep q)⁻¹ ∈ H
      · have hq' : ((h : G) * rep q) * g * ((h : G) * rep q)⁻¹ ∈ H := hiff.mpr hq
        simp only [hq, hq', ↓reduceDIte]
        have heqH : (⟨((h : G) * rep q) * g * ((h : G) * rep q)⁻¹, hq'⟩ : H) =
            h * ⟨rep q * g * (rep q)⁻¹, hq⟩ * h⁻¹ := by
          ext; simpa using hconj
        rw [heqH, map_mul, map_mul, map_inv]
        simp
      · have hq' : ¬ ((h : G) * rep q) * g * ((h : G) * rep q)⁻¹ ∈ H := fun hc => hq (hiff.mp hc)
        simp only [hq, hq', ↓reduceDIte]
    dsimp only [eHQ, Equiv.coe_fn_mk]
    rw [Finset.sum_congr rfl fun h _ => hconst h]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]
  rw [hsumG, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- For a finite cyclic group `H` and any `V : FDRep ℂ H`, the multiplicities of all 1-dimensional
characters sum to `Module.finrank ℂ V`. -/
theorem sum_homMultiplicity_cyclic {H : Type} [Group H] [Fintype H] [IsCyclic H]
    (V : FDRep ℂ H) :
    ∑ χ : H →* ℂˣ, homMultiplicity (oneDimFDRep χ) V = Module.finrank ℂ V := by
  classical
  let _ := invertibleCardComplex H
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := H)
  have ha' : ∀ u : H, u ∈ Subgroup.zpowers a := fun u => ha u
  let m := Fintype.card H
  have _ : NeZero m := ⟨Fintype.card_ne_zero⟩
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hchar_card : Fintype.card (H →* ℂˣ) = m := by
    have hinj : Function.Injective (cyclicChar a ha') := by
      intro j₁ j₂ heq
      by_cases hm1 : m = 1
      · exact Fin.ext (by omega)
      · have hval := congrArg (fun χ => (χ a : ℂ)) heq
        have hv1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
        have hea : (cyclicCharEquiv a ha').symm a = (1 : ZMod m) := by
          apply (cyclicCharEquiv a ha').injective
          change (cyclicCharEquiv a ha') ((cyclicCharEquiv a ha').symm a) = a ^ (1 : ZMod m).val
          rw [(cyclicCharEquiv a ha').apply_symm_apply, hv1, pow_one]
        have hexp : Complex.exp (2 * Real.pi * Complex.I * (j₁ : ℕ) / m) =
            Complex.exp (2 * Real.pi * Complex.I * (j₂ : ℕ) / m) := by
          have h1 : Complex.exp (2 * Real.pi * Complex.I * (j₁ : ℕ) * ((cyclicCharEquiv a ha').symm a).val / m) =
              Complex.exp (2 * Real.pi * Complex.I * (j₂ : ℕ) * ((cyclicCharEquiv a ha').symm a).val / m) := hval
          rw [hea, hv1] at h1
          simpa using h1
        rw [Complex.exp_eq_exp_iff_exists_int] at hexp
        rcases hexp with ⟨q, hq⟩
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hdiff : ((j₁ : ℕ) : ℂ) - ((j₂ : ℕ) : ℂ) = (q : ℂ) * (m : ℂ) := by
          have h1 : 2 * Real.pi * Complex.I * ((((j₁ : ℕ) : ℂ) - ((j₂ : ℕ) : ℂ)) / m) =
              2 * Real.pi * Complex.I * (q : ℂ) := by
            linear_combination hq
          have h2 := mul_left_cancel₀ hpi h1
          field_simp [hm] at h2
          linear_combination h2
        have hint : ((j₁ : ℕ) : ℤ) - ((j₂ : ℕ) : ℤ) = q * (m : ℤ) := by exact_mod_cast hdiff
        have hlt1 : (j₁ : ℕ) < m := j₁.isLt
        have hlt2 : (j₂ : ℕ) < m := j₂.isLt
        have hq0 : q = 0 := by nlinarith
        have hjZ : ((j₁ : ℕ) : ℤ) = ((j₂ : ℕ) : ℤ) := by rw [hq0] at hint; omega
        exact Fin.ext (Int.ofNat.inj hjZ)
    have hsurj : Function.Surjective (cyclicChar a ha') := by
      intro χ
      have hpow : (χ a : ℂ) ^ m = 1 := by
        have h1 : (χ a) ^ m = 1 := by
          rw [← map_pow, pow_card_eq_one, map_one]
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
      have hex : ∃ j : Fin m, (χ a : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / m) := by
        have hnorm : ‖(χ a : ℂ)‖ = 1 := by
          have h1 : ‖(χ a : ℂ)‖ ^ m = 1 := by rw [← norm_pow, hpow, norm_one]
          have hpos : 0 ≤ ‖(χ a : ℂ)‖ := norm_nonneg _
          exact (pow_left_inj₀ hpos (by norm_num : (0 : ℝ) ≤ 1) Fintype.card_ne_zero).mp
            (by simpa using h1)
        have harg := Complex.norm_mul_exp_arg_mul_I (χ a : ℂ)
        rw [hnorm, Complex.ofReal_one, one_mul] at harg
        have hexp_m : Complex.exp (m * ((χ a : ℂ).arg * Complex.I)) = 1 := by
          rw [Complex.exp_nat_mul, harg, hpow]
        rw [Complex.exp_eq_one_iff] at hexp_m
        rcases hexp_m with ⟨k, hk⟩
        let jnat : ℕ := Int.natMod k m
        have hm_posZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (Fintype.card_pos (α := H))
        have hjlt : jnat < m := by
          have hlt := Int.emod_lt_of_pos k hm_posZ
          have h0 := Int.emod_nonneg k (ne_of_gt hm_posZ)
          dsimp [jnat, Int.natMod]
          omega
        refine ⟨⟨jnat, hjlt⟩, ?_⟩
        rw [← harg, Complex.exp_eq_exp_iff_exists_int]
        let qk : ℤ := k / (m : ℤ)
        have hkm : k = (jnat : ℤ) + (m : ℤ) * qk := by
          have hdiv := Int.mul_ediv_add_emod k (m : ℤ)
          have h0 := Int.emod_nonneg k (Int.natCast_ne_zero.mpr (Fintype.card_ne_zero (α := H)))
          have hjn : (jnat : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg h0
          dsimp only [qk]; linarith
        refine ⟨qk, ?_⟩
        have hkC : ((χ a : ℂ).arg * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) / (m : ℂ) := by
          rw [← hk]
          field_simp [hm]
        have hkmC : (k : ℂ) = (jnat : ℂ) + (m : ℂ) * (qk : ℂ) := by
          have h := congrArg (Int.cast (R := ℂ)) hkm
          push_cast at h
          exact h
        rw [hkC, hkmC]
        field_simp [hm]
      rcases hex with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      ext u
      rcases Subgroup.mem_zpowers_iff.mp (ha' u) with ⟨k, rfl⟩
      simp only [map_zpow, Units.val_zpow_eq_zpow_val]
      congr 1
      by_cases hm1 : m = 1
      · have : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have ha1 : a = 1 := Subsingleton.elim a 1
        simp [ha1]
      · have hv1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
        have hea : (cyclicCharEquiv a ha').symm a = (1 : ZMod m) := by
          apply (cyclicCharEquiv a ha').injective
          change (cyclicCharEquiv a ha') ((cyclicCharEquiv a ha').symm a) = a ^ (1 : ZMod m).val
          rw [(cyclicCharEquiv a ha').apply_symm_apply, hv1, pow_one]
        change (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * ((cyclicCharEquiv a ha').symm a).val / m)) = (χ a : ℂ)
        rw [hea, hv1, Nat.cast_one, mul_one, hj]
    exact (Fintype.card_of_bijective ⟨hinj, hsurj⟩).symm.trans (Fintype.card_fin m)
  have hcast : ((∑ χ : H →* ℂˣ, homMultiplicity (oneDimFDRep χ) V : ℕ) : ℂ) =
      (Module.finrank ℂ V : ℂ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ χ : H →* ℂˣ,
        (homMultiplicity (oneDimFDRep χ) V : ℂ) =
          (Nat.card H : ℂ)⁻¹ * ∑ g : H, V.character g * (χ g⁻¹ : ℂ) := by
      intro χ
      rw [homMultiplicity, ← FDRep.scalar_product_char_eq_finrank_equivariant]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      congr 1
      change (LinearMap.trace ℂ ℂ ((χ g⁻¹ : ℂ) • LinearMap.id)) = (χ g⁻¹ : ℂ)
      simp
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ g : H, ∑ χ : H →* ℂˣ, V.character g * (χ g⁻¹ : ℂ) =
        if g = 1 then (m : ℂ) * V.character 1 else 0 := by
      intro g
      rw [← Finset.mul_sum]
      by_cases hg : g = 1
      · subst hg
        simp [hchar_card, mul_comm]
      · simp only [hg, ↓reduceIte]
        have hex : ∃ χ₀ : H →* ℂˣ, (χ₀ g⁻¹ : ℂ) ≠ 1 := by
          by_contra hall
          push Not at hall
          have hgt : 1 < m := by
            by_contra hle
            have : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by omega)
            exact hg (Subsingleton.elim g 1)
          have h1 : (cyclicChar a ha' ⟨1, hgt⟩ g⁻¹ : ℂ) = 1 := hall _
          have hg1 : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
          have hk0 : (cyclicCharEquiv a ha').symm g⁻¹ ≠ 0 := by
            intro h0
            apply hg1
            have h1 := congrArg (cyclicCharEquiv a ha') h0
            rw [(cyclicCharEquiv a ha').apply_symm_apply] at h1
            change g⁻¹ = a ^ (0 : ZMod m).val at h1
            simpa [ZMod.val_zero] using h1
          have hval_pos : 0 < ((cyclicCharEquiv a ha').symm g⁻¹).val :=
            Nat.pos_of_ne_zero fun h0 => hk0 (ZMod.val_injective m (by simpa using h0))
          have hval_lt : ((cyclicCharEquiv a ha').symm g⁻¹).val < m := ZMod.val_lt _
          change Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) *
              ((cyclicCharEquiv a ha').symm g⁻¹).val / m) = 1 at h1
          rw [Complex.exp_eq_one_iff] at h1
          rcases h1 with ⟨q, hq⟩
          have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hvq : (((cyclicCharEquiv a ha').symm g⁻¹).val : ℂ) = (q : ℂ) * (m : ℂ) := by
            have h2 : 2 * Real.pi * Complex.I *
                ((((cyclicCharEquiv a ha').symm g⁻¹).val : ℂ) / m) =
                2 * Real.pi * Complex.I * (q : ℂ) := by
              push_cast at hq ⊢; linear_combination hq
            have h3 := mul_left_cancel₀ hpi h2
            field_simp [hm] at h3
            linear_combination h3
          have hint : (((cyclicCharEquiv a ha').symm g⁻¹).val : ℤ) = q * (m : ℤ) := by
            exact_mod_cast hvq
          have hposZ : (0 : ℤ) < (((cyclicCharEquiv a ha').symm g⁻¹).val : ℤ) :=
            Int.natCast_pos.mpr hval_pos
          have hltZ : (((cyclicCharEquiv a ha').symm g⁻¹).val : ℤ) < (m : ℤ) :=
            Int.ofNat_lt.mpr hval_lt
          have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (Fintype.card_pos (α := H))
          rcases le_or_gt q 0 with hqle | hqgt
          · have : q * (m : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hqle (le_of_lt hmZ)
            linarith
          · have hq1 : 1 ≤ q := by omega
            have : (m : ℤ) ≤ q * (m : ℤ) := by nlinarith
            linarith
        rcases hex with ⟨χ₀, hχ₀⟩
        have hshift : (χ₀ g⁻¹ : ℂ) * ∑ χ : H →* ℂˣ, (χ g⁻¹ : ℂ) =
            ∑ χ : H →* ℂˣ, (χ g⁻¹ : ℂ) := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ (fun χ => ?_)
          simp [Equiv.coe_mulLeft]
        have hzero : ∑ χ : H →* ℂˣ, (χ g⁻¹ : ℂ) = 0 := by
          have : ((χ₀ g⁻¹ : ℂ) - 1) * ∑ χ : H →* ℂˣ, (χ g⁻¹ : ℂ) = 0 := by
            linear_combination hshift
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hχ₀)
        rw [hzero, mul_zero]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, Nat.card_eq_fintype_card, ↓reduceIte]
    rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
    change LinearMap.trace ℂ V (V.ρ 1) = (Module.finrank ℂ V : ℂ)
    rw [map_one]
    exact LinearMap.trace_id ℂ V
  exact Nat.cast_injective hcast

/-! ### Part 2: Maschke Decomposition into Simple `FDRep`s & Master Brauer Assembly -/

/-- Maschke splitting: any `G`-invariant submodule `W` of `ρ : FDRep ℂ G` (for finite `G`) admits
a `G`-invariant complement, yielding `ρ ≅ prodFDRep ρ₁ ρ₂`. -/
lemma fdrep_maschke_split {G : Type} [Group G] [Fintype G] (ρ : FDRep ℂ G)
    (W : Submodule ℂ ρ) (hW : ∀ g : G, ∀ v ∈ W, ρ.ρ g v ∈ W) :
    ∃ (ρ₁ ρ₂ : FDRep ℂ G),
      Nonempty (ρ ≅ prodFDRep ρ₁ ρ₂) ∧
      Module.finrank ℂ ρ₁ = Module.finrank ℂ W ∧
      Module.finrank ℂ ρ₁ + Module.finrank ℂ ρ₂ = Module.finrank ℂ ρ := by
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  let p : ρ →ₗ[ℂ] ρ := W.subtype.comp (W.projectionOnto U hU)
  have hp_mem : ∀ v : ρ, p v ∈ W := fun v => (W.projectionOnto U hU v).2
  have hp_id : ∀ v ∈ W, p v = v := fun v hv => by
    have h := Submodule.projectionOnto_apply_left hU ⟨v, hv⟩
    exact congrArg Subtype.val h
  let pAvg : ρ →ₗ[ℂ] ρ :=
    (Fintype.card G : ℂ)⁻¹ • ∑ g : G, ρ.ρ g ∘ₗ p ∘ₗ ρ.ρ g⁻¹
  have hpAvg_mem : ∀ v : ρ, pAvg v ∈ W := by
    intro v
    change (Fintype.card G : ℂ)⁻¹ • (∑ g : G, ρ.ρ g ∘ₗ p ∘ₗ ρ.ρ g⁻¹) v ∈ W
    rw [LinearMap.sum_apply]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro g _
    exact hW g _ (hp_mem _)
  have hpAvg_id : ∀ v ∈ W, pAvg v = v := by
    intro v hv
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [pAvg, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have hterm : ∀ g : G, ρ.ρ g (p (ρ.ρ g⁻¹ v)) = v := by
      intro g
      rw [hp_id _ (hW g⁻¹ v hv)]
      have : (ρ.ρ g * ρ.ρ g⁻¹) v = v := by rw [← map_mul, mul_inv_cancel, map_one]; rfl
      exact this
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have hpAvg_comm : ∀ g : G, ∀ v : ρ, pAvg (ρ.ρ g v) = ρ.ρ g (pAvg v) := by
    intro g v
    simp only [pAvg, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun x => ?_)
    have h1 : ρ.ρ (g⁻¹ * x)⁻¹ v = ρ.ρ x⁻¹ (ρ.ρ g v) := by
      rw [mul_inv_rev, inv_inv, map_mul]; rfl
    have h2 : ρ.ρ g (ρ.ρ (g⁻¹ * x) (p (ρ.ρ (g⁻¹ * x)⁻¹ v))) = ρ.ρ x (p (ρ.ρ x⁻¹ (ρ.ρ g v))) := by
      rw [h1]
      have hg : ρ.ρ g * ρ.ρ (g⁻¹ * x) = ρ.ρ x := by rw [← map_mul]; group
      exact LinearMap.congr_fun hg _
    simp [Equiv.coe_mulLeft]
  let W' : Submodule ℂ ρ := LinearMap.ker pAvg
  have hW' : ∀ g : G, ∀ v ∈ W', ρ.ρ g v ∈ W' := by
    intro g v hv
    show pAvg (ρ.ρ g v) = 0
    rw [hpAvg_comm, hv, map_zero]
  have hcompl : IsCompl W W' := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro v ⟨hvW, hvW'⟩
      exact (hpAvg_id v hvW).symm.trans hvW'
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv1 : pAvg v ∈ W := hpAvg_mem v
      have hv2 : v - pAvg v ∈ W' := by
        show pAvg (v - pAvg v) = 0
        rw [map_sub, hpAvg_id _ hv1, sub_self]
      have hsum : pAvg v + (v - pAvg v) = v := add_sub_cancel _ _
      rw [← hsum]
      exact Submodule.add_mem_sup hv1 hv2
  let ρ₁ : FDRep ℂ G := FDRep.of
    { toFun := fun g => (ρ.ρ g).restrict (fun v hv => hW g v hv)
      map_one' := by ext ⟨v, hv⟩; simp
      map_mul' := fun g₁ g₂ => by ext ⟨v, hv⟩; simp [map_mul] }
  let ρ₂ : FDRep ℂ G := FDRep.of
    { toFun := fun g => (ρ.ρ g).restrict (fun v hv => hW' g v hv)
      map_one' := by ext ⟨v, hv⟩; simp
      map_mul' := fun g₁ g₂ => by ext ⟨v, hv⟩; simp [map_mul] }
  let eSub : (W × W') ≃ₗ[ℂ] ρ := Submodule.prodEquivOfIsCompl W W' hcompl
  let eLin : (prodFDRep ρ₁ ρ₂ : Type) ≃ₗ[ℂ] ρ := eSub
  have heIso : ρ ≅ prodFDRep ρ₁ ρ₂ :=
    (mkFDRepIso eLin (fun g (p : W × W') => by
      change ρ.ρ g p.1.1 + ρ.ρ g p.2.1 = ρ.ρ g (p.1.1 + p.2.1)
      exact (map_add (ρ.ρ g) p.1.1 p.2.1).symm)).symm
  refine ⟨ρ₁, ρ₂, ⟨heIso⟩, rfl, ?_⟩
  exact Submodule.finrank_add_eq_of_isCompl hcompl

/-- An `FDRep ℂ G` of positive dimension with no proper nonzero `G`-invariant submodule is `Simple`. -/
lemma fdrep_simple_of_no_proper_subrep {G : Type} [Group G] [Fintype G] (ρ : FDRep ℂ G)
    (hpos : 0 < Module.finrank ℂ ρ)
    (hno : ∀ W : Submodule ℂ ρ, (∀ g v, v ∈ W → ρ.ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Simple ρ := by
  have _ := neZeroCardComplex G
  rw [FDRep.simple_iff_end_is_rank_one]
  have hscalar : ∀ f : ρ ⟶ ρ, ∃ c : ℂ, f = c • 𝟙 ρ := by
    intro f
    have _ : Nontrivial ρ := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (fdrepHomLinear f)
    let K : Submodule ℂ ρ := Module.End.eigenspace (fdrepHomLinear f) c
    have hK_inv : ∀ g v, v ∈ K → ρ.ρ g v ∈ K := by
      intro g v hv
      have hfv : fdrepHomLinear f v = c • v := Module.End.mem_eigenspace_iff.mp hv
      rw [Module.End.mem_eigenspace_iff, fdrep_hom_comm f g v, hfv, map_smul]
    have hK_ne : K ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hc
    have hK_top : K = ⊤ := (hno K hK_inv).resolve_left hK_ne
    refine ⟨c, fdrepHom_ext fun v => ?_⟩
    have hv : v ∈ K := hK_top ▸ Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.mp hv
  have h1_ne : (𝟙 ρ : ρ ⟶ ρ) ≠ 0 := by
    intro h0
    have _ : Nontrivial ρ := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : ρ)
    have := congrArg (fun f : ρ ⟶ ρ => fdrepHomLinear f v) h0
    exact hv (by simpa [fdrepHomLinear] using this)
  have heq : (ρ ⟶ ρ) ≃ₗ[ℂ] ℂ :=
    { toFun := fun f => (hscalar f).choose
      invFun := fun c => c • 𝟙 ρ
      map_add' := fun f₁ f₂ => by
        have h1 := (hscalar f₁).choose_spec
        have h2 := (hscalar f₂).choose_spec
        have h12 := (hscalar (f₁ + f₂)).choose_spec
        have heq1 : ((hscalar (f₁ + f₂)).choose - ((hscalar f₁).choose + (hscalar f₂).choose)) •
            (𝟙 ρ : ρ ⟶ ρ) = 0 := by
          rw [sub_smul, add_smul, ← h12, ← h1, ← h2, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp heq1).resolve_right h1_ne)
      map_smul' := fun a f => by
        have hf := (hscalar f).choose_spec
        have haf := (hscalar (a • f)).choose_spec
        have heq1 : ((hscalar (a • f)).choose - a * (hscalar f).choose) • (𝟙 ρ : ρ ⟶ ρ) = 0 := by
          rw [sub_smul, mul_smul, ← haf, ← hf, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp heq1).resolve_right h1_ne)
      left_inv := fun f => (hscalar f).choose_spec.symm
      right_inv := fun c => by
        have hc := (hscalar (c • 𝟙 ρ)).choose_spec
        have heq1 : ((hscalar (c • 𝟙 ρ)).choose - c) • (𝟙 ρ : ρ ⟶ ρ) = 0 := by
          rw [sub_smul, ← hc, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp heq1).resolve_right h1_ne) }
  rw [LinearEquiv.finrank_eq heq, Module.finrank_self]

/-- Induction principle on `FDRep ℂ G` via Maschke splitting into `Simple` objects. -/
lemma fdrep_induction_simple {G : Type} [Group G] [Fintype G]
    (P : FDRep ℂ G → Prop)
    (hzero : ∀ ρ : FDRep ℂ G, Module.finrank ℂ ρ = 0 → P ρ)
    (hsimple : ∀ ρ : FDRep ℂ G, Simple ρ → P ρ)
    (hiso : ∀ {ρ₁ ρ₂ : FDRep ℂ G}, Nonempty (ρ₁ ≅ ρ₂) → P ρ₂ → P ρ₁)
    (hprod : ∀ ρ₁ ρ₂ : FDRep ℂ G, P ρ₁ → P ρ₂ → P (prodFDRep ρ₁ ρ₂)) :
    ∀ ρ : FDRep ℂ G, P ρ := by
  intro ρ
  suffices h : ∀ n : ℕ, ∀ V : FDRep ℂ G, Module.finrank ℂ V = n → P V from h _ ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V hdim
    by_cases hn0 : n = 0
    · exact hzero V (hn0 ▸ hdim)
    · have hpos : 0 < Module.finrank ℂ V := by omega
      by_cases hprop : ∃ W : Submodule ℂ V, (∀ g v, v ∈ W → V.ρ g v ∈ W) ∧ W ≠ ⊥ ∧ W ≠ ⊤
      · rcases hprop with ⟨W, hW_inv, hW_bot, hW_top⟩
        obtain ⟨ρ₁, ρ₂, ⟨eIso⟩, hdim1, hsum⟩ := fdrep_maschke_split V W hW_inv
        have hpos1 : 0 < Module.finrank ℂ ρ₁ := by
          rw [hdim1]
          obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_bot
          exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨w, hwW⟩, fun h => hw0 (congrArg Subtype.val h)⟩
        have hlt1 : Module.finrank ℂ ρ₁ < n := by
          rw [hdim1, ← hdim, ← finrank_top ℂ V]
          exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW_top)
        have hlt2 : Module.finrank ℂ ρ₂ < n := by omega
        exact hiso ⟨eIso⟩ (hprod ρ₁ ρ₂ (ih _ hlt1 ρ₁ rfl) (ih _ hlt2 ρ₂ rfl))
      · push Not at hprop
        have hno : ∀ W : Submodule ℂ V, (∀ g v, v ∈ W → V.ρ g v ∈ W) → W = ⊥ ∨ W = ⊤ := by
          intro W hW
          by_cases hb : W = ⊥
          · exact Or.inl hb
          · exact Or.inr (hprop W hW hb)
        exact hsimple V (fdrep_simple_of_no_proper_subrep V hpos hno)

/-- Existence of a finite complete list of pairwise non-isomorphic simple `FDRep ℂ G` objects. -/
lemma exists_complete_simple_list (G : Type) [Group G] [Fintype G] :
    ∃ (N : ℕ) (S : Fin N → FDRep ℂ G),
      (∀ i, Simple (S i)) ∧
      (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
      (∀ ρ : FDRep ℂ G, Simple ρ → ∃ i : Fin N, Nonempty (ρ ≅ S i)) := by
  classical
  let _ := invertibleCardComplex G
  have hbound : ∀ (L : List (FDRep ℂ G)),
      (∀ i : Fin L.length, Simple (L.get i)) →
      (∀ i j : Fin L.length, Nonempty (L.get i ≅ L.get j) → i = j) →
      L.length ≤ Fintype.card G := by
    intro L hS hpair
    have hli : LinearIndependent ℂ (fun i : Fin L.length => (L.get i).character) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hdot : (Nat.card G : ℂ)⁻¹ *
          ∑ g : G, (∑ j : Fin L.length, c j • (L.get j).character) g * (L.get i).character g⁻¹ = 0 := by
        rw [hc]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum] at hdot
      rw [Finset.sum_comm] at hdot
      have hterm : ∀ j : Fin L.length,
          ∑ g : G, (Nat.card G : ℂ)⁻¹ * (c j * (L.get j).character g * (L.get i).character g⁻¹) =
            if j = i then c i else 0 := by
        intro j
        have _ := hS j
        have _ := hS i
        have horth := FDRep.char_orthonormal (L.get j) (L.get i)
        have hfactor : ∑ g : G,
            (Nat.card G : ℂ)⁻¹ * (c j * (L.get j).character g * (L.get i).character g⁻¹) =
            c j * ((Nat.card G : ℂ)⁻¹ * ∑ g : G, (L.get j).character g * (L.get i).character g⁻¹) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => by ring
        rw [hfactor, horth]
        by_cases hji : j = i
        · subst hji; simp [Nonempty.intro (Iso.refl _)]
        · have hnot : ¬ Nonempty (L.get j ≅ L.get i) := fun h => hji (hpair j i h)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
            ite_eq_right_iff.mpr (fun h => absurd h hji), mul_zero]
      simp_rw [hterm] at hdot
      simpa using hdot
    have hle := hli.fintype_card_le_finrank
    simpa [Module.finrank_pi_fintype] using hle
  let P : ℕ → Prop := fun k =>
    ∃ L : List (FDRep ℂ G), L.length = k ∧
      (∀ i : Fin L.length, Simple (L.get i)) ∧
      (∀ i j : Fin L.length, Nonempty (L.get i ≅ L.get j) → i = j)
  have hP0 : P 0 := ⟨[], rfl, fun i => i.elim0, fun i => i.elim0⟩
  have hPub : ∀ k, P k → k ≤ Fintype.card G := fun k ⟨L, hlen, hS, hpair⟩ =>
    hlen ▸ hbound L hS hpair
  let kMax := Nat.findGreatest P (Fintype.card G)
  have hkMax : P kMax := Nat.findGreatest_spec (Nat.zero_le _) hP0
  rcases hkMax with ⟨L, hlen, hS, hpair⟩
  refine ⟨L.length, fun i => L.get i, hS, hpair, ?_⟩
  intro ρ hρ
  by_contra hnone
  let L' : List (FDRep ℂ G) := ρ :: L
  have hS' : ∀ i : Fin L'.length, Simple (L'.get i) := by
    intro ⟨idx, hidx⟩
    cases idx with
    | zero => exact hρ
    | succ m => exact hS ⟨m, Nat.lt_of_succ_lt_succ hidx⟩
  have hpair' : ∀ i j : Fin L'.length, Nonempty (L'.get i ≅ L'.get j) → i = j := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hiso
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ m => exact absurd ⟨⟨m, Nat.lt_of_succ_lt_succ hj⟩, hiso⟩ hnone
    | succ m =>
      cases j with
      | zero =>
        rcases hiso with ⟨e⟩
        exact absurd ⟨⟨m, Nat.lt_of_succ_lt_succ hi⟩, ⟨e.symm⟩⟩ hnone
      | succ n =>
        have hmn := hpair ⟨m, Nat.lt_of_succ_lt_succ hi⟩ ⟨n, Nat.lt_of_succ_lt_succ hj⟩ hiso
        exact Fin.ext (congrArg Nat.succ (Fin.mk.inj hmn))
  have hPk1 : P (kMax + 1) := ⟨L', by simp [L', hlen], hS', hpair'⟩
  have hle1 : kMax + 1 ≤ Fintype.card G := hPub _ hPk1
  have hge := Nat.le_findGreatest hle1 hPk1
  omega

/-- **Master Brauer Assembly Theorem:** On any finite group `G`, any entire non-zero-germ
isomorphism-invariant direct-sum-multiplicative family `L` matching `homMultiplicity` on all cyclic
subgroup inductions `Ind_H^G χ` matches `homMultiplicity ρ V` on every `ρ : FDRep ℂ G`. -/
theorem brauer_assembly_core {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) (L : FDRep ℂ G → (ℂ → ℂ))
    (hL_ana : ∀ ρ, AnalyticOnNhd ℂ (L ρ) Set.univ ∧ analyticOrderAt (L ρ) 1 ≠ ⊤)
    (hL_iso : ∀ {ρ₁ ρ₂ : FDRep ℂ G}, Nonempty (ρ₁ ≅ ρ₂) → L ρ₁ = L ρ₂)
    (hL_prod : ∀ ρ₁ ρ₂ : FDRep ℂ G, L (prodFDRep ρ₁ ρ₂) = fun s => L ρ₁ s * L ρ₂ s)
    (hL_cyc : ∀ (H : Subgroup G) [IsCyclic H] (χ : H →* ℂˣ),
      analyticOrderNatAt (L (indSubgroupFDRep H (oneDimFDRep χ))) 1 =
        homMultiplicity (oneDimFDRep χ) (resFDRep H.subtype V)) :
    ∀ ρ : FDRep ℂ G, AnalyticVanishingOrder (L ρ) (homMultiplicity ρ V) := by
  classical
  let _ := invertibleCardComplex G
  obtain ⟨N, S, hS, hpair, hcomplete⟩ := exists_complete_simple_list G
  let ΔFun : ClassFunction G → ℂ := fun f =>
    ∑ i : Fin N,
      ((Nat.card G : ℂ)⁻¹ * ∑ g : G, f.1 g * (S i).character g⁻¹) *
        ((analyticOrderNatAt (L (S i)) 1 : ℂ) - (homMultiplicity (S i) V : ℂ))
  let Δ : ClassFunction G →ₗ[ℂ] ℂ :=
    { toFun := ΔFun
      map_add' := fun f₁ f₂ => by
        show ΔFun (f₁ + f₂) = ΔFun f₁ + ΔFun f₂
        dsimp only [ΔFun]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ∑ g : G, (f₁.1 g + f₂.1 g) * (S i).character g⁻¹ =
            (∑ g : G, f₁.1 g * (S i).character g⁻¹) + (∑ g : G, f₂.1 g * (S i).character g⁻¹) := by
          simp_rw [add_mul]; exact Finset.sum_add_distrib
        change ((Nat.card G : ℂ)⁻¹ * ∑ g : G, (f₁.1 g + f₂.1 g) * (S i).character g⁻¹) * _ = _
        rw [h1]; ring
      map_smul' := fun c f => by
        show ΔFun (c • f) = c * ΔFun f
        dsimp only [ΔFun]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ∑ g : G, (c * f.1 g) * (S i).character g⁻¹ =
            c * ∑ g : G, f.1 g * (S i).character g⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
        change ((Nat.card G : ℂ)⁻¹ * ∑ g : G, (c * f.1 g) * (S i).character g⁻¹) * _ = _
        rw [h1]; ring }
  have hΔ_eval : ∀ ρ : FDRep ℂ G,
      Δ (characterCF ρ) = (analyticOrderNatAt (L ρ) 1 : ℂ) - (homMultiplicity ρ V : ℂ) := by
    refine fdrep_induction_simple _ ?_ ?_ ?_ ?_
    · intro ρ hdim0
      have _ : Subsingleton ρ := Module.finrank_zero_iff.mp hdim0
      have hchar0 : characterCF ρ = 0 := by
        apply Subtype.ext; funext g
        change LinearMap.trace ℂ ρ (ρ.ρ g) = 0
        have : ρ.ρ g = 0 := by ext v; exact Subsingleton.elim _ _
        rw [this, map_zero]
      have hiso0 : Nonempty (ρ ≅ prodFDRep ρ ρ) :=
        ⟨mkFDRepIso
          { toFun := fun v => ((v, v) : ρ × ρ)
            invFun := fun (p : ρ × ρ) => p.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun (p : ρ × ρ) => Prod.ext rfl (Subsingleton.elim _ _) }
          (fun _ _ => Prod.ext rfl (Subsingleton.elim _ _))⟩
      have hord0 : analyticOrderNatAt (L ρ) 1 = 0 := by
        have heq := hL_iso hiso0
        have hmul_eq : L ρ = L ρ * L ρ := by
          ext s; exact congrFun (heq.trans (hL_prod ρ ρ)) s
        have hadd := analyticOrderNatAt_mul ((hL_ana ρ).1 1 (Set.mem_univ 1))
          ((hL_ana ρ).1 1 (Set.mem_univ 1)) (hL_ana ρ).2 (hL_ana ρ).2
        have hself : analyticOrderNatAt (L ρ) 1 =
            analyticOrderNatAt (L ρ) 1 + analyticOrderNatAt (L ρ) 1 := by
          conv_lhs => rw [hmul_eq]
          exact hadd
        omega
      have hhom0 : homMultiplicity ρ V = 0 := by
        have h1 := homMultiplicity_congr hiso0 ⟨Iso.refl V⟩
        rw [homMultiplicity_prod_left] at h1
        omega
      rw [hchar0, map_zero, hord0, hhom0]
      simp
    · intro ρ hρ
      obtain ⟨i₀, ⟨e⟩⟩ := hcomplete ρ hρ
      have hterm : ∀ i : Fin N,
          ((Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * (S i).character g⁻¹) *
            ((analyticOrderNatAt (L (S i)) 1 : ℂ) - (homMultiplicity (S i) V : ℂ)) =
          if i = i₀ then
            (analyticOrderNatAt (L ρ) 1 : ℂ) - (homMultiplicity ρ V : ℂ)
          else 0 := by
        intro i
        have _ := hS i
        rw [FDRep.char_orthonormal ρ (S i)]
        by_cases hi : i = i₀
        · subst hi
          have hL_eq : L (S i) = L ρ := (hL_iso ⟨e⟩).symm
          have hH_eq : homMultiplicity (S i) V = homMultiplicity ρ V :=
            (homMultiplicity_congr ⟨e⟩ ⟨Iso.refl V⟩).symm
          simp [Nonempty.intro e, hL_eq, hH_eq]
        · have hnot : ¬ Nonempty (ρ ≅ S i) := by
            rintro ⟨e'⟩
            exact hi (hpair i i₀ ⟨e'.symm ≪≫ e⟩)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
            ite_eq_right_iff.mpr (fun h => absurd h hi), zero_mul]
      show ΔFun (characterCF ρ) = _
      dsimp only [ΔFun, characterCF]
      simp_rw [hterm]
      simp
    · intro ρ₁ ρ₂ ⟨e⟩ hP
      have hchar : characterCF ρ₁ = characterCF ρ₂ := by
        apply Subtype.ext; funext g; exact character_iso e g
      rw [hchar, hP, hL_iso ⟨e⟩, homMultiplicity_congr ⟨e⟩ ⟨Iso.refl V⟩]
    · intro ρ₁ ρ₂ h1 h2
      have hchar : characterCF (prodFDRep ρ₁ ρ₂) = characterCF ρ₁ + characterCF ρ₂ := by
        apply Subtype.ext; funext g; exact character_prodFDRep ρ₁ ρ₂ g
      have hord : analyticOrderNatAt (L (prodFDRep ρ₁ ρ₂)) 1 =
          analyticOrderNatAt (L ρ₁) 1 + analyticOrderNatAt (L ρ₂) 1 := by
        have hmul : L (prodFDRep ρ₁ ρ₂) = L ρ₁ * L ρ₂ := funext (congrFun (hL_prod ρ₁ ρ₂))
        rw [hmul]
        exact analyticOrderNatAt_mul ((hL_ana ρ₁).1 1 (Set.mem_univ 1))
          ((hL_ana ρ₂).1 1 (Set.mem_univ 1)) (hL_ana ρ₁).2 (hL_ana ρ₂).2
      rw [hchar, map_add, h1, h2, hord, homMultiplicity_prod_left]
      push_cast
      ring
  have hΔ_zero : Δ = 0 := by
    refine cyclic_class_function_spanning_proof Δ (fun H _ _ χ => ?_)
    rw [← characterCF_indSubgroup_oneDim H χ, hΔ_eval]
    have hsh := (cm_step1_isotypic_shapiro_proof H V (oneDimFDRep χ)).2
    rw [hsh, hL_cyc H χ, sub_self]
  intro ρ
  refine ⟨(hL_ana ρ).1, ?_⟩
  have h0 : (analyticOrderNatAt (L ρ) 1 : ℂ) - (homMultiplicity ρ V : ℂ) = 0 := by
    rw [← hΔ_eval ρ, hΔ_zero]; rfl
  have heq_nat : analyticOrderNatAt (L ρ) 1 = homMultiplicity ρ V :=
    Nat.cast_injective (sub_eq_zero.mp h0)
  rw [← heq_nat, Nat.cast_analyticOrderNatAt (hL_ana ρ).2]

/-- Cyclic squeeze: if `r χ ≤ m χ` for all `χ` and `∑ m χ ≤ ∑ r χ`, then `r χ = m χ` for all `χ`. -/
lemma cyclic_sum_squeeze {ι : Type*} [Fintype ι] (r m : ι → ℕ)
    (hle : ∀ i, r i ≤ m i) (hsum : ∑ i, m i ≤ ∑ i, r i) :
    ∀ i, r i = m i := by
  have heq : ∑ i, r i = ∑ i, m i := le_antisymm (Finset.sum_le_sum fun i _ => hle i) hsum
  have hdiff : ∑ i, (m i - r i) = 0 := by
    have h1 : ∑ i, (m i - r i) + ∑ i, r i = ∑ i, m i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
    omega
  intro i
  have hzero := (Finset.sum_eq_zero_iff.mp hdiff) i (Finset.mem_univ i)
  have := hle i
  omega

end BSDArtinCMRM
