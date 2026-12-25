-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Inputs.OutsideDefs
public import BSDArtinCMRM.Inputs.OutsideSec45Defs
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Nth

@[expose] public section

namespace BSDArtinCMRM.Inputs.Witnesses

open BSDArtinCMRM BSDArtinCMRM.Inputs BSDArtinCMRM.Proofs
open scoped BigOperators Matrix Classical Polynomial

/-! ### Concrete Kernel-Checked Consistency Witnesses (`Inputs/Witnesses.lean`)

Constructs explicit, non-vacuous, kernel-checked instances for ALL SIX rewritten outside-input
interfaces (`OutsideSec4LiftData`, `OutsideSec4BlockData`, `OutsideSec5CalibData`,
`OutsidePairEquivData`, `OutsideDescentData`, `OutsideSlopeData`), proving joint consistency
under Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

/-! ### Shared Quaternion Units -/

private noncomputable def qUnitC (z : Circle) : (Quaternion ℝ)ˣ where
  val := ⟨(z : ℂ).re, (z : ℂ).im, 0, 0⟩
  inv := ⟨(z : ℂ).re, -(z : ℂ).im, 0, 0⟩
  val_inv := by
    have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h1 : Complex.normSq (z : ℂ) = 1 := by
        rw [Complex.normSq_eq_norm_sq]; simp
      rw [Complex.normSq_apply] at h1; linarith
    ext <;> simp <;> linarith
  inv_val := by
    have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h1 : Complex.normSq (z : ℂ) = 1 := by
        rw [Complex.normSq_eq_norm_sq]; simp
      rw [Complex.normSq_apply] at h1; linarith
    ext <;> simp <;> linarith

private noncomputable def qUnitCHom : Circle →* (Quaternion ℝ)ˣ where
  toFun := qUnitC
  map_one' := by apply Units.ext; ext <;> simp [qUnitC]
  map_mul' := fun z₁ z₂ => by
    apply Units.ext; ext <;> (simp [qUnitC, Complex.mul_re, Complex.mul_im]; try ring)

private lemma qUnitCHom_val (z : Circle) :
    ((qUnitCHom z : (Quaternion ℝ)ˣ) : Quaternion ℝ) = ⟨(z : ℂ).re, (z : ℂ).im, 0, 0⟩ := rfl

private lemma quat_re_sum {α : Type*} (s : Finset α) (f : α → Quaternion ℝ) :
    (∑ a ∈ s, f a).re = ∑ a ∈ s, (f a).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, QuaternionAlgebra.re_add, ih]

private noncomputable def iQuatUnit : (Quaternion ℝ)ˣ where
  val := ⟨0, 1, 0, 0⟩
  inv := ⟨0, -1, 0, 0⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private noncomputable def jQuatUnit : (Quaternion ℝ)ˣ where
  val := ⟨0, 0, 1, 0⟩
  inv := ⟨0, 0, -1, 0⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private noncomputable def qUnitComplex (a : ℂ) (ha : Complex.normSq a = 1) : (Quaternion ℝ)ˣ where
  val := ⟨a.re, a.im, 0, 0⟩
  inv := ⟨a.re, -a.im, 0, 0⟩
  val_inv := by rw [Complex.normSq_apply] at ha; ext <;> simp <;> linarith
  inv_val := by rw [Complex.normSq_apply] at ha; ext <;> simp <;> linarith

/-! ### Witness 1: `OutsideSec4LiftData` on `M = ℚ(i), E = ℚ` with Non-Finite `K_grp` & Faithful 2-Object Groupoid -/

private lemma qUnitComplex_eq {a b : ℂ} (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1) (hab : a = b) :
    qUnitComplex a ha = qUnitComplex b hb := by
  subst hab; rfl

private noncomputable def Qi_sub : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)

private abbrev Qi : Type := Qi_sub

private lemma isIntegral_Q_I : IsIntegral ℚ Complex.I :=
  ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp⟩

private instance instFinDimQi : FiniteDimensional ℚ Qi :=
  IntermediateField.adjoin.finiteDimensional isIntegral_Q_I

private noncomputable def iQi : Qi :=
  ⟨Complex.I, IntermediateField.subset_adjoin ℚ ({Complex.I} : Set ℂ) (Set.mem_singleton _)⟩

private lemma qi_decomp (x : Qi) : ∃ p q : ℚ, (x : ℂ) = (p : ℂ) + (q : ℂ) * Complex.I := by
  let S : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | ∃ p q : ℚ, z = (p : ℂ) + (q : ℂ) * Complex.I}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
        exact ⟨p₁ + p₂, q₁ + q₂, by push_cast; ring⟩
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
        refine ⟨p₁ * p₂ - q₁ * q₂, p₁ * q₂ + q₁ * p₂, ?_⟩
        push_cast
        calc ((p₁ : ℂ) + (q₁ : ℂ) * Complex.I) * ((p₂ : ℂ) + (q₂ : ℂ) * Complex.I)
            = (p₁ : ℂ) * p₂ + ((p₁ : ℂ) * q₂ + q₁ * p₂) * Complex.I + q₁ * q₂ * (Complex.I * Complex.I) := by ring
          _ = (p₁ : ℂ) * p₂ - q₁ * q₂ + ((p₁ : ℂ) * q₂ + q₁ * p₂) * Complex.I := by rw [Complex.I_mul_I]; ring
      inv_mem' := by
        rintro _ ⟨p, q, rfl⟩
        by_cases h0 : p ^ 2 + q ^ 2 = 0
        · have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
          have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
          exact ⟨0, 0, by simp [hp, hq]⟩
        · refine ⟨p / (p ^ 2 + q ^ 2), -q / (p ^ 2 + q ^ 2), ?_⟩
          have hdenC : ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h0
          apply inv_eq_of_mul_eq_one_right
          push_cast
          field_simp [hdenC]
          calc ((p : ℂ) + (q : ℂ) * Complex.I) * ((p : ℂ) - (q : ℂ) * Complex.I)
              = (p : ℂ) ^ 2 - (q : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
            _ = (p : ℂ) ^ 2 + (q : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
      algebraMap_mem' := fun r => ⟨r, 0, by simp⟩ }
  have hle : Qi_sub ≤ S := IntermediateField.adjoin_le_iff.mpr (by
    rintro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨0, 1, by simp⟩)
  exact hle x.2

private lemma conj_mem_Qi (x : Qi) : starRingEnd ℂ (x : ℂ) ∈ Qi_sub := by
  obtain ⟨p, q, hpq⟩ := qi_decomp x
  rw [hpq]
  simp only [map_add, map_mul, Complex.conj_I, map_ratCast]
  exact Qi_sub.add_mem (Qi_sub.algebraMap_mem p)
    (Qi_sub.mul_mem (Qi_sub.algebraMap_mem q) (Qi_sub.neg_mem iQi.2))

private noncomputable def conjQi : Qi ≃ₐ[ℚ] Qi where
  toFun := fun x => ⟨starRingEnd ℂ (x : ℂ), conj_mem_Qi x⟩
  invFun := fun x => ⟨starRingEnd ℂ (x : ℂ), conj_mem_Qi x⟩
  left_inv := fun x => Subtype.ext (by simp)
  right_inv := fun x => Subtype.ext (by simp)
  map_mul' := fun x y => Subtype.ext (by simp)
  map_add' := fun x y => Subtype.ext (by simp)
  commutes' := fun r => Subtype.ext (by simp)

private lemma qi_normSq_mem_rat (a : Qi) :
    ∃ r : ℚ, (r : ℝ) = Complex.normSq (a : ℂ) ∧ a * conjQi a = algebraMap ℚ Qi r := by
  obtain ⟨p, q, hpq⟩ := qi_decomp a
  refine ⟨p ^ 2 + q ^ 2, ?_, ?_⟩
  · rw [hpq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ratCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    push_cast; ring
  · apply Subtype.ext
    change (a : ℂ) * starRingEnd ℂ (a : ℂ) = algebraMap ℚ ℂ (p ^ 2 + q ^ 2)
    rw [hpq]
    simp only [map_add, map_mul, Complex.conj_I, map_ratCast]
    push_cast
    calc ((p : ℂ) + (q : ℂ) * Complex.I) * ((p : ℂ) + (q : ℂ) * -Complex.I)
        = (p : ℂ) ^ 2 - (q : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
      _ = (p : ℂ) ^ 2 + (q : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring

private lemma qi_normSq_eq_one_of_pol (src tgt : Bool) (f : Qi ≃ₗ[ℚ] Qi)
    (hM : if src = tgt then ∀ m x : Qi, f (m * x) = m * f x
          else ∀ m x : Qi, f (m * x) = conjQi m * f x)
    (hpol : if src = tgt then
              ∀ x y : Qi, Algebra.trace ℚ Qi (iQi * f x * conjQi (f y)) =
                Algebra.trace ℚ Qi (iQi * x * conjQi y)
            else
              ∀ x y : Qi, Algebra.trace ℚ Qi (iQi * f x * conjQi (f y)) =
                -Algebra.trace ℚ Qi (iQi * x * conjQi y)) :
    Complex.normSq ((f 1 : Qi) : ℂ) = 1 := by
  obtain ⟨r, hr_eq, hr_mul⟩ := qi_normSq_mem_rat (f 1)
  have hi_mul_conj : iQi * conjQi iQi = 1 := by
    apply Subtype.ext
    change Complex.I * starRingEnd ℂ Complex.I = 1
    simp
  have htr1 : Algebra.trace ℚ Qi (1 : Qi) = (Module.finrank ℚ Qi : ℚ) := by
    have h := Algebra.trace_algebraMap (R := ℚ) (S := Qi) (1 : ℚ)
    simpa using h
  have htr_pos : (Module.finrank ℚ Qi : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := Qi)).ne'
  by_cases hst : src = tgt
  · simp only [hst, ↓reduceIte] at hM hpol
    have hspec := hpol 1 iQi
    have hfi : f iQi = iQi * f 1 := by simpa using hM iQi 1
    have hLHS : iQi * f 1 * conjQi (f iQi) = algebraMap ℚ Qi r := by
      rw [hfi, map_mul]
      calc iQi * f 1 * (conjQi iQi * conjQi (f 1))
          = (iQi * conjQi iQi) * (f 1 * conjQi (f 1)) := by ring
        _ = 1 * algebraMap ℚ Qi r := by rw [hi_mul_conj, hr_mul]
        _ = algebraMap ℚ Qi r := one_mul _
    have hRHS : iQi * 1 * conjQi iQi = 1 := by rw [mul_one, hi_mul_conj]
    rw [hLHS, hRHS, Algebra.trace_algebraMap, htr1] at hspec
    have hr1 : r = 1 := by
      have : r * (Module.finrank ℚ Qi : ℚ) = 1 * (Module.finrank ℚ Qi : ℚ) := by
        simpa [smul_eq_mul, mul_comm] using hspec
      exact mul_right_cancel₀ htr_pos this
    rw [← hr_eq, hr1]; norm_num
  · simp only [hst, ↓reduceIte] at hM hpol
    have hspec := hpol 1 iQi
    have hfi : f iQi = conjQi iQi * f 1 := by simpa using hM iQi 1
    have hconj_i : conjQi (conjQi iQi) = iQi := Subtype.ext (by simp [conjQi])
    have hi2 : iQi * iQi = -1 := Subtype.ext (by change Complex.I * Complex.I = -1; exact Complex.I_mul_I)
    have hLHS : iQi * f 1 * conjQi (f iQi) = -(algebraMap ℚ Qi r) := by
      rw [hfi, map_mul, hconj_i]
      calc iQi * f 1 * (iQi * conjQi (f 1))
          = (iQi * iQi) * (f 1 * conjQi (f 1)) := by ring
        _ = (-1) * algebraMap ℚ Qi r := by rw [hi2, hr_mul]
        _ = -(algebraMap ℚ Qi r) := by ring
    have hRHS : iQi * 1 * conjQi iQi = 1 := by rw [mul_one, hi_mul_conj]
    rw [hLHS, hRHS, map_neg, Algebra.trace_algebraMap, htr1] at hspec
    have hr1 : r = 1 := by
      have : -(r * (Module.finrank ℚ Qi : ℚ)) = -(1 * (Module.finrank ℚ Qi : ℚ)) := by
        simpa [smul_eq_mul, mul_comm] using hspec
      exact mul_right_cancel₀ htr_pos (neg_inj.mp this)
    rw [← hr_eq, hr1]; norm_num

private def permSwapBool : Multiplicative (ZMod 2) →* Equiv.Perm Bool where
  toFun := fun g => if Multiplicative.toAdd g = 0 then 1 else Equiv.swap false true
  map_one' := by simp
  map_mul' := fun g₁ g₂ => by
    change (if Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 0 then (1 : Equiv.Perm Bool) else Equiv.swap false true) =
      (if Multiplicative.toAdd g₁ = 0 then 1 else Equiv.swap false true) *
      (if Multiplicative.toAdd g₂ = 0 then 1 else Equiv.swap false true)
    fin_cases g₁ <;> fin_cases g₂ <;> decide

/-- **Kernel-Checked Consistency Witness 1 (`witness_4eA`):**
Actual `M = ℚ(i), E = ℚ`, genuinely non-finite `K_grp = BlockPermGrp permSwapBool` containing the
connected circle `S¹`, non-trivial wreath-product block swap on `Bool`, and faithful 2-object
groupoid frame functor `b_frame` with `b(-id) = -1, b(i) = i, b(s) = j, b(^c s) = -j`! -/
theorem witness_4eA : Nonempty (OutsideSec4LiftData (H := Unit)) := by
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hσ2 : σ * σ = 1 := by
    change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
    rfl
  have hσ_ne1 : σ ≠ 1 := by decide
  let T_tor : Subgroup (Bool → Circle) :=
    { carrier := {t | t true = t false}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by change a true * b true = a false * b false; rw [ha, hb]
      inv_mem' := fun {a} ha => by change (a true)⁻¹ = (a false)⁻¹; rw [ha] }
  let T_grp : Subgroup (BlockPermGrp permSwapBool) :=
    { carrier := {x | x.fin = 1 ∧ ∃ z : Circle, ∀ k, x.blk k = qUnitCHom z}
      one_mem' := ⟨rfl, 1, fun _ => by simp⟩
      mul_mem' := fun {a b} ⟨ha1, za, hza⟩ ⟨hb1, zb, hzb⟩ =>
        ⟨by simp [ha1, hb1], za * zb, fun k => by simp [ha1, hza, hzb, map_mul]⟩
      inv_mem' := fun {a} ⟨ha1, za, hza⟩ =>
        ⟨by simp [ha1], za⁻¹, fun k => by simp [ha1, hza, map_inv]⟩ }
  let U_grp : Subgroup (BlockPermGrp permSwapBool) :=
    { carrier := {x | (x.fin = 1 ∧ ∃ z : Circle, ∀ k, x.blk k = qUnitCHom z) ∨
                      (x.fin = σ ∧ ∃ z : Circle, ∀ k, x.blk k = jQuatUnit * qUnitCHom z)}
      one_mem' := Or.inl ⟨rfl, 1, fun _ => by simp⟩
      mul_mem' := by
        have hcomm : ∀ z : Circle, qUnitCHom z * jQuatUnit = jQuatUnit * qUnitCHom z⁻¹ := fun z => by
          apply Units.ext
          change (qUnitC z : Quaternion ℝ) * (jQuatUnit : Quaternion ℝ) =
            (jQuatUnit : Quaternion ℝ) * (qUnitC z⁻¹ : Quaternion ℝ)
          simp only [qUnitC, jQuatUnit, Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im]
          ext <;> simp
        let zN1 : Circle := (-1 : Circle)
        have hj2 : jQuatUnit * jQuatUnit = qUnitCHom zN1 := by
          apply Units.ext
          change (jQuatUnit : Quaternion ℝ) * (jQuatUnit : Quaternion ℝ) = (qUnitC zN1 : Quaternion ℝ)
          ext <;> simp [jQuatUnit, qUnitC, zN1]
        rintro a b (⟨ha1, za, hza⟩ | ⟨haσ, za, hza⟩) (⟨hb1, zb, hzb⟩ | ⟨hbσ, zb, hzb⟩)
        · exact Or.inl ⟨by simp [ha1, hb1], za * zb, fun k => by simp [ha1, hza, hzb, map_mul]⟩
        · refine Or.inr ⟨by simp [ha1, hbσ], za⁻¹ * zb, fun k => ?_⟩
          simp only [BlockPermGrp.mul_blk, ha1, hza, hzb, map_mul]
          rw [← mul_assoc, hcomm za, mul_assoc]
        · refine Or.inr ⟨by simp [haσ, hb1], za * zb, fun k => ?_⟩
          simp only [BlockPermGrp.mul_blk, hza, hzb, mul_assoc, map_mul]
        · refine Or.inl ⟨by simp [haσ, hbσ, hσ2], zN1 * za⁻¹ * zb, fun k => ?_⟩
          simp only [BlockPermGrp.mul_blk, hza, hzb]
          calc jQuatUnit * qUnitCHom za * (jQuatUnit * qUnitCHom zb)
              = jQuatUnit * (qUnitCHom za * jQuatUnit) * qUnitCHom zb := by group
            _ = (jQuatUnit * jQuatUnit) * qUnitCHom za⁻¹ * qUnitCHom zb := by rw [hcomm za]; group
            _ = qUnitCHom zN1 * qUnitCHom za⁻¹ * qUnitCHom zb := by rw [hj2]
            _ = qUnitCHom (zN1 * za⁻¹ * zb) := by simp only [map_mul]
      inv_mem' := by
        have hcomm : ∀ z : Circle, qUnitCHom z * jQuatUnit = jQuatUnit * qUnitCHom z⁻¹ := fun z => by
          apply Units.ext
          change (qUnitC z : Quaternion ℝ) * (jQuatUnit : Quaternion ℝ) =
            (jQuatUnit : Quaternion ℝ) * (qUnitC z⁻¹ : Quaternion ℝ)
          simp only [qUnitC, jQuatUnit, Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im]
          ext <;> simp
        let zN1 : Circle := (-1 : Circle)
        have hjinv : jQuatUnit⁻¹ = jQuatUnit * qUnitCHom zN1 := by
          apply Units.ext
          change ((jQuatUnit⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
            (jQuatUnit : Quaternion ℝ) * (qUnitC zN1 : Quaternion ℝ)
          ext <;> simp [jQuatUnit, qUnitC, zN1]
        rintro a (⟨ha1, za, hza⟩ | ⟨haσ, za, hza⟩)
        · exact Or.inl ⟨by simp [ha1], za⁻¹, fun k => by simp [ha1, hza, map_inv]⟩
        · refine Or.inr ⟨by simp [haσ]; exact inv_eq_of_mul_eq_one_right hσ2,
            za * zN1, fun k => ?_⟩
          simp only [BlockPermGrp.inv_blk, hza, mul_inv_rev, ← map_inv, hjinv, map_mul]
          calc qUnitCHom za⁻¹ * (jQuatUnit * qUnitCHom zN1)
              = (qUnitCHom za⁻¹ * jQuatUnit) * qUnitCHom zN1 := by group
            _ = jQuatUnit * qUnitCHom za * qUnitCHom zN1 := by rw [hcomm za⁻¹, inv_inv]
            _ = jQuatUnit * (qUnitCHom za * qUnitCHom zN1) := by group }
  have hTU : T_grp ≤ U_grp := fun _ hx => Or.inl hx
  have hT_norm : ∀ (u : U_grp) (t : T_grp),
      (u : BlockPermGrp permSwapBool) * (t : BlockPermGrp permSwapBool) * (u : BlockPermGrp permSwapBool)⁻¹ ∈ T_grp := by
    intro u t
    have hmem := U_grp.mul_mem (U_grp.mul_mem u.2 (hTU t.2)) (U_grp.inv_mem u.2)
    have hfin1 : ((u : BlockPermGrp permSwapBool) * (t : BlockPermGrp permSwapBool) * (u : BlockPermGrp permSwapBool)⁻¹).fin = 1 := by
      simp [t.2.1]
    rcases hmem with h1 | hσ
    · exact h1
    · exfalso; exact hσ_ne1 (hσ.1.symm.trans hfin1)
  have hqC_inj : Function.Injective qUnitCHom := by
    intro z₁ z₂ h
    have hq := congrArg Units.val h
    apply Subtype.ext; apply Complex.ext
    · exact congrArg QuaternionAlgebra.re hq
    · exact congrArg QuaternionAlgebra.imI hq
  let eT : T_grp ≃* T_tor :=
    { toFun := fun t => ⟨fun _ => t.2.2.choose, rfl⟩
      invFun := fun t => ⟨⟨fun _ => qUnitCHom (t.1 false), 1⟩, rfl, t.1 false, fun _ => rfl⟩
      left_inv := fun t => by
        apply Subtype.ext; apply BlockPermGrp.ext
        · funext k; exact (t.2.2.choose_spec k).symm
        · exact t.2.1.symm
      right_inv := fun t => by
        apply Subtype.ext; funext k
        have hspec := (⟨rfl, t.1 false, fun _ => rfl⟩ : (⟨fun _ => qUnitCHom (t.1 false), 1⟩ : BlockPermGrp permSwapBool) ∈ T_grp).2.choose_spec false
        have hval := hqC_inj hspec.symm
        cases k
        · exact hval
        · exact hval.trans t.2.symm
      map_mul' := fun a b => by
        apply Subtype.ext; funext k
        have hab := (T_grp.mul_mem a.2 b.2).2.choose_spec false
        have ha := a.2.2.choose_spec false
        have hb := b.2.2.choose_spec false
        have hmul : ((a.1 * b.1).blk false) = qUnitCHom (a.2.2.choose * b.2.2.choose) := by
          rw [BlockPermGrp.mul_blk]
          have hperm : (permSwapBool a.1.fin⁻¹) false = false := by simp [a.2.1]
          rw [hperm, ha, hb, map_mul]
        exact hqC_inj (hab.symm.trans hmul) }
  let c_U : U_grp := ⟨⟨fun _ => jQuatUnit, σ⟩, Or.inr ⟨rfl, 1, fun _ => by simp⟩⟩
  let b_frame_fn : ∀ (_k : Bool) (src tgt : Bool) (f : Qi ≃ₗ[ℚ] Qi),
      (if src = tgt then ∀ m x : Qi, f (m * x) = m * f x
       else ∀ m x : Qi, f (m * x) = conjQi m * f x) →
      (if src = tgt then
         ∀ x y : Qi, Algebra.trace ℚ Qi (iQi * f x * conjQi (f y)) = Algebra.trace ℚ Qi (iQi * x * conjQi y)
       else
         ∀ x y : Qi, Algebra.trace ℚ Qi (iQi * f x * conjQi (f y)) = -Algebra.trace ℚ Qi (iQi * x * conjQi y)) →
      (Quaternion ℝ)ˣ := fun _ src tgt f hM hpol =>
    let u := qUnitComplex ((f 1 : Qi) : ℂ) (qi_normSq_eq_one_of_pol src tgt f hM hpol)
    match src, tgt with
    | false, false => u
    | true,  true  => u
    | true,  false => u * jQuatUnit
    | false, true  => u * (-jQuatUnit)
  have hju : ∀ (a : ℂ) (ha : Complex.normSq a = 1) (ha' : Complex.normSq (starRingEnd ℂ a) = 1),
      jQuatUnit * qUnitComplex a ha = qUnitComplex (starRingEnd ℂ a) ha' * jQuatUnit := fun a ha ha' => by
    apply Units.ext; ext <;> simp [jQuatUnit, qUnitComplex]
  have hnegj_mul_j : (-jQuatUnit) * jQuatUnit = 1 := by apply Units.ext; ext <;> simp [jQuatUnit]
  have hj_mul_negj : jQuatUnit * (-jQuatUnit) = 1 := by apply Units.ext; ext <;> simp [jQuatUnit]
  have hqmul : ∀ (a b : ℂ) (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1) (hab : Complex.normSq (a * b) = 1),
      qUnitComplex a ha * qUnitComplex b hb = qUnitComplex (a * b) hab := fun a b ha hb hab => by
    apply Units.ext; ext <;> (simp [qUnitComplex, Complex.mul_re, Complex.mul_im]; try ring)
  refine ⟨{
    K_grp := BlockPermGrp permSwapBool
    T_grp := T_grp
    K_N := T_grp
    hTK_N := le_refl _
    instFinKN := by
      have : Subsingleton (T_grp ⧸ T_grp.subgroupOf T_grp) := by
        refine ⟨fun a b => ?_⟩
        induction a using QuotientGroup.induction_on with | H x =>
        induction b using QuotientGroup.induction_on with | H y =>
        rw [QuotientGroup.eq]; exact T_grp.mul_mem (T_grp.inv_mem x.2) y.2
      infer_instance
    ι_pl := Bool
    i₀ := false
    T_tor := T_tor
    eT := eT
    coord_KN := (T_tor.subtype).comp eT.toMonoidHom
    hcoord_KN_ext := fun _ => rfl
    hdetect := fun t ht => by
      let m : Bool → ℤ := fun b => if b then 1 else -1
      have hm : ∀ s ∈ T_tor, (∏ i : Bool, (s i : ℂ) ^ (m i)) = 1 := fun s hs => by
        have hst : (s true : ℂ) = (s false : ℂ) := congrArg Subtype.val hs
        simp only [Fintype.prod_bool, m, ↓reduceIte, Bool.false_eq_true, zpow_one, zpow_neg_one, hst]
        exact mul_inv_cancel₀ (Circle.coe_ne_zero _)
      have h1 := ht m hm
      simp only [Fintype.prod_bool, m, ↓reduceIte, Bool.false_eq_true, zpow_one, zpow_neg_one] at h1
      apply Subtype.ext
      have hne : (t false : ℂ) ≠ 0 := Circle.coe_ne_zero _
      calc (t true : ℂ) = (t true : ℂ) * (t false : ℂ)⁻¹ * (t false : ℂ) := by field_simp [hne]
        _ = 1 * (t false : ℂ) := by rw [h1]
        _ = (t false : ℂ) := one_mul _
    Place_N := Circle
    S_bad_N := ∅
    ψ_hecke := fun _ v => v
    e_hodge := fun _ => 1
    he_hodge := fun _ => Or.inl rfl
    hprime_return := fun v _ =>
      ⟨eT.symm ⟨fun _ => v, rfl⟩, fun i => by
        change (eT (eT.symm ⟨fun _ => v, rfl⟩) : Bool → Circle) i = v
        rw [eT.apply_symm_apply]⟩
    hhecke_unique := fun k hk =>
      ⟨1, Nat.one_pos, fun z => by
        have h1 := hk z (Finset.notMem_empty z)
        simp only [Fintype.prod_bool, Fintype.sum_bool, mul_one, Nat.cast_one, one_mul] at h1 ⊢
        rwa [zpow_add]⟩
    B_field := Qi
    ι_H := Qi →+* ℂ
    hodgeType := id
    hhodge := fun o heq => by
      have hi_eq := RingHom.congr_fun heq iQi
      have ho2 : (o iQi) ^ 2 = -1 := by
        rw [← map_pow]
        have hsq : iQi ^ 2 = -1 := Subtype.ext (by change Complex.I ^ 2 = -1; exact Complex.I_sq)
        rw [hsq, map_neg, map_one]
      have hreal : (o iQi).im = 0 := Complex.conj_eq_iff_im.mp hi_eq
      have hre2 : (o iQi).re ^ 2 = -1 := by
        have hre := congrArg Complex.re ho2
        rw [sq, Complex.mul_re, hreal] at hre
        simp only [mul_zero, sub_zero, Complex.neg_re, Complex.one_re] at hre
        linarith
      nlinarith [sq_nonneg (o iQi).re]
    M_cm := Qi
    conjM := conjQi
    hconjM_inv := fun x => Subtype.ext (by simp [conjQi])
    i_M := iQi
    hi_M_conj := Subtype.ext (by simp [conjQi, iQi])
    δ_cm := iQi
    hδ_cm_ne := fun h => Complex.I_ne_zero (congrArg Subtype.val h)
    hδ_cm := Subtype.ext (by simp [conjQi, iQi])
    Λ_per := ⊤
    hΛ_full := by simp
    N_den := 1
    hN_den := Nat.one_pos
    hΛ_comm := fun _ _ => trivial
    U_grp := U_grp
    hTU := hTU
    hT_norm_U := hT_norm
    G_fin := Multiplicative (ZMod 2)
    ι_blk := Bool
    perm_blk := permSwapBool
    i_of_blk := id
    k₀ := false
    hk₀ := rfl
    coord_U := U_grp.subtype
    hcoord_inj := Subtype.val_injective
    hKN_ker := fun u hu => by
      rcases u.2 with h1 | hσ
      · exact h1
      · exfalso; exact hσ_ne1 (hσ.1.symm.trans hu)
    hcoord_T_fin := fun t => t.2.1
    hcoord_T_blk := fun t k => by
      change ((t.1.blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
        ⟨((t.2.2.choose : Circle) : ℂ).re, ((t.2.2.choose : Circle) : ℂ).im, 0, 0⟩
      rw [t.2.2.choose_spec k]; rfl
    c_U := c_U
    hcoord_c_fin := hσ2
    he_hodge_conj := fun _ => rfl
    hT_conj_eq := fun _ _ => rfl
    b_frame := b_frame_fn
    hb_refl := fun _ o _ _ => by
      cases o <;> (apply Units.ext; ext <;> simp [b_frame_fn, qUnitComplex])
    hb_trans := fun _ o₁ o₂ o₃ f₁ f₂ hM₁ hpol₁ hM₂ hpol₂ hM₁₂ hpol₁₂ => by
      have ha₁ : Complex.normSq ((f₁ 1 : Qi) : ℂ) = 1 := qi_normSq_eq_one_of_pol o₁ o₂ f₁ hM₁ hpol₁
      have ha₂ : Complex.normSq ((f₂ 1 : Qi) : ℂ) = 1 := qi_normSq_eq_one_of_pol o₂ o₃ f₂ hM₂ hpol₂
      have ha₁₂ : Complex.normSq ((f₂ (f₁ 1) : Qi) : ℂ) = 1 :=
        qi_normSq_eq_one_of_pol o₁ o₃ (f₁.trans f₂) hM₁₂ hpol₁₂
      have hbar : Complex.normSq (starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) = 1 := by simpa using ha₁
      have hneg' : (-jQuatUnit) * qUnitComplex ((f₁ 1 : Qi) : ℂ) ha₁ =
          qUnitComplex (starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) hbar * (-jQuatUnit) := by
        apply Units.ext
        change ((-jQuatUnit : (Quaternion ℝ)ˣ) : Quaternion ℝ) * (qUnitComplex ((f₁ 1 : Qi) : ℂ) ha₁ : Quaternion ℝ) =
          (qUnitComplex (starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) hbar : Quaternion ℝ) * ((-jQuatUnit : (Quaternion ℝ)ˣ) : Quaternion ℝ)
        ext <;> simp [jQuatUnit, qUnitComplex]
      cases o₁ <;> cases o₂ <;> cases o₃ <;> dsimp only [b_frame_fn]
      · have hcomp : ((f₂ (f₁ 1) : Qi) : ℂ) = ((f₂ 1 : Qi) : ℂ) * ((f₁ 1 : Qi) : ℂ) := by
          have := hM₂ (f₁ 1) 1; simp only [mul_one] at this
          rw [this, mul_comm]; rfl
        exact (qUnitComplex_eq ha₁₂ (by rw [← hcomp]; exact ha₁₂) hcomp).trans (hqmul _ _ ha₂ ha₁ _).symm
      · have hcomp : ((f₂ (f₁ 1) : Qi) : ℂ) = ((f₂ 1 : Qi) : ℂ) * starRingEnd ℂ ((f₁ 1 : Qi) : ℂ) := by
          have := hM₂ (f₁ 1) 1; simp only [mul_one] at this
          rw [this, mul_comm]; rfl
        calc qUnitComplex ((f₂ (f₁ 1) : Qi) : ℂ) ha₁₂ * (-jQuatUnit)
            = qUnitComplex (((f₂ 1 : Qi) : ℂ) * starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) (by rw [← hcomp]; exact ha₁₂) * (-jQuatUnit) :=
                congrArg (· * (-jQuatUnit)) (qUnitComplex_eq ha₁₂ (by rw [← hcomp]; exact ha₁₂) hcomp)
          _ = qUnitComplex ((f₂ 1 : Qi) : ℂ) ha₂ * qUnitComplex (starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) hbar * (-jQuatUnit) := by
                rw [← hqmul _ _ ha₂ hbar]
          _ = qUnitComplex ((f₂ 1 : Qi) : ℂ) ha₂ * (-jQuatUnit) * qUnitComplex ((f₁ 1 : Qi) : ℂ) ha₁ := by
                rw [mul_assoc, ← hneg', ← mul_assoc]
      · have hcomp : ((f₂ (f₁ 1) : Qi) : ℂ) = ((f₂ 1 : Qi) : ℂ) * starRingEnd ℂ ((f₁ 1 : Qi) : ℂ) := by
          have := hM₂ (f₁ 1) 1; simp only [mul_one] at this
          rw [this, mul_comm]; rfl
        calc qUnitComplex ((f₂ (f₁ 1) : Qi) : ℂ) ha₁₂
            = qUnitComplex (((f₂ 1 : Qi) : ℂ) * starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) (by rw [← hcomp]; exact ha₁₂) :=
                qUnitComplex_eq ha₁₂ (by rw [← hcomp]; exact ha₁₂) hcomp
          _ = qUnitComplex ((f₂ 1 : Qi) : ℂ) ha₂ * qUnitComplex (starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) hbar :=
                (hqmul _ _ ha₂ hbar _).symm
          _ = qUnitComplex ((f₂ 1 : Qi) : ℂ) ha₂ * (qUnitComplex (starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) hbar * (jQuatUnit * (-jQuatUnit))) := by
                rw [hj_mul_negj, mul_one]
          _ = (qUnitComplex ((f₂ 1 : Qi) : ℂ) ha₂ * jQuatUnit) * (qUnitComplex ((f₁ 1 : Qi) : ℂ) ha₁ * (-jQuatUnit)) := by
                rw [← mul_assoc (qUnitComplex (starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) hbar), ← hju ((f₁ 1 : Qi) : ℂ) ha₁ hbar]; group
      · have hcomp : ((f₂ (f₁ 1) : Qi) : ℂ) = ((f₂ 1 : Qi) : ℂ) * ((f₁ 1 : Qi) : ℂ) := by
          have := hM₂ (f₁ 1) 1; simp only [mul_one] at this
          rw [this, mul_comm]; rfl
        calc qUnitComplex ((f₂ (f₁ 1) : Qi) : ℂ) ha₁₂ * (-jQuatUnit)
            = qUnitComplex (((f₂ 1 : Qi) : ℂ) * ((f₁ 1 : Qi) : ℂ)) (by rw [← hcomp]; exact ha₁₂) * (-jQuatUnit) :=
                congrArg (· * (-jQuatUnit)) (qUnitComplex_eq ha₁₂ (by rw [← hcomp]; exact ha₁₂) hcomp)
          _ = qUnitComplex ((f₂ 1 : Qi) : ℂ) ha₂ * (qUnitComplex ((f₁ 1 : Qi) : ℂ) ha₁ * (-jQuatUnit)) := by
                rw [← hqmul _ _ ha₂ ha₁, mul_assoc]
      · have hcomp : ((f₂ (f₁ 1) : Qi) : ℂ) = ((f₂ 1 : Qi) : ℂ) * ((f₁ 1 : Qi) : ℂ) := by
          have := hM₂ (f₁ 1) 1; simp only [mul_one] at this
          rw [this, mul_comm]; rfl
        calc qUnitComplex ((f₂ (f₁ 1) : Qi) : ℂ) ha₁₂ * jQuatUnit
            = qUnitComplex (((f₂ 1 : Qi) : ℂ) * ((f₁ 1 : Qi) : ℂ)) (by rw [← hcomp]; exact ha₁₂) * jQuatUnit :=
                congrArg (· * jQuatUnit) (qUnitComplex_eq ha₁₂ (by rw [← hcomp]; exact ha₁₂) hcomp)
          _ = qUnitComplex ((f₂ 1 : Qi) : ℂ) ha₂ * (qUnitComplex ((f₁ 1 : Qi) : ℂ) ha₁ * jQuatUnit) := by
                rw [← hqmul _ _ ha₂ ha₁, mul_assoc]
      · have hcomp : ((f₂ (f₁ 1) : Qi) : ℂ) = ((f₂ 1 : Qi) : ℂ) * starRingEnd ℂ ((f₁ 1 : Qi) : ℂ) := by
          have := hM₂ (f₁ 1) 1; simp only [mul_one] at this
          rw [this, mul_comm]; rfl
        calc qUnitComplex ((f₂ (f₁ 1) : Qi) : ℂ) ha₁₂
            = qUnitComplex (((f₂ 1 : Qi) : ℂ) * starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) (by rw [← hcomp]; exact ha₁₂) :=
                qUnitComplex_eq ha₁₂ (by rw [← hcomp]; exact ha₁₂) hcomp
          _ = qUnitComplex ((f₂ 1 : Qi) : ℂ) ha₂ * qUnitComplex (starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) hbar :=
                (hqmul _ _ ha₂ hbar _).symm
          _ = qUnitComplex ((f₂ 1 : Qi) : ℂ) ha₂ * (qUnitComplex (starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) hbar * ((-jQuatUnit) * jQuatUnit)) := by
                rw [hnegj_mul_j, mul_one]
          _ = (qUnitComplex ((f₂ 1 : Qi) : ℂ) ha₂ * (-jQuatUnit)) * (qUnitComplex ((f₁ 1 : Qi) : ℂ) ha₁ * jQuatUnit) := by
                rw [← mul_assoc (qUnitComplex (starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) hbar), ← hneg']; group
      · have hcomp : ((f₂ (f₁ 1) : Qi) : ℂ) = ((f₂ 1 : Qi) : ℂ) * starRingEnd ℂ ((f₁ 1 : Qi) : ℂ) := by
          have := hM₂ (f₁ 1) 1; simp only [mul_one] at this
          rw [this, mul_comm]; rfl
        calc qUnitComplex ((f₂ (f₁ 1) : Qi) : ℂ) ha₁₂ * jQuatUnit
            = qUnitComplex (((f₂ 1 : Qi) : ℂ) * starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) (by rw [← hcomp]; exact ha₁₂) * jQuatUnit :=
                congrArg (· * jQuatUnit) (qUnitComplex_eq ha₁₂ (by rw [← hcomp]; exact ha₁₂) hcomp)
          _ = qUnitComplex ((f₂ 1 : Qi) : ℂ) ha₂ * qUnitComplex (starRingEnd ℂ ((f₁ 1 : Qi) : ℂ)) hbar * jQuatUnit := by
                rw [← hqmul _ _ ha₂ hbar]
          _ = qUnitComplex ((f₂ 1 : Qi) : ℂ) ha₂ * jQuatUnit * qUnitComplex ((f₁ 1 : Qi) : ℂ) ha₁ := by
                rw [mul_assoc, ← hju ((f₁ 1 : Qi) : ℂ) ha₁ hbar, ← mul_assoc]
      · have hcomp : ((f₂ (f₁ 1) : Qi) : ℂ) = ((f₂ 1 : Qi) : ℂ) * ((f₁ 1 : Qi) : ℂ) := by
          have := hM₂ (f₁ 1) 1; simp only [mul_one] at this
          rw [this, mul_comm]; rfl
        exact (qUnitComplex_eq ha₁₂ (by rw [← hcomp]; exact ha₁₂) hcomp).trans (hqmul _ _ ha₂ ha₁ _).symm
    q₁_raw := fun _ => 1
    q₂_raw := fun _ => -1
    i_c := fun _ => ⟨0, 1, 0, 0⟩
    hb_intertwine := fun _ _ _ _ _ => by
      dsimp only [b_frame_fn]
      simp only [Units.val_mul, qUnitComplex, jQuatUnit]
      ext <;> simp
    hnat_raw := fun _ _ _ _ => by
      dsimp only [b_frame_fn]
      apply Units.ext; ext <;> simp [qUnitComplex, jQuatUnit, conjQi]
    hc_transport := fun _ => by simp
    hframe_id_lo := fun _ _ _ => by
      dsimp only [b_frame_fn, c_U]
      apply Units.ext; ext <;> simp [qUnitComplex, jQuatUnit, conjQi]
    hframe_id_hi := fun _ _ _ => by
      dsimp only [b_frame_fn, c_U]
      apply Units.ext; ext <;> simp [qUnitComplex, jQuatUnit, conjQi]
    hcoord_c_norm := fun _ => by simp [c_U, jQuatUnit, Quaternion.normSq_def']
    Gal_NB := ⊥
    π_gal := 1
    hπ_gal_surj := fun _ => ⟨1, rfl⟩
    hlabel_surj := fun g hg => ⟨1, (Subgroup.mem_bot.mp hg).symm⟩
    hJ_full_ordered := fun u hu => by
      have hu1 : (u : BlockPermGrp permSwapBool).fin = 1 := Subgroup.mem_bot.mp hu
      refine ⟨by change (permSwapBool (u : BlockPermGrp permSwapBool).fin) false = false; simp [hu1],
        fun _ => rfl, fun k => ?_⟩
      rcases u.2 with ⟨_, z, hz⟩ | ⟨hσ, _⟩
      · refine ⟨z, ?_⟩
        change (((u : BlockPermGrp permSwapBool).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) = _
        rw [hz k]; rfl
      · exfalso; exact hσ_ne1 (hσ.symm.trans hu1)
  }⟩

/-! ### Witness 2: `OutsideSec4BlockData` on `U = Q_8` Acting Faithfully on `ℍ ≅ ℝ^4` -/

private noncomputable def rhoQ8 : QuaternionGroup 2 →* (Quaternion ℝ)ˣ where
  toFun := fun
    | QuaternionGroup.a k => iQuatUnit ^ k.val
    | QuaternionGroup.xa k => jQuatUnit * iQuatUnit ^ k.val
  map_one' := by change iQuatUnit ^ (0 : ZMod 4).val = 1; simp
  map_mul' := fun x y => by
    have hi4 : iQuatUnit ^ 4 = 1 := by apply Units.ext; ext <;> simp [iQuatUnit, pow_succ]
    have hj2 : jQuatUnit * jQuatUnit = iQuatUnit ^ 2 := by apply Units.ext; ext <;> simp [iQuatUnit, jQuatUnit, sq]
    have hij : iQuatUnit * jQuatUnit = jQuatUnit * iQuatUnit ^ 3 := by
      apply Units.ext; ext <;> simp [iQuatUnit, jQuatUnit, pow_succ]
    have hipow_j : ∀ m : ℕ, iQuatUnit ^ m * jQuatUnit = jQuatUnit * iQuatUnit ^ (3 * m) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        calc iQuatUnit ^ (m + 1) * jQuatUnit
            = iQuatUnit ^ m * (iQuatUnit * jQuatUnit) := by rw [pow_succ]; group
          _ = iQuatUnit ^ m * jQuatUnit * iQuatUnit ^ 3 := by rw [hij]; group
          _ = jQuatUnit * iQuatUnit ^ (3 * m) * iQuatUnit ^ 3 := by rw [ih]
          _ = jQuatUnit * iQuatUnit ^ (3 * (m + 1)) := by
                rw [mul_assoc, ← pow_add, show 3 * m + 3 = 3 * (m + 1) by omega]
    have hpow_mod : ∀ m : ℕ, iQuatUnit ^ m = iQuatUnit ^ (m % 4) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, hi4, one_pow, one_mul]
    cases x with
    | a k =>
      cases y with
      | a l =>
        change iQuatUnit ^ (k + l).val = iQuatUnit ^ k.val * iQuatUnit ^ l.val
        rw [← pow_add, ZMod.val_add, hpow_mod (k.val + l.val)]
      | xa l =>
        change jQuatUnit * iQuatUnit ^ (l - k).val = iQuatUnit ^ k.val * (jQuatUnit * iQuatUnit ^ l.val)
        rw [← mul_assoc, hipow_j, mul_assoc, ← pow_add, hpow_mod (3 * k.val + l.val)]
        congr 2; fin_cases k <;> fin_cases l <;> decide
    | xa k =>
      cases y with
      | a l =>
        change jQuatUnit * iQuatUnit ^ (k + l).val = jQuatUnit * iQuatUnit ^ k.val * iQuatUnit ^ l.val
        rw [mul_assoc, ← pow_add, ZMod.val_add, hpow_mod (k.val + l.val)]
      | xa l =>
        change iQuatUnit ^ ((2 : ZMod 4) + l - k).val =
          (jQuatUnit * iQuatUnit ^ k.val) * (jQuatUnit * iQuatUnit ^ l.val)
        calc iQuatUnit ^ ((2 : ZMod 4) + l - k).val
            = iQuatUnit ^ ((2 + 3 * k.val + l.val) % 4) := by
                congr 1; fin_cases k <;> fin_cases l <;> decide
          _ = iQuatUnit ^ (2 + 3 * k.val + l.val) := (hpow_mod _).symm
          _ = iQuatUnit ^ 2 * iQuatUnit ^ (3 * k.val) * iQuatUnit ^ l.val := by rw [pow_add, pow_add]
          _ = jQuatUnit * (jQuatUnit * iQuatUnit ^ (3 * k.val)) * iQuatUnit ^ l.val := by rw [← hj2]; group
          _ = (jQuatUnit * iQuatUnit ^ k.val) * (jQuatUnit * iQuatUnit ^ l.val) := by rw [← hipow_j]; group

private def toQuat4 (v : Fin 4 → ℝ) : Quaternion ℝ := ⟨v 0, v 1, v 2, v 3⟩
private def ofQuat4 (q : Quaternion ℝ) : Fin 4 → ℝ := ![q.re, q.imI, q.imJ, q.imK]

private lemma dot_toQuat4 (v w : Fin 4 → ℝ) :
    dotProduct v w = (toQuat4 v * star (toQuat4 w)).re := by
  simp [dotProduct, Fin.sum_univ_four, toQuat4]

private lemma toQuat4_ofQuat4 (q : Quaternion ℝ) : toQuat4 (ofQuat4 q) = q := by ext <;> rfl

private noncomputable def rightMulMat4 (q : Quaternion ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ofQuat4 (toQuat4 (Pi.single j 1) * q) i

private lemma rightMulMat4_mulVec (q : Quaternion ℝ) (v : Fin 4 → ℝ) :
    (rightMulMat4 q).mulVec v = ofQuat4 (toQuat4 v * q) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, rightMulMat4, ofQuat4, toQuat4, Fin.sum_univ_four] <;> ring

private lemma rhoQ8_star (u : QuaternionGroup 2) :
    star ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ) = ((rhoQ8 u⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ) := by
  have hnorm : ∀ x : QuaternionGroup 2,
      ((rhoQ8 x : (Quaternion ℝ)ˣ) : Quaternion ℝ) * star ((rhoQ8 x : (Quaternion ℝ)ˣ) : Quaternion ℝ) = 1 := by
    intro x
    have hi : ((iQuatUnit : (Quaternion ℝ)ˣ) : Quaternion ℝ) * star ((iQuatUnit : (Quaternion ℝ)ˣ) : Quaternion ℝ) = 1 := by
      ext <;> simp [iQuatUnit]
    have hj : ((jQuatUnit : (Quaternion ℝ)ˣ) : Quaternion ℝ) * star ((jQuatUnit : (Quaternion ℝ)ˣ) : Quaternion ℝ) = 1 := by
      ext <;> simp [jQuatUnit]
    have hipow : ∀ m : ℕ, (((iQuatUnit ^ m : (Quaternion ℝ)ˣ) : Quaternion ℝ)) *
        star (((iQuatUnit ^ m : (Quaternion ℝ)ˣ) : Quaternion ℝ)) = 1 := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Units.val_mul, star_mul, mul_assoc, ← mul_assoc _ _ (star _), hi, one_mul, ih]
    cases x with
    | a k => exact hipow k.val
    | xa k =>
      change (((jQuatUnit * iQuatUnit ^ k.val : (Quaternion ℝ)ˣ) : Quaternion ℝ)) *
        star (((jQuatUnit * iQuatUnit ^ k.val : (Quaternion ℝ)ˣ) : Quaternion ℝ)) = 1
      rw [Units.val_mul, star_mul, mul_assoc, ← mul_assoc _ _ (star _), hipow k.val, one_mul, hj]
  have h1 : ((rhoQ8 u⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ) * ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ) = 1 := by
    rw [map_inv]; exact Units.inv_mul (rhoQ8 u)
  calc star ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ)
      = 1 * star ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ) := (one_mul _).symm
    _ = ((rhoQ8 u⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ) *
          (((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ) * star ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ)) := by
          rw [← mul_assoc, h1]
    _ = ((rhoQ8 u⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ) := by rw [hnorm u, mul_one]

private def tauQ8 : QuaternionGroup 2 → ℝ
  | QuaternionGroup.a k => if k.val = 0 then 1 else if k.val = 2 then -1 else 0
  | QuaternionGroup.xa _ => 0

private lemma zmod4_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  decide +revert

private lemma rhoQ8_a_0 : ((rhoQ8 (QuaternionGroup.a 0) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = 1 := by
  have h0 : (0 : ZMod 4).val = 0 := rfl
  change (((iQuatUnit ^ (0 : ZMod 4).val : (Quaternion ℝ)ˣ) : Quaternion ℝ)) = 1
  rw [h0]; simp
private lemma rhoQ8_a_1 : ((rhoQ8 (QuaternionGroup.a 1) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = ⟨0, 1, 0, 0⟩ := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  change (((iQuatUnit ^ (1 : ZMod 4).val : (Quaternion ℝ)ˣ) : Quaternion ℝ)) = ⟨0, 1, 0, 0⟩
  rw [h1]; ext <;> simp [iQuatUnit]
private lemma rhoQ8_a_2 : ((rhoQ8 (QuaternionGroup.a 2) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = -1 := by
  have h2 : (2 : ZMod 4).val = 2 := rfl
  change (((iQuatUnit ^ (2 : ZMod 4).val : (Quaternion ℝ)ˣ) : Quaternion ℝ)) = -1
  rw [h2]; ext <;> simp [iQuatUnit, pow_succ]
private lemma rhoQ8_a_3 : ((rhoQ8 (QuaternionGroup.a 3) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = ⟨0, -1, 0, 0⟩ := by
  have h3 : (3 : ZMod 4).val = 3 := rfl
  change (((iQuatUnit ^ (3 : ZMod 4).val : (Quaternion ℝ)ˣ) : Quaternion ℝ)) = ⟨0, -1, 0, 0⟩
  rw [h3]; ext <;> simp [iQuatUnit, pow_succ]
private lemma rhoQ8_xa_0 : ((rhoQ8 (QuaternionGroup.xa 0) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = ⟨0, 0, 1, 0⟩ := by
  have h0 : (0 : ZMod 4).val = 0 := rfl
  change (((jQuatUnit * iQuatUnit ^ (0 : ZMod 4).val : (Quaternion ℝ)ˣ) : Quaternion ℝ)) = ⟨0, 0, 1, 0⟩
  rw [h0]; ext <;> simp [jQuatUnit]
private lemma rhoQ8_xa_1 : ((rhoQ8 (QuaternionGroup.xa 1) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = ⟨0, 0, 0, -1⟩ := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  change (((jQuatUnit * iQuatUnit ^ (1 : ZMod 4).val : (Quaternion ℝ)ˣ) : Quaternion ℝ)) = ⟨0, 0, 0, -1⟩
  rw [h1]; ext <;> simp [iQuatUnit, jQuatUnit]
private lemma rhoQ8_xa_2 : ((rhoQ8 (QuaternionGroup.xa 2) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = ⟨0, 0, -1, 0⟩ := by
  have h2 : (2 : ZMod 4).val = 2 := rfl
  change (((jQuatUnit * iQuatUnit ^ (2 : ZMod 4).val : (Quaternion ℝ)ˣ) : Quaternion ℝ)) = ⟨0, 0, -1, 0⟩
  rw [h2]; ext <;> simp [iQuatUnit, jQuatUnit, pow_succ]
private lemma rhoQ8_xa_3 : ((rhoQ8 (QuaternionGroup.xa 3) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = ⟨0, 0, 0, 1⟩ := by
  have h3 : (3 : ZMod 4).val = 3 := rfl
  change (((jQuatUnit * iQuatUnit ^ (3 : ZMod 4).val : (Quaternion ℝ)ˣ) : Quaternion ℝ)) = ⟨0, 0, 0, 1⟩
  rw [h3]; ext <;> simp [iQuatUnit, jQuatUnit, pow_succ]

private def q8FinEquiv : Fin 8 ≃ QuaternionGroup 2 where
  toFun := ![QuaternionGroup.a 0, QuaternionGroup.a 1, QuaternionGroup.a 2, QuaternionGroup.a 3,
             QuaternionGroup.xa 0, QuaternionGroup.xa 1, QuaternionGroup.xa 2, QuaternionGroup.xa 3]
  invFun := fun
    | QuaternionGroup.a k => ⟨k.val, by have := k.val_lt; omega⟩
    | QuaternionGroup.xa k => ⟨4 + k.val, by have := k.val_lt; omega⟩
  left_inv := by decide
  right_inv := by decide

private lemma q8_univ_sum {M : Type*} [AddCommMonoid M] (f : QuaternionGroup 2 → M) :
    ∑ u : QuaternionGroup 2, f u =
      f (QuaternionGroup.a 0) + f (QuaternionGroup.a 1) + f (QuaternionGroup.a 2) + f (QuaternionGroup.a 3) +
      f (QuaternionGroup.xa 0) + f (QuaternionGroup.xa 1) + f (QuaternionGroup.xa 2) + f (QuaternionGroup.xa 3) := by
  rw [← Fintype.sum_equiv q8FinEquiv (fun i => f (q8FinEquiv i)) f (fun _ => rfl)]
  simp [Fin.sum_univ_eight, q8FinEquiv]

private lemma tauQ8_one : tauQ8 1 = 1 := rfl
private lemma tauQ8_a0 : tauQ8 (QuaternionGroup.a 0) = 1 := rfl
private lemma tauQ8_a1 : tauQ8 (QuaternionGroup.a 1) = 0 := rfl
private lemma tauQ8_a2 : tauQ8 (QuaternionGroup.a 2) = -1 := rfl
private lemma tauQ8_a3 : tauQ8 (QuaternionGroup.a 3) = 0 := rfl
private lemma tauQ8_xa (k : ZMod 4) : tauQ8 (QuaternionGroup.xa k) = 0 := rfl

private lemma tauQ8_mul_a2 (u : QuaternionGroup 2) :
    tauQ8 ((QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2)⁻¹ * u) = -tauQ8 u := by
  have ha2inv : (QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2)⁻¹ = QuaternionGroup.a 2 := rfl
  rw [ha2inv]
  cases u with
  | a k =>
    rcases zmod4_cases k with rfl | rfl | rfl | rfl
    · change tauQ8 (QuaternionGroup.a 2) = -tauQ8 (QuaternionGroup.a 0); simp [tauQ8_one, tauQ8_a2]
    · change tauQ8 (QuaternionGroup.a 3) = -tauQ8 (QuaternionGroup.a 1); simp [tauQ8_a1, tauQ8_a3]
    · change tauQ8 (QuaternionGroup.a 0) = -tauQ8 (QuaternionGroup.a 2); simp [tauQ8_one, tauQ8_a2]
    · change tauQ8 (QuaternionGroup.a 1) = -tauQ8 (QuaternionGroup.a 3); simp [tauQ8_a1, tauQ8_a3]
  | xa k =>
    rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
      (change tauQ8 (QuaternionGroup.xa _) = -tauQ8 (QuaternionGroup.xa _); simp [tauQ8_xa])

private def T_Q8 : Subgroup (QuaternionGroup 2) where
  carrier := {x | ∃ m : ZMod 4, x = QuaternionGroup.a m}
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩; exact ⟨m + n, rfl⟩
  inv_mem' := by rintro _ ⟨m, rfl⟩; exact ⟨-m, rfl⟩

private lemma hT_Q8_mem_a (k : ZMod 4) : QuaternionGroup.a k ∈ T_Q8 := ⟨k, rfl⟩

private lemma hT_Q8_not_xa (k : ZMod 4) : QuaternionGroup.xa k ∉ T_Q8 := by
  rintro ⟨m, hm⟩; cases hm

private lemma hT_Q8_norm : T_Q8.Normal := by
  refine ⟨fun n hn g => ?_⟩
  cases n with
  | a k =>
    cases g with
    | a l => exact hT_Q8_mem_a _
    | xa l =>
      have : QuaternionGroup.xa l * QuaternionGroup.a k * (QuaternionGroup.xa l)⁻¹ = QuaternionGroup.a (-k) := by
        fin_cases l <;> fin_cases k <;> decide
      rw [this]; exact hT_Q8_mem_a _
  | xa k => exact absurd hn (hT_Q8_not_xa k)

private lemma hT_Q8_index : T_Q8.index = 2 := by
  have hmul := Subgroup.card_mul_index T_Q8
  have hTcard : Nat.card T_Q8 = 4 := by
    rw [Nat.card_eq_fintype_card]
    let e : ZMod 4 ≃ T_Q8 :=
      { toFun := fun k => ⟨QuaternionGroup.a k, hT_Q8_mem_a k⟩
        invFun := fun t => match ht : t.1 with
          | QuaternionGroup.a k => k
          | QuaternionGroup.xa k => absurd (ht ▸ t.2) (hT_Q8_not_xa k)
        left_inv := fun k => rfl
        right_inv := fun t => by
          rcases t with ⟨x, hx⟩
          cases x with
          | a k => rfl
          | xa k => exact absurd hx (hT_Q8_not_xa k) }
    rw [← Fintype.card_congr e]; rfl
  have hUcard : Nat.card (QuaternionGroup 2) = 8 := by rw [Nat.card_eq_fintype_card]; rfl
  rw [hTcard, hUcard] at hmul; omega

private lemma hM_add_inv_Q8 (u : QuaternionGroup 2) :
    rightMulMat4 ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ) +
    rightMulMat4 ((rhoQ8 u⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
      (2 * tauQ8 u) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hq_sum : ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ) +
      ((rhoQ8 u⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
      ⟨2 * tauQ8 u, 0, 0, 0⟩ := by
    cases u with
    | a k =>
      rcases zmod4_cases k with rfl | rfl | rfl | rfl
      · change ((rhoQ8 (QuaternionGroup.a 0) : (Quaternion ℝ)ˣ) : Quaternion ℝ) +
          ((rhoQ8 (QuaternionGroup.a 0) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = _
        rw [rhoQ8_a_0, tauQ8_a0]; ext <;> (simp; try norm_num)
      · change ((rhoQ8 (QuaternionGroup.a 1) : (Quaternion ℝ)ˣ) : Quaternion ℝ) +
          ((rhoQ8 (QuaternionGroup.a 3) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = _
        rw [rhoQ8_a_1, rhoQ8_a_3, tauQ8_a1]; ext <;> simp
      · change ((rhoQ8 (QuaternionGroup.a 2) : (Quaternion ℝ)ˣ) : Quaternion ℝ) +
          ((rhoQ8 (QuaternionGroup.a 2) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = _
        rw [rhoQ8_a_2, tauQ8_a2]; ext <;> (simp; try norm_num)
      · change ((rhoQ8 (QuaternionGroup.a 3) : (Quaternion ℝ)ˣ) : Quaternion ℝ) +
          ((rhoQ8 (QuaternionGroup.a 1) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = _
        rw [rhoQ8_a_3, rhoQ8_a_1, tauQ8_a3]; ext <;> simp
    | xa k =>
      rcases zmod4_cases k with rfl | rfl | rfl | rfl
      · change ((rhoQ8 (QuaternionGroup.xa 0) : (Quaternion ℝ)ˣ) : Quaternion ℝ) +
          ((rhoQ8 (QuaternionGroup.xa 2) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = _
        rw [rhoQ8_xa_0, rhoQ8_xa_2, tauQ8_xa]; ext <;> norm_num
      · change ((rhoQ8 (QuaternionGroup.xa 1) : (Quaternion ℝ)ˣ) : Quaternion ℝ) +
          ((rhoQ8 (QuaternionGroup.xa 3) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = _
        rw [rhoQ8_xa_1, rhoQ8_xa_3, tauQ8_xa]; ext <;> norm_num
      · change ((rhoQ8 (QuaternionGroup.xa 2) : (Quaternion ℝ)ˣ) : Quaternion ℝ) +
          ((rhoQ8 (QuaternionGroup.xa 0) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = _
        rw [rhoQ8_xa_2, rhoQ8_xa_0, tauQ8_xa]; ext <;> norm_num
      · change ((rhoQ8 (QuaternionGroup.xa 3) : (Quaternion ℝ)ˣ) : Quaternion ℝ) +
          ((rhoQ8 (QuaternionGroup.xa 1) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = _
        rw [rhoQ8_xa_3, rhoQ8_xa_1, tauQ8_xa]; ext <;> norm_num
  ext i j
  change ofQuat4 (toQuat4 (Pi.single j 1) * ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ)) i +
    ofQuat4 (toQuat4 (Pi.single j 1) * ((rhoQ8 u⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ)) i = _
  have hadd : ofQuat4 (toQuat4 (Pi.single j 1) * ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ)) i +
      ofQuat4 (toQuat4 (Pi.single j 1) * ((rhoQ8 u⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ)) i =
      ofQuat4 (toQuat4 (Pi.single j 1) * (((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ) +
        ((rhoQ8 u⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ))) i := by
    rw [mul_add]; fin_cases i <;> rfl
  rw [hadd, hq_sum]
  fin_cases i <;> fin_cases j <;> simp [ofQuat4, toQuat4]

private lemma hτ_conj_Q8 (g a : QuaternionGroup 2) : tauQ8 (g * a * g⁻¹) = tauQ8 a := by
  cases g with
  | a k => cases a with | a l => fin_cases k <;> fin_cases l <;> rfl | xa l => fin_cases k <;> fin_cases l <;> rfl
  | xa k => cases a with | a l => fin_cases k <;> fin_cases l <;> rfl | xa l => fin_cases k <;> fin_cases l <;> rfl

private lemma hq_univ_Q8 :
    ∀ [Fintype (QuaternionGroup 2 ⧸ T_Q8)],
    (Finset.univ : Finset (QuaternionGroup 2 ⧸ T_Q8)) =
      {QuotientGroup.mk (1 : QuaternionGroup 2), QuotientGroup.mk (QuaternionGroup.xa 0)} := by
  intro _
  ext q
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  induction q using QuotientGroup.induction_on with | H x =>
  cases x with
  | a k =>
    left
    apply QuotientGroup.eq.mpr
    rw [mul_one]; exact T_Q8.inv_mem (hT_Q8_mem_a k)
  | xa k =>
    right
    apply QuotientGroup.eq.mpr
    have hmul : (QuaternionGroup.xa k)⁻¹ * QuaternionGroup.xa 0 = QuaternionGroup.a (-k) := by
      rcases zmod4_cases k with rfl | rfl | rfl | rfl <;> decide
    rw [hmul]; exact hT_Q8_mem_a (-k)

private lemma hq_ne_Q8 :
    (QuotientGroup.mk (1 : QuaternionGroup 2) : QuaternionGroup 2 ⧸ T_Q8) ≠
      QuotientGroup.mk (QuaternionGroup.xa 0) := by
  intro h
  have hmem : (1 : QuaternionGroup 2)⁻¹ * QuaternionGroup.xa 0 ∈ T_Q8 := QuotientGroup.eq.mp h
  rw [inv_one, one_mul] at hmem
  exact hT_Q8_not_xa 0 hmem

/-- **Kernel-Checked Consistency Witness 2 (`witness_4eB`):**
Actual quaternion group `U = QuaternionGroup 2` (`Q_8`) acting faithfully on `ℍ ≅ ℝ^4`, verifying
Grönwall volume propagation, two-placement `Q = I`, two-sided parallelogram tests FOR ALL `a : Q_8`,
and Wedderburn simple-algebra trace uniqueness! -/
theorem witness_4eB :
    ∃ (T : Subgroup (QuaternionGroup 2)) (_ : T.Normal) (lam : T →* ℂˣ)
      (t_T : T) (c_U : QuaternionGroup 2),
      Nonempty (OutsideSec4BlockData T lam t_T c_U T.subtype t_T (fun _ : Unit => 1)) := by
  let U := QuaternionGroup 2
  let T : Subgroup U := T_Q8
  have hT_mem_a : ∀ k : ZMod 4, QuaternionGroup.a k ∈ T := hT_Q8_mem_a
  have hT_not_xa : ∀ k : ZMod 4, QuaternionGroup.xa k ∉ T := hT_Q8_not_xa
  have hT_norm : T.Normal := hT_Q8_norm
  let lam : T →* ℂˣ :=
    { toFun := fun t =>
        let q := ((rhoQ8 t.1 : (Quaternion ℝ)ˣ) : Quaternion ℝ)
        Units.mk0 (⟨q.re, q.imI⟩ : ℂ) (by
          cases ht : t.1 with
          | a k =>
            have : q = ((rhoQ8 (QuaternionGroup.a k) : (Quaternion ℝ)ˣ) : Quaternion ℝ) := by simp [q, ht]
            rw [this]
            rcases zmod4_cases k with rfl | rfl | rfl | rfl
            · rw [rhoQ8_a_0]; simp [Complex.ext_iff]
            · rw [rhoQ8_a_1]; simp [Complex.ext_iff]
            · rw [rhoQ8_a_2]; simp [Complex.ext_iff]
            · rw [rhoQ8_a_3]; simp [Complex.ext_iff]
          | xa k => exact absurd (ht ▸ t.2) (hT_not_xa k))
      map_one' := by
        apply Units.ext
        change (⟨(((rhoQ8 (QuaternionGroup.a 0) : (Quaternion ℝ)ˣ) : Quaternion ℝ)).re,
                 (((rhoQ8 (QuaternionGroup.a 0) : (Quaternion ℝ)ˣ) : Quaternion ℝ)).imI⟩ : ℂ) = 1
        rw [rhoQ8_a_0]; apply Complex.ext <;> simp
      map_mul' := fun x y => by
        rcases x with ⟨x, hx⟩
        rcases y with ⟨y, hy⟩
        apply Units.ext
        cases x with
        | xa k => exact absurd hx (hT_not_xa k)
        | a k =>
          cases y with
          | xa l => exact absurd hy (hT_not_xa l)
          | a l =>
            have hxy : ((⟨QuaternionGroup.a k, hx⟩ * ⟨QuaternionGroup.a l, hy⟩ : T) : U) =
                QuaternionGroup.a (k + l) := rfl
            change (⟨(((rhoQ8 ((⟨QuaternionGroup.a k, hx⟩ * ⟨QuaternionGroup.a l, hy⟩ : T) : U) : (Quaternion ℝ)ˣ) : Quaternion ℝ)).re,
                     (((rhoQ8 ((⟨QuaternionGroup.a k, hx⟩ * ⟨QuaternionGroup.a l, hy⟩ : T) : U) : (Quaternion ℝ)ˣ) : Quaternion ℝ)).imI⟩ : ℂ) =
                   ⟨(((rhoQ8 (QuaternionGroup.a k) : (Quaternion ℝ)ˣ) : Quaternion ℝ)).re,
                    (((rhoQ8 (QuaternionGroup.a k) : (Quaternion ℝ)ˣ) : Quaternion ℝ)).imI⟩ *
                   ⟨(((rhoQ8 (QuaternionGroup.a l) : (Quaternion ℝ)ˣ) : Quaternion ℝ)).re,
                    (((rhoQ8 (QuaternionGroup.a l) : (Quaternion ℝ)ˣ) : Quaternion ℝ)).imI⟩
            rw [hxy]
            rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
              rcases zmod4_cases l with rfl | rfl | rfl | rfl <;>
              (apply Complex.ext <;>
               simp [rhoQ8_a_1, rhoQ8_a_2, rhoQ8_a_3,
                     show (1 : ZMod 4) + 1 = 2 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl,
                     show (1 : ZMod 4) + 3 = 0 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
                     show (2 : ZMod 4) + 2 = 0 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl,
                     show (3 : ZMod 4) + 1 = 0 from rfl, show (3 : ZMod 4) + 2 = 1 from rfl,
                     show (3 : ZMod 4) + 3 = 2 from rfl]) }
  let t_T : T := ⟨QuaternionGroup.a 1, hT_mem_a 1⟩
  let c_U : U := QuaternionGroup.xa 0
  let M_joint : Unit → U → Unit → U → Matrix (Fin 4) (Fin 4) ℝ :=
    fun _ u _ v => rightMulMat4 ((rhoQ8 (v * u⁻¹) : (Quaternion ℝ)ˣ) : Quaternion ℝ)
  let τ_blk : Unit → U → ℝ := fun _ u => tauQ8 u
  let centIdemp : Unit → U → ℝ := fun _ u => 4 * tauQ8 u
  have hM_dot : ∀ (u v : U) (x y : Fin 4 → ℝ),
      dotProduct x ((M_joint () u () v).mulVec y) =
        ((toQuat4 x * ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ)) *
          star (toQuat4 y * ((rhoQ8 v : (Quaternion ℝ)ˣ) : Quaternion ℝ))).re := by
    intro u v x y
    rw [rightMulMat4_mulVec, dot_toQuat4, toQuat4_ofQuat4, map_mul, Units.val_mul,
      star_mul, star_mul, star_mul, rhoQ8_star, inv_inv, rhoQ8_star]
    congr 1; simp only [mul_assoc]
  have hcardU : (Fintype.card U : ℝ) = 8 := by norm_cast
  have hM_add_inv := hM_add_inv_Q8
  have hτ_conj := hτ_conj_Q8
  have hT_index : T.index = 2 := hT_Q8_index
  refine ⟨T, hT_norm, lam, t_T, c_U, ⟨{
    V_k := fun _ => 0
    V_del := 0
    b_val := 1
    q_dim := 1
    hV_mono := fun _ _ => le_refl _
    hV_del := fun _ _ => by simp
    hb_pos := one_pos
    hq_pos := Nat.one_pos
    V_vol := fun m _ => fallingFact (1 : ℝ) m
    F_vol := fun m _ => fallingFact (1 : ℝ) m
    hV_vol_nn := fun m _ _ => by
      cases m with
      | zero => simp [fallingFact]
      | succ m =>
        cases m with
        | zero => simp [fallingFact]
        | succ m =>
          have : fallingFact (1 : ℝ) (m + 2) = 0 :=
            Finset.prod_eq_zero (i := 1) (Finset.mem_range.mpr (by omega)) (by norm_num)
          rw [this]
    hF_rank1 := fun m => by simp
    hvol_gronwall := fun m => ⟨fun _ => 0, fun _ => 0, 0, rfl, by simp,
      fun _ _ => le_refl _, fun _ _ => hasDerivAt_const _ _, fun _ _ => by simp, by simp⟩
    M_joint := M_joint
    hM_symm := fun _ u _ v => by
      ext i j
      have h1 : dotProduct (Pi.single j 1) ((M_joint () u () v).mulVec (Pi.single i 1)) = M_joint () u () v j i := by
        simp [Matrix.mulVec_single]
      have h2 : dotProduct (Pi.single i 1) ((M_joint () v () u).mulVec (Pi.single j 1)) = M_joint () v () u i j := by
        simp [Matrix.mulVec_single]
      change M_joint () u () v j i = M_joint () v () u i j
      rw [← h1, ← h2, hM_dot, hM_dot]
      have hre_star : ∀ p : Quaternion ℝ, (star p).re = p.re := fun p => by simp
      rw [← hre_star, star_mul, star_star]
    hM_psd := fun f => by
      let S : Quaternion ℝ := ∑ u : U, toQuat4 (f () u) * ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ)
      have heq : jointBlockGramForm M_joint f f = (S * star S).re := by
        unfold jointBlockGramForm
        simp only [Fintype.sum_unique]
        calc ∑ u : U, ∑ v : U, dotProduct (f () u) ((M_joint () u () v).mulVec (f () v))
            = ∑ u : U, ∑ v : U,
                ((toQuat4 (f () u) * ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ)) *
                  star (toQuat4 (f () v) * ((rhoQ8 v : (Quaternion ℝ)ˣ) : Quaternion ℝ))).re :=
                Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hM_dot u v _ _
          _ = (∑ u : U, ∑ v : U,
                (toQuat4 (f () u) * ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ)) *
                  star (toQuat4 (f () v) * ((rhoQ8 v : (Quaternion ℝ)ˣ) : Quaternion ℝ))).re := by
                rw [quat_re_sum]
                refine Finset.sum_congr rfl fun u _ => (quat_re_sum _ _).symm
          _ = (S * star S).re := by
                dsimp only [S]
                rw [star_sum, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      rw [heq]
      have hre : (S * star S).re = S.re ^ 2 + S.imI ^ 2 + S.imJ ^ 2 + S.imK ^ 2 := by
        simp; ring
      rw [hre]; positivity
    hM_trans := fun _ u _ v g => by
      dsimp only [M_joint]; congr 3; group
    hM_one := fun _ => by
      ext i j
      have h1 : dotProduct (Pi.single i 1) ((M_joint () 1 () 1).mulVec (Pi.single j 1)) = M_joint () 1 () 1 i j := by
        simp [Matrix.mulVec_single]
      rw [← h1, hM_dot]
      fin_cases i <;> fin_cases j <;> simp [map_one, toQuat4]
    α_pl := Unit
    Ω_pl := Finset.univ
    p_pl := fun _ => 1
    X_pl := fun _ => 1
    Y_pl := fun _ => 1
    hp_pl_nn := fun _ _ => zero_le_one
    hX_pl_nn := fun _ _ => zero_le_one
    hY_pl_nn := fun _ _ => zero_le_one
    hpl_mean := rfl
    hpl_sq_le := le_refl _
    hpl_cond_mean := by simp
    rep := fun q => q.out
    hrep := fun q => Quotient.out_eq q
    τ_blk := τ_blk
    centIdemp := centIdemp
    hcent_symm := fun _ u => by
      cases u with
      | a k => fin_cases k <;> rfl
      | xa k => fin_cases k <;> rfl
    hcent_conj := fun _ g u => by simp [centIdemp, hτ_conj]
    hcent_idem := fun _ u => by
      rw [hcardU, q8_univ_sum]
      dsimp only [centIdemp]
      have ha0_inv : (QuaternionGroup.a (0 : ZMod 4) : QuaternionGroup 2)⁻¹ * u = u := by
        change (1 : QuaternionGroup 2)⁻¹ * u = u; simp
      simp only [tauQ8_a0, tauQ8_a1, tauQ8_a2, tauQ8_a3, tauQ8_xa, ha0_inv, tauQ8_mul_a2]
      ring
    hcent_orth := fun s t hst => absurd (Subsingleton.elim s t) hst
    hcent_norm := fun _ => by
      rw [hcardU, q8_univ_sum]
      dsimp only [centIdemp, τ_blk]
      simp only [tauQ8_a0, tauQ8_a1, tauQ8_a2, tauQ8_a3, tauQ8_xa]
      norm_num
    hpara_all := fun _ a => by
      have hterm_g : ∀ g : U,
          M_joint () 1 () (g * a * g⁻¹) + M_joint () 1 () (g * a⁻¹ * g⁻¹) =
            (2 * τ_blk () a) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := fun g => by
        have hinv : (g * a * g⁻¹)⁻¹ = g * a⁻¹ * g⁻¹ := by group
        dsimp only [M_joint]
        rw [inv_one, mul_one, mul_one, ← hinv, hM_add_inv, hτ_conj]
      have hMbar : ((2 * (T.index : ℝ))⁻¹) •
          ∑ q : U ⧸ T, (M_joint () 1 () (q.out * a * q.out⁻¹) + M_joint () 1 () (q.out * a⁻¹ * q.out⁻¹)) =
          τ_blk () a • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
        rw [Finset.sum_congr rfl fun q _ => hterm_g q.out, hq_univ_Q8, Finset.sum_pair hq_ne_Q8,
          ← two_smul ℝ, smul_smul, smul_smul, hT_index]
        congr 1; ring
      refine ⟨Unit, Finset.univ, fun _ => 1, 1, 1, 1, fun _ => 1, fun _ => 1,
        by simp, by simp, by simp, by simp, fun _ _ => by simp, fun _ _ => by simp,
        fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp, ?_, ?_⟩
      · intro z₁ z₂
        dsimp only
        rw [hMbar]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul, one_mul,
          Matrix.mul_one, Matrix.transpose_one, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        linarith
      · intro z₁ z₂
        dsimp only
        rw [hMbar]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul, one_mul,
          Matrix.mul_one, Matrix.transpose_one, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        linarith
    T_free := fun u =>
      { toFun := fun f _ v => ofQuat4 (((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ) * toQuat4 (f () v))
        map_add' := fun f g => by
          funext s v; ext i; fin_cases i <;> simp [ofQuat4, toQuat4] <;> ring
        map_smul' := fun r f => by
          funext s v; ext i; fin_cases i <;> simp [ofQuat4, toQuat4] <;> ring }
    hT_free_one := LinearMap.ext fun f => by
      funext s v; ext i
      change ofQuat4 (((rhoQ8 1 : (Quaternion ℝ)ˣ) : Quaternion ℝ) * toQuat4 (f () v)) i = f s v i
      rw [map_one, Units.val_one, one_mul]
      cases s; fin_cases i <;> rfl
    hT_free_mul := fun u v => LinearMap.ext fun f => by
      funext s w; ext i
      change ofQuat4 (((rhoQ8 (u * v) : (Quaternion ℝ)ˣ) : Quaternion ℝ) * toQuat4 (f () w)) i =
        ofQuat4 (((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ) *
          toQuat4 (ofQuat4 (((rhoQ8 v : (Quaternion ℝ)ˣ) : Quaternion ℝ) * toQuat4 (f () w)))) i
      rw [toQuat4_ofQuat4, map_mul, Units.val_mul, mul_assoc]
    hT_free_gram := fun u f g => by
      unfold jointBlockGramForm
      simp only [Fintype.sum_unique]
      refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
      rw [hM_dot, hM_dot]
      change (((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ) * toQuat4 (f () v₁) * ((rhoQ8 v₁ : (Quaternion ℝ)ˣ) : Quaternion ℝ) *
          star (toQuat4 (g () v₂) * ((rhoQ8 v₂ : (Quaternion ℝ)ˣ) : Quaternion ℝ))).re =
        (toQuat4 (f () v₁) * ((rhoQ8 v₁ : (Quaternion ℝ)ˣ) : Quaternion ℝ) *
          star (((rhoQ8 u⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ) * toQuat4 (g () v₂) * ((rhoQ8 v₂ : (Quaternion ℝ)ˣ) : Quaternion ℝ))).re
      have hre_cyc : ∀ p q : Quaternion ℝ, (p * q).re = (q * p).re := fun p q => by simp; ring
      have hstar_uinv : star (((rhoQ8 u⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ)) =
          ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ) := by rw [rhoQ8_star, inv_inv]
      rw [star_mul, star_mul, star_mul, hstar_uinv]
      calc (((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ) * toQuat4 (f () v₁) * ((rhoQ8 v₁ : (Quaternion ℝ)ˣ) : Quaternion ℝ) *
            (star ((rhoQ8 v₂ : (Quaternion ℝ)ˣ) : Quaternion ℝ) * star (toQuat4 (g () v₂)))).re
          = (((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ) * (toQuat4 (f () v₁) * ((rhoQ8 v₁ : (Quaternion ℝ)ˣ) : Quaternion ℝ) *
            (star ((rhoQ8 v₂ : (Quaternion ℝ)ˣ) : Quaternion ℝ) * star (toQuat4 (g () v₂))))).re := by
              congr 1; simp only [mul_assoc]
        _ = (toQuat4 (f () v₁) * ((rhoQ8 v₁ : (Quaternion ℝ)ˣ) : Quaternion ℝ) *
            (star ((rhoQ8 v₂ : (Quaternion ℝ)ˣ) : Quaternion ℝ) * star (toQuat4 (g () v₂))) *
            ((rhoQ8 u : (Quaternion ℝ)ˣ) : Quaternion ℝ)).re := hre_cyc _ _
        _ = _ := by congr 1; simp only [mul_assoc]
    hT_free_commR := fun _ _ _ _ _ => rfl
    hT_free_wt := fun t' f => by
      rcases t' with ⟨x, hx⟩
      funext s v; ext i
      cases s
      cases x with
      | xa k => exact absurd hx (hT_not_xa k)
      | a k =>
        change ofQuat4 (((rhoQ8 (QuaternionGroup.a k) : (Quaternion ℝ)ˣ) : Quaternion ℝ) * toQuat4 (f () v)) i =
          (((rhoQ8 (QuaternionGroup.a k) : (Quaternion ℝ)ˣ) : Quaternion ℝ)).re * f () v i +
          (((rhoQ8 (QuaternionGroup.a k) : (Quaternion ℝ)ˣ) : Quaternion ℝ)).imI *
            ofQuat4 (((rhoQ8 (QuaternionGroup.a 1) : (Quaternion ℝ)ˣ) : Quaternion ℝ) * toQuat4 (f () v)) i
        rcases zmod4_cases k with rfl | rfl | rfl | rfl <;> fin_cases i <;>
          simp [rhoQ8_a_1, rhoQ8_a_2, rhoQ8_a_3, ofQuat4, toQuat4]
    hI_sq_gram := fun f g => by
      unfold jointBlockGramForm
      simp only [Fintype.sum_unique]
      have ha2_eq : T.subtype t_T * T.subtype t_T = QuaternionGroup.a 2 := rfl
      rw [ha2_eq]
      have hreidx : ∀ v₂ : U,
          ∑ v₁ : U, dotProduct (f () (v₁ * QuaternionGroup.a 2)) ((M_joint () v₁ () v₂).mulVec (g () v₂)) =
          ∑ v₁ : U, dotProduct (f () v₁) ((M_joint () (v₁ * QuaternionGroup.a 2) () v₂).mulVec (g () v₂)) := by
        intro v₂
        refine (Fintype.sum_equiv (Equiv.mulRight (QuaternionGroup.a (2 : ZMod 4))) _ _ fun v₁ => ?_).symm
        have ha2_sq : (QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2) * QuaternionGroup.a 2 = 1 := rfl
        change _ = dotProduct (f () ((v₁ * QuaternionGroup.a 2) * QuaternionGroup.a 2))
          ((M_joint () (v₁ * QuaternionGroup.a 2) () v₂).mulVec (g () v₂))
        rw [mul_assoc, ha2_sq, mul_one v₁]
      calc ∑ v₁ : U, ∑ v₂ : U, dotProduct (f () (v₁ * QuaternionGroup.a 2)) ((M_joint () v₁ () v₂).mulVec (g () v₂))
          = ∑ v₂ : U, ∑ v₁ : U, dotProduct (f () (v₁ * QuaternionGroup.a 2)) ((M_joint () v₁ () v₂).mulVec (g () v₂)) :=
              Finset.sum_comm
        _ = ∑ v₂ : U, ∑ v₁ : U, dotProduct (f () v₁) ((M_joint () (v₁ * QuaternionGroup.a 2) () v₂).mulVec (g () v₂)) :=
              Finset.sum_congr rfl fun v₂ _ => hreidx v₂
        _ = ∑ v₁ : U, ∑ v₂ : U, dotProduct (f () v₁) ((M_joint () (v₁ * QuaternionGroup.a 2) () v₂).mulVec (g () v₂)) :=
              Finset.sum_comm
        _ = -(∑ v₁ : U, ∑ v₂ : U, dotProduct (f () v₁) ((M_joint () v₁ () v₂).mulVec (g () v₂))) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun v₁ _ => ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun v₂ _ => ?_
              rw [hM_dot, hM_dot, map_mul, Units.val_mul, rhoQ8_a_2]
              simp
    hwedderburn_trace := fun _ W_S _ _ _ R_S hR1 hRmul hfix u => by
      have ha2_act : ∀ w : W_S, R_S (QuaternionGroup.a 2) w = -w := by
        intro w
        have hf := hfix w
        rw [hcardU, q8_univ_sum] at hf
        dsimp only [centIdemp] at hf
        simp only [tauQ8_a0, tauQ8_a1, tauQ8_a2, tauQ8_a3, tauQ8_xa,
          mul_one, mul_neg, mul_zero, zero_smul, add_zero] at hf
        have ha0 : R_S (QuaternionGroup.a 0) w = w := by
          change R_S 1 w = w; rw [hR1]; rfl
        rw [ha0] at hf
        have h2 : ((8 : ℝ)⁻¹ : ℝ) • ((4 : ℝ) • w + (-4 : ℝ) • R_S (QuaternionGroup.a 2) w) = w := hf
        have h3 : (4 : ℝ) • w + (-4 : ℝ) • R_S (QuaternionGroup.a 2) w = (8 : ℝ) • w := by
          have := congrArg ((8 : ℝ) • ·) h2
          simpa [smul_smul] using this
        have h4 : (-4 : ℝ) • R_S (QuaternionGroup.a 2) w = (4 : ℝ) • w := by
          have := congrArg (· - (4 : ℝ) • w) h3
          simp only [add_sub_cancel_left, ← sub_smul] at this
          norm_num at this
          simpa [neg_smul] using this
        have h5 : R_S (QuaternionGroup.a 2) w = (-1 : ℝ) • w := by
          have := congrArg (((-4 : ℝ)⁻¹) • ·) h4
          simpa [smul_smul] using this
        simpa using h5
      have hconj_neg : ∀ (g x : U), g * x * g⁻¹ = x * QuaternionGroup.a 2 →
          LinearMap.trace ℝ W_S (R_S x).toLinearMap = 0 := by
        intro g x hgx
        have htr_conj : LinearMap.trace ℝ W_S (R_S (g * x * g⁻¹)).toLinearMap =
            LinearMap.trace ℝ W_S (R_S x).toLinearMap := by
          have hlin : (R_S (g * x * g⁻¹)).toLinearMap =
              (R_S g⁻¹).toLinearMap.comp ((R_S x).toLinearMap.comp (R_S g).toLinearMap) := by
            rw [hRmul, hRmul]; rfl
          have hinv : (R_S g).toLinearMap.comp (R_S g⁻¹).toLinearMap = LinearMap.id := by
            ext w
            change R_S g (R_S g⁻¹ w) = w
            have h1 := congrFun (congrArg DFunLike.coe (hRmul g⁻¹ g)) w
            simp only [inv_mul_cancel, hR1, LinearIsometryEquiv.trans_apply] at h1
            exact h1.symm
          rw [hlin, ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm, Module.End.mul_eq_comp,
            LinearMap.comp_assoc, hinv, LinearMap.comp_id]
        have htr_neg : LinearMap.trace ℝ W_S (R_S (x * QuaternionGroup.a 2)).toLinearMap =
            -(LinearMap.trace ℝ W_S (R_S x).toLinearMap) := by
          have hlin : (R_S (x * QuaternionGroup.a 2)).toLinearMap = -(R_S x).toLinearMap := by
            ext w
            have h1 := congrFun (congrArg DFunLike.coe (hRmul x (QuaternionGroup.a 2))) w
            simp only [LinearIsometryEquiv.trans_apply] at h1
            change R_S (x * QuaternionGroup.a 2) w = -(R_S x w)
            rw [h1, ha2_act]
          rw [hlin, map_neg]
        rw [hgx, htr_neg] at htr_conj
        linarith
      cases u with
      | a k =>
        rcases zmod4_cases k with rfl | rfl | rfl | rfl
        · change LinearMap.trace ℝ W_S (R_S 1).toLinearMap = _
          rw [hR1]; simp [τ_blk, tauQ8_one]
        · rw [hconj_neg (QuaternionGroup.xa 0) (QuaternionGroup.a 1) (by decide)]
          simp [τ_blk, tauQ8_a1]
        · have hlin : (R_S (QuaternionGroup.a 2)).toLinearMap = -(LinearMap.id : W_S →ₗ[ℝ] W_S) := by
            ext w; exact ha2_act w
          rw [hlin, map_neg, LinearMap.trace_id]; simp [τ_blk, tauQ8_a2]
        · rw [hconj_neg (QuaternionGroup.xa 0) (QuaternionGroup.a 3) (by decide)]
          simp [τ_blk, tauQ8_a3]
      | xa k =>
        rcases zmod4_cases k with rfl | rfl | rfl | rfl
        · rw [hconj_neg (QuaternionGroup.a 1) (QuaternionGroup.xa 0) (by decide)]; simp [τ_blk, tauQ8_xa]
        · rw [hconj_neg (QuaternionGroup.a 1) (QuaternionGroup.xa 1) (by decide)]; simp [τ_blk, tauQ8_xa]
        · rw [hconj_neg (QuaternionGroup.a 1) (QuaternionGroup.xa 2) (by decide)]; simp [τ_blk, tauQ8_xa]
        · rw [hconj_neg (QuaternionGroup.a 1) (QuaternionGroup.xa 3) (by decide)]; simp [τ_blk, tauQ8_xa]
  }⟩⟩

/-! ### Witness 3: `OutsideSec5CalibData` (`g = 1, d_st = 1`, Terminal `Q = 1, a = W, c = A_*`) -/

theorem witness_4eC :
    Nonempty (OutsideSec5CalibData (J := Unit) (H := Unit) (MonoidHom.id Unit)
      Function.surjective_id (1 : Unit →* ℂˣ) 1 (le_refl 1)) := by
  let s_st : ℝ := 1 / (100 * (1 : ℝ) * (1 : ℝ))
  let T_0_st : ℝ := 40 * (1 + (1 : ℝ)) * (1 : ℝ) * 1 / 1
  let U_star_st : ℝ := 1000 * (1 + (1 : ℝ)) * (1 : ℝ) ^ 2 * 1 / 1
  let W_st : ℝ := 100 * U_star_st / s_st
  let n_val : ℕ := Nat.floor ((W_st - T_0_st) / (U_star_st * (1 - 4 * s_st) - T_0_st) + 1 / 2)
  have hden_pos : 0 < U_star_st * (1 - 4 * s_st) - T_0_st := by
    dsimp only [U_star_st, s_st, T_0_st]; norm_num
  have hnum_nn : 0 ≤ (W_st - T_0_st) / (U_star_st * (1 - 4 * s_st) - T_0_st) + 1 / 2 := by
    dsimp only [W_st, U_star_st, s_st, T_0_st]; norm_num
  refine ⟨{
    A_Laux := ℤ
    W_Q := ℚ
    ι_p := Unit
    A_v := fun _ => ℤ
    V_v := fun _ => ℚ
    loc := fun _ => AddMonoidHom.id ℤ
    U_v := fun _ => ⊤
    log_v := fun _ => (Int.castAddHom ℚ).comp (⊤ : AddSubgroup ℤ).subtype
    hlog_inj := fun _ x y h => Subtype.ext (Int.cast_injective h)
    P_glob := 1
    hP_mem := fun _ => trivial
    hP_ne := fun _ => one_ne_zero
    toVec := Int.castAddHom ℚ
    hker_tors := fun x hx => ⟨1, Nat.one_pos, by simpa using Int.cast_eq_zero.mp hx⟩
    R_fld := ℚ
    RF₁ := ℚ
    P₀ := ℚ
    L_aux := ℚ
    hcomp := by
      rw [eq_top_iff]; intro x _; exact Subalgebra.algebraMap_mem _ x
    habP0 := ⟨⟨fun a b => by
      have : a = AlgEquiv.refl := by ext x; simp
      have : b = AlgEquiv.refl := by ext x; simp
      simp [*]⟩⟩
    J' := ⊥
    hJ' := bot_le
    a_row := ()
    W_dir := ℂ
    R_act := fun _ => LinearMap.id
    hR_mul := fun _ _ _ => rfl
    hR_isom := fun _ _ => rfl
    hupper_dir := fun _ _ => ⟨1, norm_one, fun _ => by simp⟩
    T_c := Unit
    rep_t := fun _ => ()
    hrep_mem := fun _ => rfl
    e_coset :=
      { toFun := fun _ => 1
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun q => by
          induction q using QuotientGroup.induction_on with | H x =>
          rw [show x = 1 from Subsingleton.elim _ _]; rfl }
    hrep_coset := fun t₁ t₂ hne => absurd (Subsingleton.elim t₁ t₂) hne
    d_st := 1
    hd_st := le_refl 1
    A_star := 1
    N_0 := 1
    W_st := W_st
    s_st := s_st
    T_0_st := T_0_st
    U_star_st := U_star_st
    hA_star := one_pos
    hN0_pos := one_pos
    hs_def := by dsimp only [s_st]; norm_num
    hT0_def := by dsimp only [T_0_st]; norm_num
    hU_def := by dsimp only [U_star_st]; norm_num
    hW_ge := le_refl _
    Q_st := fun _ => 1
    a_st := fun _ => W_st
    b_cal := fun _ => T_0_st
    c_cal := fun _ => 1
    W_i_st := fun _ => W_st
    U_i_st := fun _ => U_star_st * (1 - 4 * s_st)
    A_i_st := fun _ => 1
    hQ_st := fun _ => one_pos
    ha_st := fun _ => by dsimp only [W_st, U_star_st, s_st]; norm_num
    hb_cal := fun _ => by dsimp only [T_0_st]; norm_num
    hc_cal := fun _ => one_pos
    hWi_def := fun i => by fin_cases i; simp
    hUi_def := fun i => by fin_cases i; simp
    hAi_def := fun i => by fin_cases i; simp
    hQ_last := rfl
    ha_last := rfl
    hc_last := rfl
    hb_lo := fun _ => by dsimp only [s_st, T_0_st]; norm_num
    hb_hi := fun _ => by dsimp only [s_st, T_0_st]; norm_num
    ha_lo := fun _ => by dsimp only [W_st, U_star_st, s_st]; norm_num
    hc_hi := fun _ => by dsimp only [s_st]; norm_num
    n_st := fun _ => n_val
    hn_round := fun _ => by
      dsimp only [n_val]
      rw [one_mul, one_mul, abs_le]
      have h1 := Nat.floor_le hnum_nn
      have h2 := Nat.lt_floor_add_one ((W_st - T_0_st) / (U_star_st * (1 - 4 * s_st) - T_0_st) + 1 / 2)
      constructor <;> linarith
    r_phys := fun _ _ => 1
    hr_phys := fun _ _ => ⟨zero_le_one, by norm_num⟩
    p_cal := fun _ => 0
    R_cal := fun _ => 1
    hR_cal := fun _ => one_pos
    n_cal := fun _ => 0
    hn_cal := fun _ => le_refl 0
    hA_step_le := fun _ => by
      simp only [zero_mul, zero_div]
      positivity
    mask_meas := fun _ _ => ⟨Unit, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => true,
      fun _ => zero_le_one, fun _ => zero_le_one, fun _ => le_refl 1⟩
    f_old := fun _ _ => 0
    f_new := fun _ _ => 0
    K_pass := fun _ _ => 1
    hK_pass := fun _ _ _ => one_pos
    hprop84_stage := fun _ _ _ _ _ _ _ => by simp
    L_lat := Prop
    B' := fun _ => 1
    hB0 := fun _ => zero_le_one
    hB_phys := fun _ => by simp
    C0_tc := fun _ => 1
    hC0_tc := fun _ => zero_le_one
    hC0_sum_pos := by simp
    C_minus := fun _ _ => 1
    C_plus := fun _ _ => 0
    hC_plus_nn := fun _ _ => le_refl 0
    hC_minus_eq := fun i hi => by fin_cases i; omega
    hC_plus_eq := fun i hi => by fin_cases i; omega
    degH0 := fun _ => -1
    degH0' := fun _ => -1
    degK0 := fun _ => 0
    Aold0 := fun _ => 1
    Anew0 := fun _ => 1
    hdeg0 := fun _ => by norm_num
    hker0 := fun _ => le_refl 0
    hAold0 := fun _ => one_pos
    hAnew0 := fun _ => one_pos
    hAratio0 := fun _ => by norm_num
    hC0_eq := fun _ => by norm_num
    hCm0_eq := fun _ => by norm_num
    degHbr := fun _ _ => 0
    degHbr' := fun _ _ => 0
    degKbr := fun _ _ => 0
    Aoldbr := fun _ _ => 1
    Anewbr := fun _ _ => 1
    hdegbr := fun _ _ _ => by norm_num
    hkerbr := fun _ _ _ => le_refl 0
    hAoldbr := fun _ _ _ => one_pos
    hAnewbr := fun _ _ _ => one_pos
    hAratiobr := fun _ _ _ => by norm_num
    hCp_eq := fun _ _ _ => by norm_num
    hCm_eq := fun i hi => by fin_cases i; omega
    f_lat := fun _ => 0
    hf_bot := rfl
    hf_nn := fun _ => le_refl 0
    hf_sub := fun _ _ => by norm_num
    A_join := 1
    hA_join := one_pos
    X_last := fun _ => False
    hX_last_le := fun _ => by norm_num
    C_g_minus := 0
    hC_g_minus := by norm_num
    A_ret_unit := 1
    hA_ret_unit := one_pos
    degS := 0
    degS' := 0
    degL := 0
    degL' := 0
    degQ := 0
    degQ' := 0
    degDual := 0
    degDual' := 0
    hQ_deg := by norm_num
    hQ'_deg := by norm_num
    hS_deg := rfl
    hL_deg := le_refl 0
    hduality := by norm_num
    hduality' := by norm_num
    C_final := 0
    η_ret := 1
    ρ_plus := 0
    hη_pos := one_pos
    hρ_nn := le_refl 0
    hC_final_eq := by simp
    f_old_last := 0
    f_new_last := 0
    K_last := 1
    hK_last := one_pos
    hprop84_last := fun _ => by simp
    hCg_ge := by simp
    ι_cent := Unit
    a_cent := fun _ => 0
    t_cent := fun _ => 0
    ha_cent := fun _ => le_refl 0
    hret_for_any_m := fun _ _ _ => by simp
  }⟩

/-! ### Witness 4: `OutsidePairEquivData` (Unconditional on Equivariant `Y = (1)` Over `ℤ ⊂ ℚ`) -/

/-- Canonical integer subring `ℤ ⊂ ℚ` used in consistency witnesses. -/
noncomputable def zSubringQ : Subring ℚ := (Int.castRingHom ℚ).range

private noncomputable def zSubringToZMod (q : ℕ) : zSubringQ →+* ZMod q where
  toFun := fun x => (x.2.choose : ZMod q)
  map_one' := by
    have : (1 : zSubringQ).2.choose = 1 := Int.cast_injective (α := ℚ) (by simp)
    change ((1 : zSubringQ).2.choose : ZMod q) = 1
    rw [this]; simp
  map_mul' := fun a b => by
    have hm : (a * b).2.choose = a.2.choose * b.2.choose :=
      Int.cast_injective (α := ℚ) (by
        have h1 := (a * b).2.choose_spec
        have ha := a.2.choose_spec
        have hb := b.2.choose_spec
        change ((a * b).2.choose : ℚ) = (a.1 : ℚ) * (b.1 : ℚ) at h1
        change (a.2.choose : ℚ) = a.1 at ha
        change (b.2.choose : ℚ) = b.1 at hb
        push_cast; rw [h1, ha, hb])
    simp [hm]
  map_zero' := by
    have : (0 : zSubringQ).2.choose = 0 := Int.cast_injective (α := ℚ) (by simp)
    change ((0 : zSubringQ).2.choose : ZMod q) = 0
    rw [this]; simp
  map_add' := fun a b => by
    have ha' : (a + b).2.choose = a.2.choose + b.2.choose :=
      Int.cast_injective (α := ℚ) (by
        have h1 := (a + b).2.choose_spec
        have ha := a.2.choose_spec
        have hb := b.2.choose_spec
        change ((a + b).2.choose : ℚ) = (a.1 : ℚ) + (b.1 : ℚ) at h1
        change (a.2.choose : ℚ) = a.1 at ha
        change (b.2.choose : ℚ) = b.1 at hb
        push_cast; rw [h1, ha, hb])
    simp [ha']

private lemma zSubringToZMod_int (q : ℕ) (m : ℤ) :
    zSubringToZMod q ⟨(m : ℚ), ⟨m, rfl⟩⟩ = (m : ZMod q) := by
  have hm : (⟨(m : ℚ), ⟨m, rfl⟩⟩ : zSubringQ).2.choose = m :=
    Int.cast_injective (α := ℚ) (⟨(m : ℚ), ⟨m, rfl⟩⟩ : zSubringQ).2.choose_spec
  change ((⟨(m : ℚ), ⟨m, rfl⟩⟩ : zSubringQ).2.choose : ZMod q) = (m : ZMod q)
  rw [hm]

theorem witness_1c3 :
    Nonempty (OutsidePairEquivData (K_alg := ℚ) 1 1 1 1 1 1 1 1 1 2
      zSubringQ (fun _ => 1) (fun _ => 1) (fun _ => 1)) := by
  let q_seq : ℕ → ℕ := Nat.nth Nat.Prime
  have hq_prime : ∀ n : ℕ, Nat.Prime (q_seq n) := fun n =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hq_strict : StrictMono q_seq := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hq_top : Filter.Tendsto (fun n : ℕ => (q_seq n : ℝ)) Filter.atTop Filter.atTop := by
    have hge : ∀ n : ℕ, (n : ℝ) ≤ (q_seq n : ℝ) := fun n => by exact_mod_cast hq_strict.id_le n
    exact Filter.tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
  -- `d_q (2^k) = 2^k / k` for `k ≥ 1`, else `0` → `∑_{q ≤ X} d_q(q) log q / q = log X + O(1)`
  let d_q : ℕ → ℕ := fun q =>
    if 1 ≤ Nat.log 2 q ∧ q = 2 ^ (Nat.log 2 q) then q / Nat.log 2 q else 0
  have hcheb :
      Filter.Tendsto
        (fun X : ℝ =>
          (∑ q ∈ Finset.range (Nat.floor X + 1),
            (d_q q : ℝ) * Real.log (q : ℝ) / ((1 : ℝ) * (q : ℝ))) / Real.log X)
        Filter.atTop (nhds (1 / ((1 : ℝ) * (1 : ℝ)))) := by
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hsum_pow2 : ∀ M : ℕ,
        ((M : ℝ) * Real.log 2 - 2 * Real.log 2) ≤
          ∑ k ∈ Finset.Icc 1 M, ((2 ^ k / k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ∧
        ∑ k ∈ Finset.Icc 1 M, ((2 ^ k / k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤
          (M : ℝ) * Real.log 2 := by
      intro M
      have hterm_le : ∀ k ∈ Finset.Icc 1 M,
          ((2 ^ k / k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ Real.log 2 := by
        intro k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
        have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        have hdiv_le : ((2 ^ k / k : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self (2 ^ k) k
        have hlog : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        rw [hlog, div_le_iff₀ h2k_pos]
        calc ((2 ^ k / k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2)
            ≤ (((2 ^ k : ℕ) : ℝ) / (k : ℝ)) * ((k : ℝ) * Real.log 2) :=
              mul_le_mul_of_nonneg_right hdiv_le (by positivity)
          _ = Real.log 2 * ((2 ^ k : ℕ) : ℝ) := by field_simp [hk_pos.ne']
      have hterm_ge : ∀ k ∈ Finset.Icc 1 M,
          Real.log 2 - (k : ℝ) * Real.log 2 / ((2 ^ k : ℕ) : ℝ) ≤
            ((2 ^ k / k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        intro k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
        have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        have hdiv_ge : ((2 ^ k : ℕ) : ℝ) / (k : ℝ) - 1 ≤ ((2 ^ k / k : ℕ) : ℝ) := by
          have hlt : 2 ^ k < (2 ^ k / k + 1) * k := by
            have := Nat.div_add_mod (2 ^ k) k
            have hmod := Nat.mod_lt (2 ^ k) (Finset.mem_Icc.mp hk).1
            nlinarith
          have hltR : ((2 ^ k : ℕ) : ℝ) < (((2 ^ k / k : ℕ) : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hlt
          rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]; exact hltR.le
        have hlog : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        rw [hlog]
        have h1 : (((2 ^ k : ℕ) : ℝ) / (k : ℝ) - 1) * ((k : ℝ) * Real.log 2) / ((2 ^ k : ℕ) : ℝ) ≤
            ((2 ^ k / k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2) / ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv_ge (by positivity)) h2k_pos.le
        have h2 : (((2 ^ k : ℕ) : ℝ) / (k : ℝ) - 1) * ((k : ℝ) * Real.log 2) / ((2 ^ k : ℕ) : ℝ) =
            Real.log 2 - (k : ℝ) * Real.log 2 / ((2 ^ k : ℕ) : ℝ) := by
          field_simp [hk_pos.ne', h2k_pos.ne']
        linarith
      have hgeom : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ 2 := by
        have hclosed : ∀ n : ℕ,
            ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / ((2 ^ k : ℕ) : ℝ) =
              2 - ((n : ℝ) + 2) / ((2 ^ n : ℕ) : ℝ) := by
          intro n
          induction n with
          | zero => simp
          | succ m ih =>
            have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp), ih]
            have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
            push_cast
            field_simp [h2m.ne']
            ring
        rw [hclosed M]
        have : (0 : ℝ) ≤ ((M : ℝ) + 2) / ((2 ^ M : ℕ) : ℝ) := by positivity
        linarith
      constructor
      · have h1 := Finset.sum_le_sum hterm_ge
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
        have h2 : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * Real.log 2 / ((2 ^ k : ℕ) : ℝ) =
            Real.log 2 * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h2] at h1
        nlinarith
      · have h1 := Finset.sum_le_sum hterm_le
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
        exact h1
    have hsum_eq : ∀ X : ℝ, 2 ≤ X →
        ∑ q ∈ Finset.range (Nat.floor X + 1),
          (d_q q : ℝ) * Real.log (q : ℝ) / ((1 : ℝ) * (q : ℝ)) =
        ∑ k ∈ Finset.Icc 1 (Nat.log 2 (Nat.floor X)),
          ((2 ^ k / k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      intro X hX
      set N := Nat.floor X
      have hN2 : 2 ≤ N := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hX)
      have hsub : (Finset.Icc 1 (Nat.log 2 N)).image (fun k => 2 ^ k) ⊆ Finset.range (N + 1) := by
        intro q hq
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact (Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hk).2).trans
          (Nat.pow_log_le_self 2 (by omega))
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective (by norm_num) h)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hlogk : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by norm_num) k
        simp only [d_q, hlogk, hk1, and_self, ↓reduceIte, one_mul]
      · intro q hq hnot
        have h0 : d_q q = 0 := by
          dsimp only [d_q]
          rw [ite_eq_right]
          intro ⟨h1, h2⟩
          exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨Nat.log 2 q, Finset.mem_Icc.mpr ⟨h1, ?_⟩, h2.symm⟩
          exact Nat.log_mono_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
        simp [h0]
    have hlow : Filter.Tendsto (fun X : ℝ => 1 - 3 * Real.log 2 / Real.log X) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have hhi : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    have hsimp1 : (1 : ℝ) / ((1 : ℝ) * (1 : ℝ)) = 1 := by norm_num
    rw [hsimp1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with X hX
      have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
      rw [hsum_eq X (by linarith)]
      set M := Nat.log 2 (Nat.floor X)
      have hlt_pow : X < ((2 ^ (M + 1) : ℕ) : ℝ) := by
        have hN_lt : Nat.floor X < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by norm_num) (Nat.floor X)
        have hX_lt : X < (Nat.floor X : ℝ) + 1 := Nat.lt_floor_add_one X
        have hN1 : (Nat.floor X : ℝ) + 1 ≤ ((2 ^ (M + 1) : ℕ) : ℝ) := by exact_mod_cast hN_lt
        linarith
      have hlog_lt : Real.log X ≤ ((M : ℝ) + 1) * Real.log 2 := by
        have h1 := (Real.log_le_log (by linarith) hlt_pow.le)
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
        push_cast at h1; exact h1
      have hlb := (hsum_pow2 M).1
      rw [le_div_iff₀ hlogX_pos]
      have hcalc : (1 - 3 * Real.log 2 / Real.log X) * Real.log X = Real.log X - 3 * Real.log 2 := by
        field_simp [hlogX_pos.ne']
      linarith
    · filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with X hX
      have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
      rw [hsum_eq X (by linarith)]
      set M := Nat.log 2 (Nat.floor X)
      have hN_pos : Nat.floor X ≠ 0 := by
        have : 4 ≤ Nat.floor X := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
        omega
      have hpow_le : ((2 ^ M : ℕ) : ℝ) ≤ X := by
        have h1 : (2 ^ M : ℕ) ≤ Nat.floor X := Nat.pow_log_le_self 2 hN_pos
        exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
      have hlog_ge : (M : ℝ) * Real.log 2 ≤ Real.log X := by
        have h1 := Real.log_le_log (by positivity) hpow_le
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1; exact h1
      have hub := (hsum_pow2 M).2
      rw [div_le_iff₀ hlogX_pos]
      linarith
  refine ⟨{
    hY1_mem := fun _ => ⟨1, by simp⟩
    hY2_mem := fun _ => ⟨1, by simp⟩
    hYhigh_mem := fun _ => ⟨1, by simp⟩
    d_q := d_q
    hchebotarev_dq := by simpa using hcheb
    q_seq := q_seq
    hq_prime := hq_prime
    hq_top := hq_top
    k_seq := fun n => ZMod (q_seq n)
    instFieldK := fun n => by haveI : Fact (Nat.Prime (q_seq n)) := ⟨hq_prime n⟩; infer_instance
    instFinK := fun n => by haveI : NeZero (q_seq n) := ⟨(hq_prime n).ne_zero⟩; infer_instance
    instCharK := fun n => ZMod.charP (q_seq n)
    red_w := fun n => zSubringToZMod (q_seq n)
    hfrob_compat := fun n j => by
      have h1 : (⟨1, ⟨1, by simp⟩⟩ : zSubringQ) = 1 := rfl
      change zSubringToZMod (q_seq n) 1 = (zSubringToZMod (q_seq n) 1) ^ (q_seq n)
      simp
    hgood_ev := fun Δ hΔ_ne => by
      obtain ⟨m, hm⟩ := Δ.2
      have hm_ne : m ≠ 0 := fun h0 => hΔ_ne (by rw [← hm, h0]; simp)
      filter_upwards [hq_top.eventually (Filter.eventually_gt_atTop (m.natAbs : ℝ))] with n hn
      have hΔ_eq : Δ = ⟨(m : ℚ), ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
      rw [hΔ_eq, zSubringToZMod_int]
      intro h0
      have hdvd : (q_seq n : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m (q_seq n)).mp h0
      have hnat_dvd : q_seq n ∣ m.natAbs := Int.natCast_dvd.mp hdvd
      have hle : q_seq n ≤ m.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hm_ne) hnat_dvd
      have hlt : m.natAbs < q_seq n := by exact_mod_cast hn
      omega
    hplace_data := fun c_star ξ t γ_p δ' β α ε ℓ h' ρ Q₀ hparams hγ_lt20 n _ => by
      have : Fact (Nat.Prime (q_seq n)) := ⟨hq_prime n⟩
      obtain ⟨_, _, ht, hγ, _, _, hβ, hα, hε, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := id hparams
      let v : ℝ := t ^ 1 / ((Nat.factorial 1 : ℝ) * 1)
      have hv_pos : 0 < v := by dsimp only [v]; positivity
      have hγ_lt : γ_p < 1 / 20 := hγ_lt20
      refine ⟨Unit, Unit, Unit, ZMod (q_seq n), ZMod (q_seq n), ZMod (q_seq n),
        inferInstance, inferInstance, inferInstance, ZMod.charP (q_seq n),
        inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, ⊥, ⊥, fun _ => 1, fun _ => 1, 1, LinearMap.id, ⊥, inferInstance,
        Finset.univ, Finset.univ, fun _ => 0, fun _ => 0, 1, 1, 1, 0, 0,
        Finset.univ, fun _ => v, fun _ => Finset.univ, fun _ => Finset.univ,
        fun _ => 0, fun _ => 0, fun _ => 0,
        ?_, ?_, ?_, ?_, ?_, Function.injective_id,
        Finset.univ_nonempty, Finset.univ_nonempty, fun _ _ => le_refl 0, fun _ _ => le_refl 0,
        one_pos, one_pos, one_pos, ?_, ?_,
        fun _ _ => hv_pos.le, fun _ => Finset.Subset.refl _, fun _ => Finset.Subset.refl _,
        by simp [hv_pos], ?_, ?_, fun _ => by norm_num, ?_, fun _ => by positivity,
        ?_, by simp, le_refl 0, le_refl 0, ?_, by simp⟩
      · intro z hz; rw [Ideal.mem_bot.mp hz]; exact IsNilpotent.zero
      · intro z hz; rw [Ideal.mem_bot.mp hz]; exact IsNilpotent.zero
      · intro j; change (1 : ZMod (q_seq n)) - zSubringToZMod (q_seq n) 1 = 0; simp
      · intro j; change (1 : ZMod (q_seq n)) - zSubringToZMod (q_seq n) 1 = 0; simp
      · intro r_c s_c v_cut
        change ((1 * 1 ^ q_seq n - 1 * 1 ^ q_seq n) ^ 1 : ZMod (q_seq n)) • v_cut = 0; simp
      · simp; have : 0 ≤ (2 * β + ε + 4 * ε / β) * 1 * 1 := by positivity
        linarith
      · simp; have : 0 ≤ (2 * β + ε + 4 * ε / β) * 1 * 1 := by positivity
        linarith
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
        change v ≤ (1 + 5 * γ_p) * v
        have : 0 ≤ 5 * γ_p * v := by positivity
        linarith
      · intro _; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
        change (1 - 2 * γ_p) * v ≤ v
        have : 0 ≤ 2 * γ_p * v := by positivity
        linarith
      · intro _; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul, zero_div, sub_zero]
        change (1 - γ_p) * (1 - 2 * γ_p) * v ≤ v
        have : (1 - γ_p) * (1 - 2 * γ_p) ≤ 1 := by nlinarith
        nlinarith
      · intro _; simp [hv_pos.ne']
      · simp [hβ.le]
  }⟩

/-! ### Witness 5: `OutsideDescentData` (`l₀ = 2`, `Y = ![1, 2]`, Genuine Divergent Prime Supply) -/

theorem witness_2c2 :
    Nonempty (OutsideDescentData (E := ℚ) (H := Unit) (W_mw := PUnit)
      (Representation.trivial ℚ Unit PUnit) Unit) := by
  let Q_dr_seq : ℕ → Finset ℕ := fun n => (Finset.range n).filter Nat.Prime
  have hQ_dr_top : Filter.Tendsto (fun n : ℕ => ∑ q ∈ Q_dr_seq n, Real.log (q : ℝ) / (q : ℝ))
      Filter.atTop Filter.atTop := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1_top : Filter.Tendsto (fun n : ℕ => ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
        Filter.atTop Filter.atTop := by
      have hns := Nat.Primes.not_summable_one_div
      rw [Filter.tendsto_atTop_atTop]
      intro B
      by_contra hnot
      push Not at hnot
      have hbdd : ∀ s : Finset Nat.Primes, ∑ p ∈ s, (1 : ℝ) / ((p : ℕ) : ℝ) ≤ B := by
        intro s
        set N := (s.sup (fun p : Nat.Primes => (p : ℕ))) + 1
        obtain ⟨n, hnN, hltB⟩ := hnot N
        have hsub : s.image (fun p : Nat.Primes => (p : ℕ)) ⊆ (Finset.range n).filter Nat.Prime := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, p.2⟩
          have : (p : ℕ) ≤ s.sup (fun p : Nat.Primes => (p : ℕ)) := Finset.le_sup hp
          omega
        have hsum_eq : ∑ p ∈ s, (1 : ℝ) / ((p : ℕ) : ℝ) =
            ∑ q ∈ s.image (fun p : Nat.Primes => (p : ℕ)), (1 : ℝ) / (q : ℝ) :=
          (Finset.sum_image (f := fun q : ℕ => (1 : ℝ) / (q : ℝ)) (g := fun p : Nat.Primes => (p : ℕ))
            (fun a _ b _ h => Subtype.ext h)).symm
        rw [hsum_eq]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hltB.le
      exact hns (summable_of_sum_le (fun _ => by positivity) hbdd)
    have hmono : ∀ n : ℕ,
        Real.log 2 * ∑ p ∈ Q_dr_seq n, (1 : ℝ) / (p : ℝ) ≤
          ∑ q ∈ Q_dr_seq n, Real.log (q : ℝ) / (q : ℝ) := by
      intro n
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
      have hlog_ge : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hq2
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hlog_ge (by positivity)
    exact Filter.tendsto_atTop_mono hmono (Filter.Tendsto.const_mul_atTop hlog2 h1_top)
  let Places_P : ℝ → Finset ℕ := fun x => Finset.range (Nat.floor (max x 1))
  have hPlaces_top : Filter.Tendsto (fun x : ℝ => ((Places_P x).card : ℝ)) Filter.atTop Filter.atTop := by
    have hge : ∀ᶠ x : ℝ in Filter.atTop, x - 1 ≤ ((Places_P x).card : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      simp only [Places_P, Finset.card_range, max_eq_left hx]
      linarith [Nat.lt_floor_add_one x]
    exact Filter.tendsto_atTop_mono' Filter.atTop hge
      (Filter.tendsto_id.atTop_add tendsto_const_nhds)
  let Y_vec : Fin 2 → ℚ := ![1, 2]
  let Y_int : Fin 2 → zSubringQ := ![⟨1, ⟨1, rfl⟩⟩, ⟨2, ⟨2, rfl⟩⟩]
  have hY_int_val : ∀ j : Fin 2, (Y_int j : ℚ) = Y_vec j := fun j => by fin_cases j <;> rfl
  have hminpoly_rat : ∀ j : Fin 2, minpoly ℚ (Y_vec j / Y_vec 0) = Polynomial.X - Polynomial.C (Y_vec j) := by
    intro j
    have hdiv : Y_vec j / Y_vec 0 = Y_vec j := by simp [Y_vec]
    rw [hdiv]
    exact minpoly.eq_X_sub_C ℚ (Y_vec j)
  refine ⟨{
    W_alg := PUnit
    ρ_alg := Representation.trivial ℚ Unit PUnit
    embedMW := LinearMap.id
    hembed_inj := Function.injective_id
    hembed_equiv := fun _ _ => rfl
    l₀ := 2
    hl₀ := by norm_num
    P_base := ℚ
    K_alg := ℚ
    𝒪_P := zSubringQ
    Y_coord_alg := fun _ => Y_vec
    hY_nz := fun _ h0 => by have := congrFun h0 0; simp [Y_vec] at this
    hY_sep := fun x y hne => absurd (Subsingleton.elim x y) hne
    hclosed_descent := fun x _ => ⟨x, rfl⟩
    Q_bar := fun _ => PUnit.unit
    j₀ := fun _ => 0
    hj₀ := fun _ => by simp [Y_vec]
    hfin_ratio := fun _ _ => inferInstance
    c_den := fun _ _ => 1
    hc_den_ne := fun _ _ => one_ne_zero
    f_int := fun _ j => Polynomial.X - Polynomial.C (Y_int j)
    hf_int := fun _ j => by
      rw [hminpoly_rat j]
      simp [hY_int_val j]
    α_supp := Unit
    T_supp := Finset.univ
    hT_supp := Finset.univ_nonempty
    s_supp := fun _ => 0
    hs_supp := fun _ _ => le_refl 0
    β_supp := 1
    D1_supp := 1
    b_supp := 1
    ε_supp := 0
    hβ_supp := one_pos
    hD1_supp := one_pos
    hb_supp := one_pos
    hε_supp := le_refl 0
    hε_supp_small := by norm_num
    havg_supp := by norm_num
    a1_dr := 1
    N_dr := 1
    ρ_dr := 1
    ha1_dr := one_pos
    hN_dr := le_refl 1
    hρ_dr := one_pos
    Q_dr_seq := Q_dr_seq
    hq_dr_prime := fun _ _ hq => (Finset.mem_filter.mp hq).2
    hQ_dr_top := hQ_dr_top
    h_deg := 1
    hh_deg := le_refl 1
    γ_B := ℕ
    α_P := ℕ
    β_Pa := ℕ
    below_P := id
    Places_P := Places_P
    Places_Pa := fun _ _ => Places_P
    hPlaces_P_top := hPlaces_top
    hPlaces_ratio := fun _ _ => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hPlaces_top.eventually (Filter.eventually_gt_atTop 0)] with x hx
      exact (div_self hx.ne').symm
    S_excl := fun _ _ => ∅
    hgood_local := fun _ j _ _ => by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x _
      let q_w : ℕ → ℕ := Nat.nth Nat.Prime
      have hqw_prime : ∀ w : ℕ, Nat.Prime (q_w w) := fun w => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime w
      refine ⟨Places_P x, q_w, fun w => ZMod (q_w w),
        fun w => by have : Fact (Nat.Prime (q_w w)) := ⟨hqw_prime w⟩; infer_instance,
        fun w => by have : NeZero (q_w w) := ⟨(hqw_prime w).ne_zero⟩; infer_instance,
        fun w => ZMod.charP (q_w w),
        fun w _ => zSubringToZMod (q_w w),
        fun _ w' => {w'},
        fun w _ _ => Polynomial.X - Polynomial.C (zSubringToZMod (q_w w) (Y_int j)),
        fun _ hw' => hw',
        fun w _ => by
          have hsub : (Places_P x).filter (fun w' => w' = w) ⊆ {w} := by
            intro a ha; exact Finset.mem_singleton.mpr (Finset.mem_filter.mp ha).2
          exact (Finset.card_le_card hsub).trans (by simp),
        fun w hw => by
          have : Fact (Nat.Prime (q_w w)) := ⟨hqw_prime w⟩
          have hw_mem : w ∈ Places_P x := (Finset.mem_sdiff.mp hw).1
          have hfib : (Places_P x).filter (fun w' => id w' = w) = {w} := by
            ext a; simp only [Finset.mem_filter, id_eq, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hw_mem, h⟩⟩
          refine ⟨hqw_prime w, ZMod.card (q_w w), by rw [hfib]; simp, ?_, ?_⟩
          · intro w' hw'
            refine ⟨by simp, fun v _ => Polynomial.irreducible_X_sub_C _,
              fun v _ => Polynomial.monic_X_sub_C _, ?_⟩
            simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_one, one_mul]
          · refine ⟨ZMod (q_w w), ZMod (q_w w), inferInstance, inferInstance, inferInstance,
              inferInstance, inferInstance, (0 : ZMod (q_w w) →ₗ[ZMod (q_w w)] ZMod (q_w w)), 1, 1, Nat.one_pos,
              by rw [LinearMap.ker_zero, finrank_top, Module.finrank_self]; norm_num,
              fun _ _ => 1,
              by rw [hfib]; simp,
              by rw [hfib, LinearMap.ker_zero, finrank_top, Module.finrank_self]; simp,
              fun _ _ _ _ => by simp,
              fun _ _ _ _ hgt => by simp at hgt⟩,
        fun w hw w' hw' => by
          intro v hv
          have hv_eq : v = w' := Finset.mem_singleton.mp (Finset.mem_filter.mp hv).1
          rw [hv_eq]; exact (Finset.mem_filter.mp hw').1,
        fun w₁ _ w'₁ hw'₁ w₂ _ w'₂ hw'₂ hne => by
          have hw1 : w'₁ = w₁ := (Finset.mem_filter.mp hw'₁).2
          have hw2 : w'₂ = w₂ := (Finset.mem_filter.mp hw'₂).2
          have hne' : w'₁ ≠ w'₂ := fun h => hne (Prod.ext (hw1.symm.trans (h.trans hw2)) h)
          exact Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
            hne' ((Finset.mem_singleton.mp (Finset.mem_filter.mp hv₁).1).symm.trans
              (Finset.mem_singleton.mp (Finset.mem_filter.mp hv₂).1))⟩
  }⟩

/-! ### Witness 6: `OutsideSlopeData` (Unconditional `B`-Division, Wide Cuts, & Commutative Pullback) -/

theorem witness_3b1 :
    Nonempty (OutsideSlopeData (E := ℚ) (Rat.castHom ℝ) 1 1 1 1 1
      (fun _ normSq => normSq = 0)) := by
  refine ⟨{
    ι_arch := Unit
    C_arch := fun _ => 0
    hC_arch_nn := fun _ => le_refl 0
    S_bad := ∅
    hS_bad := fun _ hp => absurd hp (Finset.notMem_empty _)
    e_p := fun _ => 0
    R_div := ℝ
    𝒪_B := ⊤
    m_div := 1
    W_mat := fun _ => 1
    A_mat := fun _ => 1
    M_mat := fun _ => 1
    hWA := fun _ => Matrix.one_mul 1
    hclear_int := fun _ _ _ => trivial
    Sec_A := fun _ => ℝ
    act_H := fun _ M => (M 0 0) • LinearMap.id
    hact_smul := fun _ d W => by ext; simp [smul_smul]
    opNorm_A := fun _ _ _ => 1
    hopNorm_A_pos := fun _ _ _ => one_pos
    hopNorm_A_smul := fun _ _ d _ hd => by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      simpa using this
    hopNorm_W := fun _ _ => by simp
    M_seq := fun n => (n : ℝ) + 1
    hM_top := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    B_cut := fun _ _ => oneGram
    m_cut := fun n _ => (3 / 2 : ℝ) * ((n : ℝ) + 1)
    hm_cut := fun n _ => by constructor <;> linarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
    hdeg_cut := fun n _ => by
      have h0 : slopeGram oneGram = 0 := by unfold slopeGram oneGram; simp
      rw [h0]
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith
    hfactor_rel := fun _ normSq hrel _ _ _ _ _ _ _ _ H_int _ hHmat => by
      subst hrel
      have hrk1 : (tensorGram (fun _ : Fin 1 => oneGram)).rk = 1 := rfl
      have hone : oneGram.rk = 1 := rfl
      have huniqT : ∀ a : Fin (tensorGram (fun _ : Fin 1 => oneGram)).rk,
          a = ⟨0, (tensorGram (fun _ : Fin 1 => oneGram)).hrk⟩ := fun a =>
        Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq a.isLt hrk1))
      have huniq1 : ∀ a : Fin oneGram.rk, a = ⟨0, oneGram.hrk⟩ := fun a =>
        Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq a.isLt hone))
      have hG1 : (tensorGram (fun _ : Fin 1 => oneGram)).gram =
          Matrix.reindex (finCongr hrk1.symm) (finCongr hrk1.symm) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j
        rw [huniqT i, huniqT j]
        simp only [tensorGram, tensorTwoGram, oneGram]
        change (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (finProdFinEquiv.symm ⟨0, (tensorGram (fun _ : Fin 1 => oneGram)).hrk⟩)
            (finProdFinEquiv.symm ⟨0, (tensorGram (fun _ : Fin 1 => oneGram)).hrk⟩) =
          (1 : Matrix (Fin 1) (Fin 1) ℝ)
            ((finCongr hrk1.symm).symm ⟨0, (tensorGram (fun _ : Fin 1 => oneGram)).hrk⟩)
            ((finCongr hrk1.symm).symm ⟨0, (tensorGram (fun _ : Fin 1 => oneGram)).hrk⟩)
        simp
      refine ⟨(), oneGram, 0, ℝ, inferInstance, inferInstance, fun T => T, fun _ => 1,
        { toFun := fun v => v ⟨0, (tensorGram (fun _ : Fin 1 => oneGram)).hrk⟩,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
        { toFun := fun v => v ⟨0, oneGram.hrk⟩,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
        Matrix.of (fun _ _ => (1 : ℤ)), ?_, Matrix.of (fun _ _ => (1 : ℤ)),
        one_pos, le_refl 1, ?_, by simp, ?_, ?_, ?_⟩
      · intro x y h
        ext i
        rw [huniqT i]
        have h0 := congrFun h ⟨0, oneGram.hrk⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Int.cast_one, one_mul] at h0
        rw [Finset.sum_eq_single ⟨0, (tensorGram (fun _ : Fin 1 => oneGram)).hrk⟩
          (fun b _ hb => absurd (huniqT b) hb) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single ⟨0, (tensorGram (fun _ : Fin 1 => oneGram)).hrk⟩
          (fun b _ hb => absurd (huniqT b) hb) (fun h => absurd (Finset.mem_univ _) h)] at h0
        exact h0
      · intro r_sub hr_sub S hS_inj
        have hr1 : r_sub = 1 := by
          by_contra hne
          have hgt : 1 < r_sub := by omega
          have hfin : Module.finrank ℝ (Fin r_sub → ℝ) ≤ Module.finrank ℝ (Fin oneGram.rk → ℝ) :=
            LinearMap.finrank_le_finrank_of_injective (f := (S.map (Int.cast : ℤ → ℝ)).mulVecLin) hS_inj
          simp [hone] at hfin; omega
        subst hr1
        unfold slopeGram sublatticeGram oneGram
        dsimp only
        have hS0 : S ⟨0, oneGram.hrk⟩ 0 ≠ 0 := by
          intro h0
          have hzero : (S.map (Int.cast : ℤ → ℝ)).mulVec (fun _ => (1 : ℝ)) =
              (S.map (Int.cast : ℤ → ℝ)).mulVec 0 := by
            ext i
            rw [huniq1 i]
            simp [Matrix.mulVec, dotProduct, h0]
          have h10 := congrFun (hS_inj hzero) 0
          norm_num at h10
        have hdet_ge1 : (1 : ℝ) ≤ (((S.map (Int.cast : ℤ → ℝ))ᵀ * oneGram.gram * S.map (Int.cast : ℤ → ℝ)).det) := by
          have honeG : oneGram.gram = 1 := rfl
          rw [honeG, Matrix.mul_one, Matrix.det_fin_one]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
          have hsum1 : ∑ x : Fin oneGram.rk, (S x 0 : ℝ) * (S x 0 : ℝ) =
              (S ⟨0, oneGram.hrk⟩ 0 : ℝ) * (S ⟨0, oneGram.hrk⟩ 0 : ℝ) :=
            Finset.sum_eq_single ⟨0, oneGram.hrk⟩ (fun b _ hb => absurd (huniq1 b) hb) (fun h => absurd (Finset.mem_univ _) h)
          rw [hsum1]
          have h1 : (1 : ℤ) ≤ |S ⟨0, oneGram.hrk⟩ 0| := Int.one_le_abs hS0
          have h1R : (1 : ℝ) ≤ |(S ⟨0, oneGram.hrk⟩ 0 : ℝ)| := by exact_mod_cast h1
          have hsq := pow_le_pow_left₀ (by norm_num) h1R 2
          simpa [sq_abs, sq] using hsq
        have hlog : 0 ≤ Real.log (((S.map (Int.cast : ℤ → ℝ))ᵀ * (1 : Matrix (Fin oneGram.rk) (Fin oneGram.rk) ℝ) * S.map (Int.cast : ℤ → ℝ)).det) :=
          Real.log_nonneg hdet_ge1
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hlog
      · have hmat1 : Matrix.of (fun (_ _ : Fin (tensorGram (fun _ : Fin 1 => oneGram)).rk) => (1 : ℤ)) = 1 := by
          ext i j; simp [Matrix.one_apply, show i = j from (huniqT i).trans (huniqT j).symm]
        rw [hmat1, Matrix.det_one]; exact one_ne_zero
      · intro x
        have h1 : (((Matrix.of (fun (_ : Fin oneGram.rk) (_ : Fin (tensorGram (fun _ : Fin 1 => oneGram)).rk) => (1 : ℤ)) *
            Matrix.of (fun (_ _ : Fin (tensorGram (fun _ : Fin 1 => oneGram)).rk) => (1 : ℤ))).map (Int.cast : ℤ → ℝ)).mulVec x)
            ⟨0, oneGram.hrk⟩ = x ⟨0, (tensorGram (fun _ : Fin 1 => oneGram)).hrk⟩ := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply]
          rw [Finset.sum_eq_single ⟨0, (tensorGram (fun _ : Fin 1 => oneGram)).hrk⟩
            (fun b _ hb => absurd (huniqT b) hb) (fun h => absurd (Finset.mem_univ _) h)]
          rw [Finset.sum_eq_single ⟨0, (tensorGram (fun _ : Fin 1 => oneGram)).hrk⟩
            (fun b _ hb => absurd (huniqT b) hb) (fun h => absurd (Finset.mem_univ _) h)]
          simp
        have hH1 : H_int 0 0 = 1 := by
          have h1' : H_int = 1 := by
            simpa [Matrix.mul_one, Matrix.one_mul] using hHmat
          rw [h1']; rfl
        simpa [hH1] using h1
      · have hzero : (1 ^ 2 : ℝ) • (tensorGram (fun _ : Fin 1 => oneGram)).gram -
            ((Matrix.of (fun (_ : Fin oneGram.rk) (_ : Fin (tensorGram (fun _ : Fin 1 => oneGram)).rk) => (1 : ℤ)) *
              Matrix.of (fun (_ _ : Fin (tensorGram (fun _ : Fin 1 => oneGram)).rk) => (1 : ℤ))).map (Int.cast : ℤ → ℝ))ᵀ *
            oneGram.gram *
            ((Matrix.of (fun (_ : Fin oneGram.rk) (_ : Fin (tensorGram (fun _ : Fin 1 => oneGram)).rk) => (1 : ℤ)) *
              Matrix.of (fun (_ _ : Fin (tensorGram (fun _ : Fin 1 => oneGram)).rk) => (1 : ℤ))).map (Int.cast : ℤ → ℝ)) = 0 := by
          ext i j
          rw [huniqT i, huniqT j]
          have hG00 : (tensorGram (fun _ : Fin 1 => oneGram)).gram
              ⟨0, (tensorGram (fun _ : Fin 1 => oneGram)).hrk⟩
              ⟨0, (tensorGram (fun _ : Fin 1 => oneGram)).hrk⟩ = 1 := by
            rw [hG1]; simp [Matrix.reindex_apply]
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hG00, one_pow, mul_one,
            Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply]
          rw [Finset.sum_eq_single ⟨0, oneGram.hrk⟩ (fun b _ hb => absurd (huniq1 b) hb) (fun h => absurd (Finset.mem_univ _) h)]
          rw [Finset.sum_eq_single ⟨0, oneGram.hrk⟩ (fun b _ hb => absurd (huniq1 b) hb) (fun h => absurd (Finset.mem_univ _) h)]
          have honeG : oneGram.gram ⟨0, oneGram.hrk⟩ ⟨0, oneGram.hrk⟩ = 1 := rfl
          rw [honeG, hrk1]; norm_num
        dsimp only
        rw [hzero]; exact Matrix.PosSemidef.zero
  }⟩

end BSDArtinCMRM.Inputs.Witnesses
