-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.SubgroupEulerDefs
public import BSDArtinCMRM.Proofs.RepTheoryCore
public import BSDArtinCMRM.Proofs.LocalArtinInduction
public import BSDArtinCMRM.Proofs.LocalDirectSumEuler

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open CategoryTheory
open scoped BigOperators TensorProduct Classical

/-! ### Block 1 Completion: Idempotent-Orbit & Same-Place Inflated Euler Factorizations

Closes the final two Block 1 local Euler-factor reductions:
1. **Step 1 Idempotent-Orbit Descent (`orbitFactorEuler`, `localEulerFactor_idempotent_orbit_eq_prod`)**
   for `CyclicCMReductionData.step1_local_blocks`: given untwisted `D.Decomp v`-permuted
   pairwise-orthogonal projectors `proj v i q` (`q : H ⧸ stabSub i`) summing to `id` on `D.localV v`
   BEFORE twisting, constructs `orbitFactorEuler` whose local Weil module at `⟨v, w⟩` is the SINGLE
   marked projector range `LinearMap.range (proj v i ((fiberRepG D (stabSub i) v w)⁻¹ : H ⧸ stabSub i))`
   (matching the `H = C2, H₁ = 1` test with determinant `1 - T²`, NOT `(1 - T²)²`), and proves
   `localEulerFactor D v (oneDimFDRep χ) s = ∏ i, ∏ w, localEulerFactor (orbitFactorEuler ...) ⟨v, w⟩ (oneDimFDRep (χ|_{stabSub i})) s`.
2. **Same-Place Inflated Direct-Sum Descent (`localEulerFactor_samePlace_inflate_eq_prod`)**
   for `IsogenousProductSystem.lFun_local_blocks`: given an untwisted `D_tot.Decomp v`-isomorphism
   `D_tot.localV v ≅ piFDRep (resFDRep (φD i) (D_i i).localV)` BEFORE twisting, proves
   `localEulerFactor D_tot v ρ s = ∏ i, localEulerFactor (D_i i) (w_i i) (resFDRep (πG i) ρ) s`.
-/

private lemma orbit_rep_comp {G : Type} [Group G] (V : FDRep ℂ G) (g₁ g₂ : G) :
    V.ρ g₁ ∘ₗ V.ρ g₂ = V.ρ (g₁ * g₂) :=
  (map_mul V.ρ g₁ g₂).symm

private noncomputable def cosetRep {H : Type} [Group H] (N : Subgroup H) (q : H ⧸ N) : H :=
  Quotient.out (s := QuotientGroup.leftRel N) q

private lemma cosetRep_mk {H : Type} [Group H] (N : Subgroup H) (q : H ⧸ N) :
    (QuotientGroup.mk (cosetRep N q) : H ⧸ N) = q :=
  QuotientGroup.out_eq' q

/-! ### Part 1: Step 1 Idempotent-Orbit Local Euler Data & Factorization (`orbitLocalV`, `orbitFactorEuler` in `Defs.SubgroupEulerDefs`) -/

private def oneDimInvSub {G : Type} [Group G] (D : LocalEulerData G)
    (v : D.Place) (χ : G →* ℂˣ) : Submodule ℂ (D.localV v) where
  carrier := { u | ∀ k : D.inertia v, (D.localV v).ρ k.1 u = (χ (D.toG v k.1) : ℂ) • u }
  add_mem' {a b} ha hb k := by rw [map_add, ha k, hb k, smul_add]
  zero_mem' k := by simp
  smul_mem' c {a} ha k := by rw [map_smul, ha k, smul_comm]

private noncomputable def oneDimTensorEquiv {G : Type} [Group G] (D : LocalEulerData G)
    (v : D.Place) (χ : G →* ℂˣ) :
    TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) (oneDimFDRep χ))) ≃ₗ[ℂ]
      D.localV v :=
  let R := dualFDRep (resFDRep (D.toG v) (oneDimFDRep χ))
  let dR := dualToLinear (resFDRep (D.toG v) (oneDimFDRep χ))
  let eC : (resFDRep (D.toG v) (oneDimFDRep χ) : Type) ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  let eR : R ≃ₗ[ℂ] ℂ :=
    { toFun := fun φ => dR φ (eC.symm 1)
      invFun := fun z => dR.symm (z • eC.toLinearMap)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun φ => dR.injective (LinearMap.ext fun c => by
        change dR φ (eC.symm 1) * eC c = dR φ c
        rw [mul_comm, ← smul_eq_mul, ← LinearMap.map_smul]; congr 1
        exact eC.injective (by simp))
      right_inv := fun z => by change z * 1 = z; ring }
  (TensorProduct.congr (LinearEquiv.refl ℂ _) eR).trans (TensorProduct.rid ℂ _)

private lemma oneDimTensorEquiv_act {G : Type} [Group G] (D : LocalEulerData G)
    (v : D.Place) (χ : G →* ℂˣ) (d : D.Decomp v)
    (t : TensorProduct ℂ (D.localV v) (dualFDRep (resFDRep (D.toG v) (oneDimFDRep χ)))) :
    oneDimTensorEquiv D v χ
        (TensorProduct.map ((D.localV v).ρ d)
          ((dualFDRep (resFDRep (D.toG v) (oneDimFDRep χ))).ρ d) t) =
      (χ (D.toG v d) : ℂ)⁻¹ • (D.localV v).ρ d (oneDimTensorEquiv D v χ t) := by
  let dR := dualToLinear (resFDRep (D.toG v) (oneDimFDRep χ))
  let eC : (resFDRep (D.toG v) (oneDimFDRep χ) : Type) ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | tmul u φ =>
    have hφ : dR ((dualFDRep (resFDRep (D.toG v) (oneDimFDRep χ))).ρ d φ) (eC.symm 1) =
        (χ (D.toG v d) : ℂ)⁻¹ * dR φ (eC.symm 1) := by
      have h1 : (resFDRep (D.toG v) (oneDimFDRep χ)).ρ d⁻¹ (eC.symm 1) =
          (χ (D.toG v d) : ℂ)⁻¹ • eC.symm 1 := by
        change (χ (D.toG v d⁻¹) : ℂ) * 1 = (χ (D.toG v d) : ℂ)⁻¹ * 1
        simp [map_inv, Units.val_inv_eq_inv_val]
      change dR φ ((resFDRep (D.toG v) (oneDimFDRep χ)).ρ d⁻¹ (eC.symm 1)) = _
      rw [h1, LinearMap.map_smul, smul_eq_mul]
    change (dR ((dualFDRep (resFDRep (D.toG v) (oneDimFDRep χ))).ρ d φ) (eC.symm 1)) •
        (D.localV v).ρ d u =
      (χ (D.toG v d) : ℂ)⁻¹ • (D.localV v).ρ d ((dR φ (eC.symm 1)) • u)
    rw [hφ, map_smul, mul_smul]

private noncomputable def oneDimInvEquiv {G : Type} [Group G] (D : LocalEulerData G)
    (v : D.Place) (χ : G →* ℂˣ) :
    localInvSpace D v (oneDimFDRep χ) ≃ₗ[ℂ] oneDimInvSub D v χ where
  toFun x := ⟨oneDimTensorEquiv D v χ x.1, fun k => by
    have hk0 : TensorProduct.map ((D.localV v).ρ k.1)
        ((dualFDRep (resFDRep (D.toG v) (oneDimFDRep χ))).ρ k.1) x.1 = x.1 := x.2 k
    have hk := congrArg (oneDimTensorEquiv D v χ) hk0
    rw [oneDimTensorEquiv_act D v χ k.1 x.1] at hk
    have h1 := congrArg (fun z => (χ (D.toG v k.1) : ℂ) • z) hk
    rwa [smul_smul, mul_inv_cancel₀ (χ (D.toG v k.1)).ne_zero, one_smul] at h1⟩
  invFun u := ⟨(oneDimTensorEquiv D v χ).symm u.1, fun k => by
    change TensorProduct.map ((D.localV v).ρ k.1)
        ((dualFDRep (resFDRep (D.toG v) (oneDimFDRep χ))).ρ k.1)
        ((oneDimTensorEquiv D v χ).symm u.1) = (oneDimTensorEquiv D v χ).symm u.1
    apply (oneDimTensorEquiv D v χ).injective
    rw [oneDimTensorEquiv_act D v χ k.1, LinearEquiv.apply_symm_apply, u.2 k, smul_smul,
      inv_mul_cancel₀ (χ (D.toG v k.1)).ne_zero, one_smul]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv x := Subtype.ext ((oneDimTensorEquiv D v χ).symm_apply_apply x.1)
  right_inv u := Subtype.ext ((oneDimTensorEquiv D v χ).apply_symm_apply u.1)

private lemma oneDimInvEquiv_frob {G : Type} [Group G] (D : LocalEulerData G)
    (v : D.Place) (χ : G →* ℂˣ) (x : localInvSpace D v (oneDimFDRep χ)) :
    (oneDimInvEquiv D v χ (localFrobEndo D v (oneDimFDRep χ) x)).1 =
      (χ (D.toG v (D.frob v)) : ℂ)⁻¹ • (D.localV v).ρ (D.frob v) (oneDimInvEquiv D v χ x).1 :=
  oneDimTensorEquiv_act D v χ (D.frob v) x.1

private lemma orbit_cycle_decomp {H : Type} [Group H] [Fintype H]
    (D : LocalEulerData H) (H₁ : Subgroup H) (v : D.Place) (x : H) :
    let w : PlaceFiber D H₁ v := Quotient.mk (frobCycleSetoid D H₁ v)
      (Quotient.mk (inertDoubleCosetSetoid D H₁ v) x)
    ∃ (r : Fin (fiberDeg D H₁ v w)) (h : H₁) (k : D.inertia v),
      x = (h : H) * (fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1)) * D.toG v k.1 := by
  intro w
  obtain ⟨n, hn⟩ := Quotient.exact (Quotient.out_eq w)
  set f : ℕ := fiberDeg D H₁ v w
  have hf_pos : 0 < f := NeZero.pos f
  have hfix : (frobCosetPerm D H₁ v ^ f) (Quotient.out w) = Quotient.out w :=
    (Nat.find_spec (exists_pos_frob_return D H₁ v (Quotient.out w))).2
  have hfix_z : ∀ q : ℤ, (frobCosetPerm D H₁ v ^ ((f : ℤ) * q)) (Quotient.out w) = Quotient.out w := by
    intro q; rw [zpow_mul, zpow_natCast]
    induction q using Int.induction_on with
    | zero => simp
    | succ m ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix]; exact ih
    | pred m ih =>
      rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
      have hinv : (frobCosetPerm D H₁ v ^ f)⁻¹ (Quotient.out w) = Quotient.out w := by
        apply (frobCosetPerm D H₁ v ^ f).injective; simp [hfix]
      rw [hinv]; exact ih
  have hdiv' : n = ((n % (f : ℤ)).toNat : ℤ) + (f : ℤ) * (n / (f : ℤ)) := by
    have h1 := Int.mul_ediv_add_emod n f
    rw [Int.toNat_of_nonneg (Int.emod_nonneg n (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hf_pos)))]; linarith
  have hzpow : (frobCosetPerm D H₁ v ^ n) (Quotient.out w) =
      (frobCosetPerm D H₁ v ^ ((n % (f : ℤ)).toNat)) (Quotient.out w) := by
    conv_lhs => rw [hdiv']
    rw [zpow_add, Equiv.Perm.mul_apply, hfix_z, zpow_natCast]
  have hr_lt : (n % (f : ℤ)).toNat < f := by
    have hlt := Int.emod_lt_of_pos n (by exact_mod_cast hf_pos : (0 : ℤ) < f); omega
  rw [hzpow] at hn
  have hout : Quotient.mk (inertDoubleCosetSetoid D H₁ v) (fiberRepG D H₁ v w) = Quotient.out w :=
    Quotient.out_eq (Quotient.out w)
  rw [← hout, frobCosetPerm_pow_mk] at hn
  obtain ⟨h, k, hx⟩ := Quotient.exact hn
  exact ⟨⟨(n % (f : ℤ)).toNat, hr_lt⟩, h, k, hx⟩

private lemma orbit_toBlock_mem {H : Type} [Group H] [Fintype H]
    (D : LocalEulerData H) (H₁ : Subgroup H) [H₁.Normal] (v : D.Place)
    (proj : ∀ v' : D.Place, (H ⧸ H₁) → Module.End ℂ (D.localV v'))
    (h_equiv : ∀ (v' : D.Place) (d : D.Decomp v') (q : H ⧸ H₁) (u : D.localV v'),
      (D.localV v').ρ d (proj v' q u) = proj v' (((D.toG v' d : H) : H ⧸ H₁) * q) ((D.localV v').ρ d u))
    (χ : H →* ℂˣ) (u : oneDimInvSub D v χ) (w : PlaceFiber D H₁ v) (r : Fin (fiberDeg D H₁ v w)) :
    let D₁ := orbitFactorEuler D H₁ proj h_equiv
    let x_r : H := fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1)
    ∃ z : oneDimInvSub D₁ (⟨v, w⟩ : D₁.Place) (χ.comp H₁.subtype),
      z.1.1 = (χ x_r : ℂ)⁻¹ • (D.localV v).ρ (D.frob v ^ r.1) (proj v (x_r⁻¹ : H) u.1) := by
  intro D₁ x_r
  have hχ_conj : ∀ (g x : H), χ (g * x * g⁻¹) = χ x := fun g x => by
    rw [map_mul, map_mul, map_inv, mul_comm (χ g), mul_assoc, mul_inv_cancel, mul_one]
  let vec : D₁.localV (⟨v, w⟩ : D₁.Place) :=
    ⟨(χ x_r : ℂ)⁻¹ • (D.localV v).ρ (D.frob v ^ r.1) (proj v (x_r⁻¹ : H) u.1), by
      have heq : (D.localV v).ρ (D.frob v ^ r.1) (proj v (x_r⁻¹ : H) u.1) =
          proj v ((fiberRepG D H₁ v w)⁻¹ : H) ((D.localV v).ρ (D.frob v ^ r.1) u.1) := by
        rw [h_equiv v (D.frob v ^ r.1) (x_r⁻¹ : H) u.1]; congr 1
        rw [← QuotientGroup.mk_mul]; congr 1; simp [x_r]
      rw [heq, ← map_smul]; exact ⟨_, rfl⟩⟩
  refine ⟨⟨vec, fun k => Subtype.ext <| by
    change (D.localV v).ρ k.1.1 vec.1 = (χ (fiberRepG D H₁ v w * D.toG v k.1.1 * (fiberRepG D H₁ v w)⁻¹) : ℂ) • vec.1
    rw [hχ_conj]; dsimp only [vec]; rw [map_smul, smul_comm]; congr 1
    let k' : D.inertia v := ⟨(D.frob v ^ r.1)⁻¹ * k.1.1 * D.frob v ^ r.1, by
      simpa [mul_assoc] using (D.instNormalI v).conj_mem k.1.1 k.2 (D.frob v ^ r.1)⁻¹⟩
    have hact : k.1.1 * D.frob v ^ r.1 = D.frob v ^ r.1 * k'.1 := by simp [k', mul_assoc]
    have hk'_q : ((D.toG v k'.1 : H) : H ⧸ H₁) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr <| by
        have hc := ‹H₁.Normal›.conj_mem _ (fiberDecomp_toG_mem D H₁ v w k.1) (D.toG v (D.frob v ^ r.1))⁻¹
        simpa [k', map_mul, map_inv, mul_assoc] using hc
    have hχk' : χ (D.toG v k'.1) = χ (D.toG v k.1.1) := by
      simp [k', map_mul, map_inv, mul_assoc]
    calc (D.localV v).ρ k.1.1 ((D.localV v).ρ (D.frob v ^ r.1) (proj v (x_r⁻¹ : H) u.1))
        = (D.localV v).ρ (D.frob v ^ r.1) ((D.localV v).ρ k'.1 (proj v (x_r⁻¹ : H) u.1)) := by
          rw [← LinearMap.comp_apply, orbit_rep_comp, hact, ← orbit_rep_comp, LinearMap.comp_apply]
      _ = (χ (D.toG v k.1.1) : ℂ) • (D.localV v).ρ (D.frob v ^ r.1) (proj v (x_r⁻¹ : H) u.1) := by
          rw [h_equiv v k'.1 (x_r⁻¹ : H) u.1, hk'_q, one_mul, u.2 k', hχk', map_smul, map_smul]⟩, rfl⟩

private noncomputable def orbitCosetPiece {H : Type} [Group H] [Fintype H]
    (D : LocalEulerData H) (H₁ : Subgroup H) [H₁.Normal] (v : D.Place)
    (proj : ∀ v' : D.Place, (H ⧸ H₁) → Module.End ℂ (D.localV v'))
    (h_equiv : ∀ (v' : D.Place) (d : D.Decomp v') (q : H ⧸ H₁) (u : D.localV v'),
      (D.localV v').ρ d (proj v' q u) = proj v' (((D.toG v' d : H) : H ⧸ H₁) * q) ((D.localV v').ρ d u))
    (χ : H →* ℂˣ)
    (y : ∀ w : PlaceFiber D H₁ v, Fin (fiberDeg D H₁ v w) →
      localInvSpace (orbitFactorEuler D H₁ proj h_equiv) ⟨v, w⟩ (oneDimFDRep (χ.comp H₁.subtype)))
    (q : H ⧸ H₁) : D.localV v :=
  let x : H := (cosetRep H₁ q)⁻¹
  let w : PlaceFiber D H₁ v := Quotient.mk (frobCycleSetoid D H₁ v)
    (Quotient.mk (inertDoubleCosetSetoid D H₁ v) x)
  let r := Classical.choose (orbit_cycle_decomp D H₁ v x)
  let k := Classical.choose (Classical.choose_spec (Classical.choose_spec (orbit_cycle_decomp D H₁ v x)))
  let D₁ := orbitFactorEuler D H₁ proj h_equiv
  (χ (fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1) * D.toG v k.1) : ℂ) •
    (D.localV v).ρ (k.1⁻¹ * (D.frob v ^ r.1)⁻¹)
      ((oneDimInvEquiv D₁ (⟨v, w⟩ : D₁.Place) (χ.comp H₁.subtype) (y w r)).1.1)

private lemma orbitCosetPiece_mem {H : Type} [Group H] [Fintype H]
    (D : LocalEulerData H) (H₁ : Subgroup H) [H₁.Normal] (v : D.Place)
    (proj : ∀ v' : D.Place, (H ⧸ H₁) → Module.End ℂ (D.localV v'))
    (h_equiv : ∀ (v' : D.Place) (d : D.Decomp v') (q : H ⧸ H₁) (u : D.localV v'),
      (D.localV v').ρ d (proj v' q u) = proj v' (((D.toG v' d : H) : H ⧸ H₁) * q) ((D.localV v').ρ d u))
    (χ : H →* ℂˣ)
    (y : ∀ w : PlaceFiber D H₁ v, Fin (fiberDeg D H₁ v w) →
      localInvSpace (orbitFactorEuler D H₁ proj h_equiv) ⟨v, w⟩ (oneDimFDRep (χ.comp H₁.subtype)))
    (q : H ⧸ H₁) :
    orbitCosetPiece D H₁ v proj h_equiv χ y q ∈ LinearMap.range (proj v q) := by
  dsimp only [orbitCosetPiece]
  set x : H := (cosetRep H₁ q)⁻¹
  set w : PlaceFiber D H₁ v := Quotient.mk (frobCycleSetoid D H₁ v)
    (Quotient.mk (inertDoubleCosetSetoid D H₁ v) x)
  set r := Classical.choose (orbit_cycle_decomp D H₁ v x)
  set h := Classical.choose (Classical.choose_spec (orbit_cycle_decomp D H₁ v x))
  set k := Classical.choose (Classical.choose_spec (Classical.choose_spec (orbit_cycle_decomp D H₁ v x)))
  have hx : x = (h : H) * (fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1)) * D.toG v k.1 :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (orbit_cycle_decomp D H₁ v x)))
  rcases ((oneDimInvEquiv (orbitFactorEuler D H₁ proj h_equiv) ⟨v, w⟩ (χ.comp H₁.subtype) (y w r)).1).2 with ⟨z, hz⟩
  have hq_eq : (((D.toG v (k.1⁻¹ * (D.frob v ^ r.1)⁻¹) : H) : H ⧸ H₁) *
      (((fiberRepG D H₁ v w)⁻¹ : H) : H ⧸ H₁)) = q := by
    rw [← QuotientGroup.mk_mul, ← cosetRep_mk H₁ q]
    apply QuotientGroup.eq.mpr
    have hxinv : cosetRep H₁ q =
        (D.toG v k.1)⁻¹ * (D.toG v (D.frob v ^ r.1))⁻¹ * (fiberRepG D H₁ v w)⁻¹ * (h : H)⁻¹ := by
      have h1 : cosetRep H₁ q = x⁻¹ := by simp [x]
      have h2 := congrArg Inv.inv hx
      rw [h1, h2]; group
    have hmul : (D.toG v (k.1⁻¹ * (D.frob v ^ r.1)⁻¹) * (fiberRepG D H₁ v w)⁻¹)⁻¹ *
        cosetRep H₁ q = (h : H)⁻¹ := by
      rw [hxinv, map_mul, map_inv, map_inv]; group
    rw [hmul]; exact Subgroup.inv_mem _ h.2
  rw [← hz, h_equiv v (k.1⁻¹ * (D.frob v ^ r.1)⁻¹) _ z, hq_eq, ← map_smul]; exact ⟨_, rfl⟩

private lemma orbitCosetPiece_eval {H : Type} [Group H] [Fintype H]
    (D : LocalEulerData H) (H₁ : Subgroup H) [H₁.Normal] (v : D.Place)
    (proj : ∀ v' : D.Place, (H ⧸ H₁) → Module.End ℂ (D.localV v'))
    (h_equiv : ∀ (v' : D.Place) (d : D.Decomp v') (q : H ⧸ H₁) (u : D.localV v'),
      (D.localV v').ρ d (proj v' q u) = proj v' (((D.toG v' d : H) : H ⧸ H₁) * q) ((D.localV v').ρ d u))
    (χ : H →* ℂˣ)
    (y : ∀ w : PlaceFiber D H₁ v, Fin (fiberDeg D H₁ v w) →
      localInvSpace (orbitFactorEuler D H₁ proj h_equiv) ⟨v, w⟩ (oneDimFDRep (χ.comp H₁.subtype)))
    (w : PlaceFiber D H₁ v) (r : Fin (fiberDeg D H₁ v w)) (h : H) (hh : h ∈ H₁) (k : D.inertia v)
    (q : H ⧸ H₁)
    (hq : q = (((h * (fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1)) * D.toG v k.1)⁻¹ : H) : H ⧸ H₁)) :
    orbitCosetPiece D H₁ v proj h_equiv χ y q =
      (χ (fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1) * D.toG v k.1) : ℂ) •
        (D.localV v).ρ (k.1⁻¹ * (D.frob v ^ r.1)⁻¹)
          ((oneDimInvEquiv (orbitFactorEuler D H₁ proj h_equiv) ⟨v, w⟩ (χ.comp H₁.subtype) (y w r)).1.1) := by
  have hχ_conj : ∀ (g x : H), χ (g * x * g⁻¹) = χ x := fun g x => by
    rw [map_mul, map_mul, map_inv, mul_comm (χ g), mul_assoc, mul_inv_cancel, mul_one]
  dsimp only [orbitCosetPiece]
  set x : H := (cosetRep H₁ q)⁻¹
  set w' : PlaceFiber D H₁ v := Quotient.mk (frobCycleSetoid D H₁ v)
    (Quotient.mk (inertDoubleCosetSetoid D H₁ v) x)
  set r' := Classical.choose (orbit_cycle_decomp D H₁ v x)
  set h' := Classical.choose (Classical.choose_spec (orbit_cycle_decomp D H₁ v x))
  set k' := Classical.choose (Classical.choose_spec (Classical.choose_spec (orbit_cycle_decomp D H₁ v x)))
  have hx' : x = (h' : H) * (fiberRepG D H₁ v w' * D.toG v (D.frob v ^ r'.1)) * D.toG v k'.1 :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (orbit_cycle_decomp D H₁ v x)))
  have hx_rel : ∃ h₀ : H₁,
      x = (h₀ : H) * (fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1)) * D.toG v k.1 := by
    have hq_out : (QuotientGroup.mk (cosetRep H₁ q) : H ⧸ H₁) =
        QuotientGroup.mk ((h * (fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1)) * D.toG v k.1)⁻¹) := by
      rw [cosetRep_mk H₁ q, hq]
    have hmem2 : x * (h * (fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1)) * D.toG v k.1)⁻¹ ∈ H₁ := by
      simpa [x, mul_assoc] using QuotientGroup.eq.mp hq_out
    refine ⟨⟨x * (fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1) * D.toG v k.1)⁻¹, ?_⟩, by group⟩
    have hmul_eq : x * (fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1) * D.toG v k.1)⁻¹ =
        (x * (h * (fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1)) * D.toG v k.1)⁻¹) * h := by group
    rw [hmul_eq]; exact Subgroup.mul_mem _ hmem2 hh
  obtain ⟨h₀, hx0⟩ := hx_rel
  have hw_eq : w' = w := by
    have h1 : Quotient.mk (inertDoubleCosetSetoid D H₁ v) x =
        (frobCosetPerm D H₁ v ^ r.1) (Quotient.out w) := by
      have hout : Quotient.mk (inertDoubleCosetSetoid D H₁ v) (fiberRepG D H₁ v w) = Quotient.out w :=
        Quotient.out_eq (Quotient.out w)
      rw [← hout, frobCosetPerm_pow_mk]
      exact (Quotient.sound (s := inertDoubleCosetSetoid D H₁ v) ⟨h₀, k, hx0⟩).symm
    change Quotient.mk (frobCycleSetoid D H₁ v) (Quotient.mk (inertDoubleCosetSetoid D H₁ v) x) = w
    rw [h1]
    exact (Quotient.sound (s := frobCycleSetoid D H₁ v) ⟨(r.1 : ℤ), by rw [zpow_natCast]⟩).symm.trans
      (Quotient.out_eq w)
  subst hw_eq
  have hr_eq : r' = r := by
    have hcos : (frobCosetPerm D H₁ v ^ r'.1) (Quotient.out w') =
        (frobCosetPerm D H₁ v ^ r.1) (Quotient.out w') := by
      have hout : Quotient.mk (inertDoubleCosetSetoid D H₁ v) (fiberRepG D H₁ v w') = Quotient.out w' :=
        Quotient.out_eq (Quotient.out w')
      rw [← hout, frobCosetPerm_pow_mk, frobCosetPerm_pow_mk]
      refine Quotient.sound (s := inertDoubleCosetSetoid D H₁ v) ⟨h₀⁻¹ * h', k' * k⁻¹, ?_⟩
      have h1 := congrArg (fun z => (h₀ : H)⁻¹ * z * (D.toG v k.1)⁻¹) (hx0.symm.trans hx')
      simpa [map_mul, map_inv, mul_assoc] using h1
    by_contra hne
    have hcontra : ∀ a b : Fin (fiberDeg D H₁ v w'), a.1 < b.1 →
        (frobCosetPerm D H₁ v ^ a.1) (Quotient.out w') =
          (frobCosetPerm D H₁ v ^ b.1) (Quotient.out w') → False := by
      intro a b hab heq_ab
      have hfix_diff : (frobCosetPerm D H₁ v ^ (b.1 - a.1)) (Quotient.out w') = Quotient.out w' := by
        apply (frobCosetPerm D H₁ v ^ a.1).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hab), heq_ab]
      exact Nat.find_min (exists_pos_frob_return D H₁ v (Quotient.out w'))
        (show b.1 - a.1 < fiberDeg D H₁ v w' by omega) ⟨Nat.sub_pos_of_lt hab, hfix_diff⟩
    rcases Nat.lt_or_gt_of_ne (fun hc => hne (Fin.ext hc)) with h1 | h2
    · exact hcontra r' r h1 hcos
    · exact hcontra r r' h2 hcos.symm
  subst hr_eq
  let D₁ := orbitFactorEuler D H₁ proj h_equiv
  let d₀ : D.Decomp v := D.frob v ^ r'.1 * (k'.1 * k.1⁻¹) * (D.frob v ^ r'.1)⁻¹
  have hd₀_H : fiberRepG D H₁ v w' * D.toG v d₀ * (fiberRepG D H₁ v w')⁻¹ = (h'⁻¹ * h₀ : H₁).1 := by
    have h1 := congrArg (fun z => (h' : H)⁻¹ * z * (D.toG v k.1)⁻¹) (hx'.symm.trans hx0)
    have h2 := congrArg (fun z => z * (fiberRepG D H₁ v w' * D.toG v (D.frob v ^ r'.1))⁻¹) h1
    simpa [d₀, map_mul, map_inv, mul_assoc] using h2
  let k₀ : D₁.inertia (⟨v, w'⟩ : D₁.Place) := ⟨⟨d₀, by
    change fiberRepG D H₁ v w' * D.toG v d₀ * (fiberRepG D H₁ v w')⁻¹ ∈ H₁
    rw [hd₀_H]; exact (h'⁻¹ * h₀).2⟩,
    (D.instNormalI v).conj_mem _ (Subgroup.mul_mem _ k'.2 (Subgroup.inv_mem _ k.2)) _⟩
  have hu_inv : (D.localV v).ρ d₀ ((oneDimInvEquiv D₁ ⟨v, w'⟩ (χ.comp H₁.subtype) (y w' r')).1.1) =
      (χ (D.toG v (k'.1 * k.1⁻¹)) : ℂ) • ((oneDimInvEquiv D₁ ⟨v, w'⟩ (χ.comp H₁.subtype) (y w' r')).1.1) := by
    have h0 := congrArg Subtype.val ((oneDimInvEquiv D₁ ⟨v, w'⟩ (χ.comp H₁.subtype) (y w' r')).2 k₀)
    change (D.localV v).ρ d₀ _ = (χ (fiberRepG D H₁ v w' * D.toG v d₀ * (fiberRepG D H₁ v w')⁻¹) : ℂ) • _ at h0
    rw [hχ_conj] at h0
    have hχd0 : χ (D.toG v d₀) = χ (D.toG v (k'.1 * k.1⁻¹)) := by
      simpa [d₀, map_mul, map_inv, mul_assoc] using hχ_conj (D.toG v (D.frob v ^ r'.1)) (D.toG v (k'.1 * k.1⁻¹))
    rwa [hχd0] at h0
  have hact_eq : (D.localV v).ρ (k'.1⁻¹ * (D.frob v ^ r'.1)⁻¹)
      ((D.localV v).ρ d₀ ((oneDimInvEquiv D₁ ⟨v, w'⟩ (χ.comp H₁.subtype) (y w' r')).1.1)) =
      (D.localV v).ρ (k.1⁻¹ * (D.frob v ^ r'.1)⁻¹)
        ((oneDimInvEquiv D₁ ⟨v, w'⟩ (χ.comp H₁.subtype) (y w' r')).1.1) := by
    rw [← LinearMap.comp_apply, orbit_rep_comp]; congr 2; simp [d₀, mul_assoc]
  change (χ (fiberRepG D H₁ v w' * D.toG v (D.frob v ^ r'.1) * D.toG v k'.1) : ℂ) •
      (D.localV v).ρ (k'.1⁻¹ * (D.frob v ^ r'.1)⁻¹) _ = _
  rw [← hact_eq, hu_inv, map_smul, smul_smul]; congr 1
  simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp [(χ (D.toG v k.1)).ne_zero]

private lemma orbit_frob_return_step {H : Type} [Group H] [Fintype H]
    (D : LocalEulerData H) (H₁ : Subgroup H) [H₁.Normal] (v : D.Place)
    (proj : ∀ v' : D.Place, (H ⧸ H₁) → Module.End ℂ (D.localV v'))
    (h_equiv : ∀ (v' : D.Place) (d : D.Decomp v') (q : H ⧸ H₁) (u : D.localV v'),
      (D.localV v').ρ d (proj v' q u) = proj v' (((D.toG v' d : H) : H ⧸ H₁) * q) ((D.localV v').ρ d u))
    (χ : H →* ℂˣ) (u : oneDimInvSub D v χ) (w : PlaceFiber D H₁ v) :
    (χ (fiberRepG D H₁ v w * D.toG v (D.frob v ^ fiberDeg D H₁ v w)) : ℂ)⁻¹ •
      (D.localV v).ρ (D.frob v ^ fiberDeg D H₁ v w)
        (proj v ((fiberRepG D H₁ v w * D.toG v (D.frob v ^ fiberDeg D H₁ v w))⁻¹ : H) u.1) =
    (χ (fiberToH D H₁ v w (fiberFrob D H₁ v w)) : ℂ)⁻¹ •
      (D.localV v).ρ (fiberFrob D H₁ v w).1
        ((χ (fiberRepG D H₁ v w) : ℂ)⁻¹ • proj v ((fiberRepG D H₁ v w)⁻¹ : H) u.1) := by
  set k_w := fiberReturnInert D H₁ v w
  set h_w := fiberToH D H₁ v w (fiberFrob D H₁ v w)
  have hspec : fiberRepG D H₁ v w * D.toG v (D.frob v ^ fiberDeg D H₁ v w) =
      (h_w : H) * fiberRepG D H₁ v w * D.toG v k_w.1 := by
    let h_c : H₁ := Classical.choose (exists_fiberFrob_inertia D H₁ v w)
    have hs : fiberRepG D H₁ v w * D.toG v (D.frob v ^ fiberDeg D H₁ v w) =
        (h_c : H) * fiberRepG D H₁ v w * D.toG v k_w.1 :=
      Classical.choose_spec (Classical.choose_spec (exists_fiberFrob_inertia D H₁ v w))
    have hheq : (h_w : H) = (h_c : H) := by
      change fiberRepG D H₁ v w *
          D.toG v (D.frob v ^ fiberDeg D H₁ v w * (k_w : D.Decomp v)⁻¹) *
          (fiberRepG D H₁ v w)⁻¹ = (h_c : H)
      rw [map_mul, map_inv, ← mul_assoc, hs]; simp [mul_assoc]
    rw [hheq]; exact hs
  have h_op : (D.localV v).ρ (D.frob v ^ fiberDeg D H₁ v w) =
      (D.localV v).ρ (fiberFrob D H₁ v w).1 ∘ₗ (D.localV v).ρ k_w.1 := by
    have hact : D.frob v ^ fiberDeg D H₁ v w = (fiberFrob D H₁ v w).1 * k_w.1 := by
      dsimp only [fiberFrob, k_w]; simp [mul_assoc]
    rw [hact, ← orbit_rep_comp]
  have hq_kw : (((D.toG v k_w.1 : H) : H ⧸ H₁) *
      (((fiberRepG D H₁ v w * D.toG v (D.frob v ^ fiberDeg D H₁ v w))⁻¹ : H) : H ⧸ H₁)) =
      (((fiberRepG D H₁ v w)⁻¹ : H) : H ⧸ H₁) := by
    rw [hspec, ← QuotientGroup.mk_mul]; apply QuotientGroup.eq.mpr
    have hsimp : (D.toG v k_w.1 * ((h_w : H) * fiberRepG D H₁ v w * D.toG v k_w.1)⁻¹)⁻¹ *
        (fiberRepG D H₁ v w)⁻¹ = (h_w : H) := by group
    rw [hsimp]; exact h_w.2
  rw [h_op, LinearMap.comp_apply, h_equiv v k_w.1 _ u.1, hq_kw, u.2 k_w,
    map_smul, map_smul, smul_smul, map_smul, smul_smul]; congr 1
  rw [hspec]; simp only [map_mul, Units.val_mul, mul_inv]
  field_simp [(χ (D.toG v k_w.1)).ne_zero, (χ (h_w : H)).ne_zero, (χ (fiberRepG D H₁ v w)).ne_zero]

private lemma orbit_sum_inertia_inv {H : Type} [Group H] [Fintype H]
    (D : LocalEulerData H) (H₁ : Subgroup H) [H₁.Normal] (v : D.Place)
    (proj : ∀ v' : D.Place, (H ⧸ H₁) → Module.End ℂ (D.localV v'))
    (h_equiv : ∀ (v' : D.Place) (d : D.Decomp v') (q : H ⧸ H₁) (u : D.localV v'),
      (D.localV v').ρ d (proj v' q u) = proj v' (((D.toG v' d : H) : H ⧸ H₁) * q) ((D.localV v').ρ d u))
    (χ : H →* ℂˣ)
    (y : ∀ w : PlaceFiber D H₁ v, Fin (fiberDeg D H₁ v w) →
      localInvSpace (orbitFactorEuler D H₁ proj h_equiv) ⟨v, w⟩ (oneDimFDRep (χ.comp H₁.subtype)))
    (k₀ : D.inertia v) :
    (D.localV v).ρ k₀.1 (∑ q : H ⧸ H₁, orbitCosetPiece D H₁ v proj h_equiv χ y q) =
      (χ (D.toG v k₀.1) : ℂ) • ∑ q : H ⧸ H₁, orbitCosetPiece D H₁ v proj h_equiv χ y q := by
  rw [map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft ((D.toG v k₀.1 : H) : H ⧸ H₁)) _ _ fun q => ?_
  set x : H := (cosetRep H₁ q)⁻¹
  set w : PlaceFiber D H₁ v := Quotient.mk (frobCycleSetoid D H₁ v)
    (Quotient.mk (inertDoubleCosetSetoid D H₁ v) x)
  obtain ⟨r, h, k, hx⟩ := orbit_cycle_decomp D H₁ v x
  have hq1 : q = (((h.1 * (fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1)) * D.toG v k.1)⁻¹ : H) : H ⧸ H₁) := by
    rw [← hx, inv_inv]; exact (cosetRep_mk H₁ q).symm
  have hq2 : (Equiv.mulLeft ((D.toG v k₀.1 : H) : H ⧸ H₁)) q =
      (((h.1 * (fiberRepG D H₁ v w * D.toG v (D.frob v ^ r.1)) * D.toG v (k * k₀⁻¹).1)⁻¹ : H) : H ⧸ H₁) := by
    change ((D.toG v k₀.1 : H) : H ⧸ H₁) * q = _
    rw [hq1, ← QuotientGroup.mk_mul]; congr 1
    simp [map_mul, map_inv, mul_assoc]
  rw [orbitCosetPiece_eval D H₁ v proj h_equiv χ y w r h.1 h.2 k q hq1,
    orbitCosetPiece_eval D H₁ v proj h_equiv χ y w r h.1 h.2 (k * k₀⁻¹) _ hq2,
    map_smul, smul_smul, ← LinearMap.comp_apply, orbit_rep_comp]
  congr 1
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Units.val_mul,
      Units.val_inv_eq_inv_val]; field_simp [(χ (D.toG v k₀.1)).ne_zero]
  · congr 2; simp [Subgroup.coe_mul, mul_assoc]

/-- **Block 1 Theorem 1 (`localEulerFactor_idempotent_orbit_eq_prod`, Step 1 `194–196`):**
Given untwisted `D.Decomp v`-permuted orthogonal projectors `proj v i q` (`q : H ⧸ stabSub i`)
summing to `id` on `D.localV v` BEFORE twisting, proves for every `χ : H →* ℂˣ` and `s : ℂ`:
`localEulerFactor D v (oneDimFDRep χ) s = ∏ i, ∏ w, localEulerFactor (orbitFactorEuler ...) ⟨v, w⟩ (oneDimFDRep (χ|_{stabSub i})) s`. -/
theorem localEulerFactor_idempotent_orbit_eq_prod
    {H : Type} [Group H] [Fintype H]
    (D : LocalEulerData H) {n : ℕ} (stabSub : Fin n → Subgroup H) [∀ i, (stabSub i).Normal]
    (proj : ∀ (v : D.Place) (i : Fin n), (H ⧸ stabSub i) → Module.End ℂ (D.localV v))
    (h_idem : ∀ v i q, proj v i q ∘ₗ proj v i q = proj v i q)
    (h_orth : ∀ v i q j r, (i ≠ j ∨ ¬ HEq q r) → proj v i q ∘ₗ proj v j r = 0)
    (h_sum : ∀ v, (∑ i : Fin n, ∑ q : H ⧸ stabSub i, proj v i q) = LinearMap.id)
    (h_equiv : ∀ (v : D.Place) (d : D.Decomp v) (i : Fin n) (q : H ⧸ stabSub i) (u : D.localV v),
      (D.localV v).ρ d (proj v i q u) =
        proj v i (((D.toG v d : H) : H ⧸ stabSub i) * q) ((D.localV v).ρ d u))
    (v : D.Place) (χ : H →* ℂˣ) (s : ℂ) :
    let D_i : ∀ i : Fin n, LocalEulerData (stabSub i) :=
      fun i => orbitFactorEuler D (stabSub i) (fun v' => proj v' i) (fun v' d q u => h_equiv v' d i q u)
    localEulerFactor D v (oneDimFDRep χ) s =
      ∏ i : Fin n, ∏ w : PlaceFiber D (stabSub i) v,
        localEulerFactor (D_i i) (⟨v, w⟩ : (D_i i).Place) (oneDimFDRep (χ.comp (stabSub i).subtype)) s := by
  intro D_i
  let eDown := oneDimInvEquiv D v χ
  let eUp : ∀ (i : Fin n) (w : PlaceFiber D (stabSub i) v),
      localInvSpace (D_i i) ⟨v, w⟩ (oneDimFDRep (χ.comp (stabSub i).subtype)) ≃ₗ[ℂ]
        oneDimInvSub (D_i i) ⟨v, w⟩ (χ.comp (stabSub i).subtype) :=
    fun i w => oneDimInvEquiv (D_i i) ⟨v, w⟩ (χ.comp (stabSub i).subtype)
  let toBlock : oneDimInvSub D v χ →
      (∀ p : (Σ i : Fin n, PlaceFiber D (stabSub i) v),
        Fin (fiberDeg D (stabSub p.1) v p.2) →
          localInvSpace (D_i p.1) ⟨v, p.2⟩ (oneDimFDRep (χ.comp (stabSub p.1).subtype))) :=
    fun u ⟨i, w⟩ r =>
      (eUp i w).symm (orbit_toBlock_mem D (stabSub i) v (fun v' => proj v' i)
        (fun v' d q u => h_equiv v' d i q u) χ u w r).choose
  have htoBlock_val : ∀ u i w r,
      ((eUp i w (toBlock u ⟨i, w⟩ r)).1).1 =
        (χ (fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ r.1)) : ℂ)⁻¹ •
          (D.localV v).ρ (D.frob v ^ r.1)
            (proj v i ((fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ r.1))⁻¹ : H) u.1) := by
    intro u i w r
    dsimp only [toBlock]; rw [LinearEquiv.apply_symm_apply]
    exact (orbit_toBlock_mem D (stabSub i) v (fun v' => proj v' i)
      (fun v' d q u => h_equiv v' d i q u) χ u w r).choose_spec
  let fromBlock :
      (∀ p : (Σ i : Fin n, PlaceFiber D (stabSub i) v),
        Fin (fiberDeg D (stabSub p.1) v p.2) →
          localInvSpace (D_i p.1) ⟨v, p.2⟩ (oneDimFDRep (χ.comp (stabSub p.1).subtype))) →
      oneDimInvSub D v χ := fun y =>
    ⟨∑ i : Fin n, ∑ q : H ⧸ stabSub i,
      orbitCosetPiece D (stabSub i) v (fun v' => proj v' i) (fun v' d q u => h_equiv v' d i q u) χ
        (fun w r => y ⟨i, w⟩ r) q, fun k₀ => by
      rw [map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ =>
        orbit_sum_inertia_inv D (stabSub i) v (fun v' => proj v' i) (fun v' d q u => h_equiv v' d i q u)
          χ (fun w r => y ⟨i, w⟩ r) k₀⟩
  have hleft : ∀ u, fromBlock (toBlock u) = u := fun u => Subtype.ext <| by
    have hterm : ∀ (i : Fin n) (q : H ⧸ stabSub i),
        orbitCosetPiece D (stabSub i) v (fun v' => proj v' i) (fun v' d q u => h_equiv v' d i q u) χ
          (fun w r => toBlock u ⟨i, w⟩ r) q = proj v i q u.1 := by
      intro i q
      set x : H := (cosetRep (stabSub i) q)⁻¹
      set w : PlaceFiber D (stabSub i) v := Quotient.mk (frobCycleSetoid D (stabSub i) v)
        (Quotient.mk (inertDoubleCosetSetoid D (stabSub i) v) x)
      obtain ⟨r, h, k, hx⟩ := orbit_cycle_decomp D (stabSub i) v x
      have hq1 : q = (((h.1 * (fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ r.1)) * D.toG v k.1)⁻¹ : H) :
          H ⧸ stabSub i) := by rw [← hx, inv_inv]; exact (cosetRep_mk (stabSub i) q).symm
      rw [orbitCosetPiece_eval D (stabSub i) v _ _ χ _ w r h.1 h.2 k q hq1, htoBlock_val,
        map_smul, smul_smul, ← LinearMap.comp_apply, orbit_rep_comp]
      have hmul : k.1⁻¹ * (D.frob v ^ r.1)⁻¹ * D.frob v ^ r.1 = k.1⁻¹ := by simp [mul_assoc]
      have hsc : (χ (fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ r.1) * D.toG v k.1) : ℂ) *
          (χ (fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ r.1)) : ℂ)⁻¹ = (χ (D.toG v k.1) : ℂ) := by
        simp only [map_mul, Units.val_mul]
        field_simp [(χ (fiberRepG D (stabSub i) v w)).ne_zero, (χ (D.toG v (D.frob v ^ r.1))).ne_zero]
      have huk : (D.localV v).ρ k.1⁻¹ u.1 = (χ (D.toG v k.1) : ℂ)⁻¹ • u.1 := by
        simpa [map_inv, Units.val_inv_eq_inv_val] using u.2 k⁻¹
      rw [hmul, hsc, h_equiv v k.1⁻¹ i _ u.1, huk, map_smul, smul_smul,
        mul_inv_cancel₀ (χ (D.toG v k.1)).ne_zero, one_smul]
      congr 2; rw [hq1, ← QuotientGroup.mk_mul]; apply QuotientGroup.eq.mpr
      have hsimp : (D.toG v k.1⁻¹ * (fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ r.1))⁻¹)⁻¹ *
          (h.1 * (fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ r.1)) * D.toG v k.1)⁻¹ = h.1⁻¹ := by
        simp [map_inv]; group
      rw [hsimp]; exact Subgroup.inv_mem _ h.2
    change ∑ i : Fin n, ∑ q : H ⧸ stabSub i, _ = u.1
    simp_rw [hterm]
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun (h_sum v) u.1
  have hright : ∀ y, toBlock (fromBlock y) = y := fun y => funext fun ⟨i₀, w₀⟩ => funext fun r₀ =>
    (eUp i₀ w₀).injective (Subtype.ext (Subtype.ext <| by
      rw [htoBlock_val]
      set x₀ : H := fiberRepG D (stabSub i₀) v w₀ * D.toG v (D.frob v ^ r₀.1)
      set q₀ : H ⧸ stabSub i₀ := QuotientGroup.mk (x₀⁻¹)
      have hps : proj v i₀ q₀ (fromBlock y).1 =
          orbitCosetPiece D (stabSub i₀) v (fun v' => proj v' i₀) (fun v' d q u => h_equiv v' d i₀ q u) χ
            (fun w r => y ⟨i₀, w⟩ r) q₀ := by
        dsimp only [fromBlock]; rw [map_sum, Finset.sum_eq_single i₀]
        · rw [map_sum, Finset.sum_eq_single q₀]
          · rcases orbitCosetPiece_mem D (stabSub i₀) v _ _ χ _ q₀ with ⟨z, hz⟩
            rw [← hz]; exact LinearMap.congr_fun (h_idem v i₀ q₀) z
          · intro q _ hq_ne; rcases orbitCosetPiece_mem D (stabSub i₀) v _ _ χ _ q with ⟨z, hz⟩
            rw [← hz]; exact LinearMap.congr_fun (h_orth v i₀ q₀ i₀ q (Or.inr fun h => hq_ne (eq_of_heq h).symm)) z
          · intro h; exact absurd (Finset.mem_univ q₀) h
        · intro i _ hi_ne; rw [map_sum]; refine Finset.sum_eq_zero fun q _ => ?_
          rcases orbitCosetPiece_mem D (stabSub i) v _ _ χ _ q with ⟨z, hz⟩
          rw [← hz]; exact LinearMap.congr_fun (h_orth v i₀ q₀ i q (Or.inl hi_ne.symm)) z
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hps, orbitCosetPiece_eval D (stabSub i₀) v _ _ χ _ w₀ r₀ 1 (Subgroup.one_mem _) 1 q₀ (by simp [q₀, x₀])]
      simp only [Subgroup.coe_one, map_one, mul_one, inv_one, one_mul, map_smul, smul_smul]
      rw [inv_mul_cancel₀ (χ x₀).ne_zero, one_smul, ← LinearMap.comp_apply, orbit_rep_comp,
        mul_inv_cancel, map_one]; rfl))
  let eLin : localInvSpace D v (oneDimFDRep χ) ≃ₗ[ℂ]
      (∀ p : (Σ i : Fin n, PlaceFiber D (stabSub i) v),
        Fin (fiberDeg D (stabSub p.1) v p.2) →
          localInvSpace (D_i p.1) ⟨v, p.2⟩ (oneDimFDRep (χ.comp (stabSub p.1).subtype))) :=
    eDown.trans
      { toFun := toBlock, invFun := fromBlock
        map_add' := fun u₁ u₂ => funext fun ⟨i, w⟩ => funext fun r =>
          (eUp i w).injective (Subtype.ext (Subtype.ext (by
            change ((eUp i w (toBlock (u₁ + u₂) ⟨i, w⟩ r)).1).1 =
              ((eUp i w (toBlock u₁ ⟨i, w⟩ r)).1).1 + ((eUp i w (toBlock u₂ ⟨i, w⟩ r)).1).1
            rw [htoBlock_val, htoBlock_val, htoBlock_val]
            simp only [Submodule.coe_add, map_add, smul_add])))
        map_smul' := fun c u => funext fun ⟨i, w⟩ => funext fun r =>
          (eUp i w).injective (Subtype.ext (Subtype.ext (by
            have h1 : ((eUp i w (toBlock (c • u) ⟨i, w⟩ r)).1).1 =
                c • ((eUp i w (toBlock u ⟨i, w⟩ r)).1).1 := by
              rw [htoBlock_val, htoBlock_val, SetLike.val_smul, map_smul, map_smul, smul_comm]
            rw [Pi.smul_apply, Pi.smul_apply, RingHom.id_apply, map_smul]
            exact h1)))
        left_inv := hleft, right_inv := hright }
  have hconj : ∀ (x : localInvSpace D v (oneDimFDRep χ)) (p : Σ i : Fin n, PlaceFiber D (stabSub i) v),
      eLin (localFrobEndo D v (oneDimFDRep χ) x) p =
        cyclicShiftEndo (fiberDeg D (stabSub p.1) v p.2)
          (localFrobEndo (D_i p.1) ⟨v, p.2⟩ (oneDimFDRep (χ.comp (stabSub p.1).subtype))) (eLin x p) := by
    intro x ⟨i, w⟩; funext r; apply (eUp i w).injective; apply Subtype.ext; apply Subtype.ext
    dsimp only [eLin, LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      cyclicShiftEndo]
    set u := eDown x
    have hfrob_u : (eDown (localFrobEndo D v (oneDimFDRep χ) x)).1 =
        (χ (D.toG v (D.frob v)) : ℂ)⁻¹ • (D.localV v).ρ (D.frob v) u.1 := oneDimInvEquiv_frob D v χ x
    have hstep_frob : ∀ m : ℕ,
        (D.localV v).ρ (D.frob v ^ m)
          (proj v i ((fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ m))⁻¹ : H)
            ((D.localV v).ρ (D.frob v) u.1)) =
        (D.localV v).ρ (D.frob v ^ (m + 1))
          (proj v i ((fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ (m + 1)))⁻¹ : H) u.1) := by
      intro m
      have h1 := h_equiv v (D.frob v) i
        ((fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ (m + 1)))⁻¹ : H) u.1
      have hq : (((D.toG v (D.frob v) : H) : H ⧸ stabSub i) *
          (((fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ (m + 1)))⁻¹ : H) : H ⧸ stabSub i)) =
          (((fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ m))⁻¹ : H) : H ⧸ stabSub i) := by
        rw [← QuotientGroup.mk_mul]; congr 1; simp [pow_succ, map_mul, mul_assoc]
      rw [hq] at h1; rw [← h1, ← LinearMap.comp_apply, orbit_rep_comp, ← pow_succ]
    by_cases hr : r.1 + 1 < fiberDeg D (stabSub i) v w
    · simp only [hr, ↓reduceDIte]
      rw [htoBlock_val, htoBlock_val, hfrob_u, map_smul, map_smul, smul_smul, hstep_frob r.1]; congr 1
      simp only [pow_succ, map_mul, Units.val_mul, mul_inv]; ring
    · simp only [hr, ↓reduceDIte]
      have hreq : r.1 + 1 = fiberDeg D (stabSub i) v w := by
        have hlt : r.1 < fiberDeg D (stabSub i) v w := r.isLt
        omega
      have hup := oneDimInvEquiv_frob (D_i i) ⟨v, w⟩ (χ.comp (stabSub i).subtype)
        (toBlock u ⟨i, w⟩ ⟨0, NeZero.pos _⟩)
      have hup_val : ((eUp i w (localFrobEndo (D_i i) ⟨v, w⟩ (oneDimFDRep (χ.comp (stabSub i).subtype))
          (toBlock u ⟨i, w⟩ ⟨0, NeZero.pos _⟩))).1).1 =
          (χ (fiberToH D (stabSub i) v w (fiberFrob D (stabSub i) v w)) : ℂ)⁻¹ •
            (D.localV v).ρ (fiberFrob D (stabSub i) v w).1
              ((eUp i w (toBlock u ⟨i, w⟩ ⟨0, NeZero.pos _⟩)).1).1 :=
        congrArg Subtype.val hup
      have hsc_frob : (χ (fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ r.1)) : ℂ)⁻¹ *
          (χ (D.toG v (D.frob v)) : ℂ)⁻¹ =
          (χ (fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ fiberDeg D (stabSub i) v w)) : ℂ)⁻¹ := by
        have hpow : D.frob v ^ fiberDeg D (stabSub i) v w = D.frob v ^ r.1 * D.frob v := by
          rw [← pow_succ, hreq]
        have hmul : fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ fiberDeg D (stabSub i) v w) =
            (fiberRepG D (stabSub i) v w * D.toG v (D.frob v ^ r.1)) * D.toG v (D.frob v) := by
          rw [hpow, map_mul, mul_assoc]
        rw [hmul]; simp only [map_mul, Units.val_mul, mul_inv]
      rw [htoBlock_val, hup_val, htoBlock_val, hfrob_u, map_smul, map_smul, smul_smul,
        hstep_frob r.1, hreq, hsc_frob, pow_zero, map_one, mul_one, map_one, Module.End.one_apply]
      exact orbit_frob_return_step D (stabSub i) v (fun v' => proj v' i)
        (fun v' d q u => h_equiv v' d i q u) χ u w
  have hblk := localEulerFactor_cyclic_block_eq (D.q v) (D.hq v)
    (fun p : (Σ i : Fin n, PlaceFiber D (stabSub i) v) => fiberDeg D (stabSub p.1) v p.2)
    (fun p => localInvSpace (D_i p.1) ⟨v, p.2⟩ (oneDimFDRep (χ.comp (stabSub p.1).subtype)))
    (localFrobEndo D v (oneDimFDRep χ))
    (fun p => localFrobEndo (D_i p.1) ⟨v, p.2⟩ (oneDimFDRep (χ.comp (stabSub p.1).subtype)))
    eLin hconj s
  exact hblk.trans (Fintype.prod_sigma _)

/-! ### Part 2: Same-Place Inflated Direct-Sum Euler Factorization (`IsogenousProductSystem`) -/

/-- **Block 1 Theorem 2 (`localEulerFactor_samePlace_inflate_eq_prod`, `IsogenousProductSystem` `620–637`):**
Given an untwisted `D_tot.Decomp v`-isomorphism `D_tot.localV v ≅ piFDRep (resFDRep (φD i) (D_i i).localV)`
BEFORE twisting, proves for every `ρ : FDRep ℂ G_tot` and `s : ℂ`:
`localEulerFactor D_tot v ρ s = ∏ i, localEulerFactor (D_i i) (w_i i) (resFDRep (πG i) ρ) s`. -/
theorem localEulerFactor_samePlace_inflate_eq_prod
    {ι G_tot : Type} [Fintype ι] [Group G_tot]
    (D_tot : LocalEulerData G_tot)
    (G_i : ι → Type) [∀ i, Group (G_i i)]
    (πG : ∀ i, G_i i →* G_tot)
    (D_i : ∀ i, LocalEulerData (G_i i))
    (v : D_tot.Place) (w_i : ∀ i, (D_i i).Place)
    (hq : ∀ i, (D_i i).q (w_i i) = D_tot.q v)
    (φD : ∀ i, D_tot.Decomp v ≃* (D_i i).Decomp (w_i i))
    (hI : ∀ i d, φD i d ∈ (D_i i).inertia (w_i i) ↔ d ∈ D_tot.inertia v)
    (hF : ∀ i, φD i (D_tot.frob v) = (D_i i).frob (w_i i))
    (hG : ∀ i d, πG i ((D_i i).toG (w_i i) (φD i d)) = D_tot.toG v d)
    (eV : D_tot.localV v ≅ piFDRep fun i : ι => resFDRep (φD i).toMonoidHom ((D_i i).localV (w_i i)))
    (ρ : FDRep ℂ G_tot) (s : ℂ) :
    localEulerFactor D_tot v ρ s =
      ∏ i : ι, localEulerFactor (D_i i) (w_i i) (resFDRep (πG i) ρ) s := by
  let V_i : ι → FDRep ℂ (D_tot.Decomp v) :=
    fun i => resFDRep (φD i).toMonoidHom ((D_i i).localV (w_i i))
  have hsplit := localEulerFactor_piLocalV_eq_prod D_tot v V_i eV ρ s
  refine hsplit.trans (Finset.prod_congr rfl fun i _ => ?_)
  let D_res : LocalEulerData G_tot :=
    { Place := Unit, q := fun _ => D_tot.q v, hq := fun _ => D_tot.hq v,
      Decomp := fun _ => D_tot.Decomp v, inertia := fun _ => D_tot.inertia v,
      frob := fun _ => D_tot.frob v, toG := fun _ => D_tot.toG v, localV := fun _ => V_i i }
  let eT : TensorProduct ℂ (V_i i) (dualFDRep (resFDRep (D_tot.toG v) ρ)) ≃ₗ[ℂ]
      TensorProduct ℂ ((D_i i).localV (w_i i)) (dualFDRep (resFDRep ((D_i i).toG (w_i i)) (resFDRep (πG i) ρ))) :=
    LinearEquiv.refl ℂ _
  have heT_act : ∀ (d : D_tot.Decomp v)
      (t : TensorProduct ℂ (V_i i) (dualFDRep (resFDRep (D_tot.toG v) ρ))),
      eT (TensorProduct.map ((V_i i).ρ d) ((dualFDRep (resFDRep (D_tot.toG v) ρ)).ρ d) t) =
        TensorProduct.map (((D_i i).localV (w_i i)).ρ (φD i d))
          ((dualFDRep (resFDRep ((D_i i).toG (w_i i)) (resFDRep (πG i) ρ))).ρ (φD i d)) (eT t) := by
    intro d t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul u r =>
      change (((D_i i).localV (w_i i)).ρ (φD i d) u) ⊗ₜ[ℂ] _ =
        (((D_i i).localV (w_i i)).ρ (φD i d) u) ⊗ₜ[ℂ] _
      congr 1; apply LinearMap.ext; intro y
      change (dualToLinear (resFDRep (D_tot.toG v) ρ) r) (ρ.ρ (D_tot.toG v d⁻¹) y) =
        (dualToLinear (resFDRep (D_tot.toG v) ρ) r) (ρ.ρ (πG i ((D_i i).toG (w_i i) (φD i d)⁻¹)) y)
      rw [← map_inv (φD i), hG i d⁻¹]
  let eInv : localInvSpace D_res () ρ ≃ₗ[ℂ]
      localInvSpace (D_i i) (w_i i) (resFDRep (πG i) ρ) :=
    { toFun := fun x => ⟨eT x.1, fun k => by
        let d0 : D_tot.inertia v := ⟨(φD i).symm k.1, (hI i _).mp (by simp [k.2])⟩
        have h0 : TensorProduct.map ((V_i i).ρ d0.1) ((dualFDRep (resFDRep (D_tot.toG v) ρ)).ρ d0.1) x.1 = x.1 :=
          x.2 d0
        have h1 := congrArg eT h0
        have h2 := heT_act d0.1 x.1
        simp only [d0, MulEquiv.apply_symm_apply] at h2; exact h2.symm.trans h1⟩
      invFun := fun y => ⟨eT.symm y.1, fun k => by
        change TensorProduct.map ((V_i i).ρ k.1) ((dualFDRep (resFDRep (D_tot.toG v) ρ)).ρ k.1) (eT.symm y.1) =
          eT.symm y.1
        apply eT.injective; rw [heT_act k.1, LinearEquiv.apply_symm_apply]
        exact y.2 ⟨φD i k.1, (hI i k.1).mpr k.2⟩⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun x => Subtype.ext (eT.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eT.apply_symm_apply y.1) }
  have hconj : ∀ x : localInvSpace D_res () ρ,
      eInv (localFrobEndo D_res () ρ x) = localFrobEndo (D_i i) (w_i i) (resFDRep (πG i) ρ) (eInv x) :=
    fun x => Subtype.ext <| by have h := heT_act (D_tot.frob v) x.1; rwa [hF i] at h
  unfold localEulerFactor
  rw [hq i, det_id_sub_smul_conj eInv _ _ hconj]

end BSDArtinCMRM.Proofs
