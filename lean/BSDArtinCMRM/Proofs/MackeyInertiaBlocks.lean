-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Proofs.LocalArtinInduction

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators

/-! ### Mackey Double-Coset & Inertia-Orbit Local Frobenius Block Decomposition (Lemma 2.1(iii), TeX 357–367)

Proves the complete algebraic local Artin-induction chain for arbitrary (possibly infinite) local
Weil / decomposition groups `D` with normal inertia subgroup `I ◁ D`:
1. `dual_indSubgroupFDRep_iso`: `(Ind_H^G τ)^∨ ≅ Ind_H^G (τ^∨)` for any finite group `G`, `H ≤ G`.
2. `tensor_indSubgroupFDRep_iso`: `V ⊗ Ind_H^G W ≅ Ind_H^G (V|_H ⊗ W)` (projection formula).
3. `mackey_res_indSubgroup_equiv`: Mackey double-coset decomposition of
   `(Ind_H^G W)|_D ≃ₗ ⨁_r Ind_{D_r}^D (W^{g_r})` along any homomorphism `φ : D →* G` with double-coset
   representatives `rep : ι → G` for `H \ G / im(φ)`.
4. `inertia_invariants_cyclic_shift_iso`: For any subgroup `D_w ≤ D`, normal `I ◁ D`, Frobenius
   element `Φ ∈ D`, residue degree `f ≥ 1`, and return element `Φ_w ∈ D_w` with `Φ^f = Φ_w * i₀`
   (`i₀ ∈ I`) and unramified coset representatives `Φ^0, ..., Φ^{f-1}` for `D_w \ D / I`, proves
   that evaluation `F ↦ (k ↦ F (Φ^k))` is a `ℂ`-linear equivalence
   `(Ind_{D_w}^D U)^I ≃ₗ (Fin f → U^{I_w})` intertwining `Φ` with `cyclicShiftEndo f (Φ_w |_{U^{I_w}})`.
5. `localEulerFactor_ind_mackey_eq`: Combines (1)–(4) with `localEulerFactor_cyclic_block_eq` to
   deduce `localEulerFactor D_down v (Ind_H^G τ) s = ∏_i det(I - (q_v^{f_i})^{-s} Φ_{w,i} | (V_v|_{D_{w,i}} ⊗ (τ^{g_i})^∨)^{I_{w,i}})⁻¹`
   directly from Mackey and inertia orbits with ZERO assumed local equivalence. -/

/-- Support-on-coset indicator `indicatorCoset H τ g u ∈ indSubmodule H τ`, taking value
`τ.ρ ⟨x * g⁻¹, h⟩ u` when `x * g⁻¹ ∈ H` and `0` otherwise. -/
noncomputable def indicatorCoset {G : Type} [Group G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (τ : FDRep ℂ H) (g : G) (u : τ) :
    indSubmodule H τ :=
  ⟨fun x => if h : x * g⁻¹ ∈ H then τ.ρ ⟨x * g⁻¹, h⟩ u else 0, fun h' x => by
    have hmul : ((h' : G) * x) * g⁻¹ = (h' : G) * (x * g⁻¹) := mul_assoc _ _ _
    by_cases hx : x * g⁻¹ ∈ H
    · have h1 : ((h' : G) * x) * g⁻¹ ∈ H := by rw [hmul]; exact H.mul_mem h'.2 hx
      simp only [h1, hx, ↓reduceDIte]
      have hprod : (⟨((h' : G) * x) * g⁻¹, h1⟩ : H) = h' * ⟨x * g⁻¹, hx⟩ := by
        ext; exact hmul
      rw [hprod, map_mul]; rfl
    · have h1 : ((h' : G) * x) * g⁻¹ ∉ H := by
        intro hc
        rw [hmul] at hc
        have := H.mul_mem (H.inv_mem h'.2) hc
        simp only [inv_mul_cancel_left] at this
        exact hx this
      simp only [h1, hx, ↓reduceDIte, map_zero]⟩

lemma indicatorCoset_add {G : Type} [Group G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (τ : FDRep ℂ H) (g : G) (u v : τ) :
    indicatorCoset H τ g (u + v) = indicatorCoset H τ g u + indicatorCoset H τ g v := by
  ext x
  change (if h : x * g⁻¹ ∈ H then τ.ρ ⟨x * g⁻¹, h⟩ (u + v) else 0) =
    (if h : x * g⁻¹ ∈ H then τ.ρ ⟨x * g⁻¹, h⟩ u else 0) +
    (if h : x * g⁻¹ ∈ H then τ.ρ ⟨x * g⁻¹, h⟩ v else 0)
  split_ifs <;> simp

lemma indicatorCoset_smul {G : Type} [Group G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (τ : FDRep ℂ H) (g : G) (c : ℂ) (u : τ) :
    indicatorCoset H τ g (c • u) = c • indicatorCoset H τ g u := by
  ext x
  change (if h : x * g⁻¹ ∈ H then τ.ρ ⟨x * g⁻¹, h⟩ (c • u) else 0) =
    c • (if h : x * g⁻¹ ∈ H then τ.ρ ⟨x * g⁻¹, h⟩ u else 0)
  split_ifs <;> simp

lemma indicatorCoset_mul_left {G : Type} [Group G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (τ : FDRep ℂ H) (h : H) (g : G) (u : τ) :
    indicatorCoset H τ ((h : G) * g) u = indicatorCoset H τ g (τ.ρ h⁻¹ u) := by
  ext x
  change (if hx : x * ((h : G) * g)⁻¹ ∈ H then τ.ρ ⟨x * ((h : G) * g)⁻¹, hx⟩ u else 0) =
    (if hx : x * g⁻¹ ∈ H then τ.ρ ⟨x * g⁻¹, hx⟩ (τ.ρ h⁻¹ u) else 0)
  have heq : x * ((h : G) * g)⁻¹ = (x * g⁻¹) * (h : G)⁻¹ := by simp [mul_assoc]
  by_cases hx : x * g⁻¹ ∈ H
  · have hx1 : x * ((h : G) * g)⁻¹ ∈ H := by rw [heq]; exact H.mul_mem hx (H.inv_mem h.2)
    simp only [hx, hx1, ↓reduceDIte]
    have hprod : (⟨x * ((h : G) * g)⁻¹, hx1⟩ : H) = ⟨x * g⁻¹, hx⟩ * h⁻¹ := by
      ext; exact heq
    rw [hprod, map_mul]; rfl
  · have hx1 : x * ((h : G) * g)⁻¹ ∉ H := by
      intro hc
      rw [heq] at hc
      have := H.mul_mem hc h.2
      simp only [inv_mul_cancel_right] at this
      exact hx this
    simp only [hx, hx1, ↓reduceDIte]

lemma indSubgroupRep_indicatorCoset {G : Type} [Group G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (τ : FDRep ℂ H) (g₁ g : G) (u : τ) :
    indSubgroupRep H τ g₁ (indicatorCoset H τ g u) = indicatorCoset H τ (g * g₁⁻¹) u := by
  ext x
  change (if h : (x * g₁) * g⁻¹ ∈ H then τ.ρ ⟨(x * g₁) * g⁻¹, h⟩ u else 0) =
    (if h : x * (g * g₁⁻¹)⁻¹ ∈ H then τ.ρ ⟨x * (g * g₁⁻¹)⁻¹, h⟩ u else 0)
  have heq : (x * g₁) * g⁻¹ = x * (g * g₁⁻¹)⁻¹ := by simp [mul_assoc]
  simp only [heq]

lemma sum_indicatorCoset_eq {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (τ : FDRep ℂ H) (F : indSubmodule H τ) :
    ∑ g : G, indicatorCoset H τ g (F.1 g) = (Fintype.card H : ℂ) • F := by
  ext x
  have hval : (∑ g : G, indicatorCoset H τ g (F.1 g)).1 x =
      ∑ g : G, (indicatorCoset H τ g (F.1 g)).1 x := by
    change ((Submodule.subtype (indSubmodule H τ)) (∑ g : G, indicatorCoset H τ g (F.1 g))) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  rw [hval]
  have hterm : ∀ g : G, (indicatorCoset H τ g (F.1 g)).1 x =
      if x * g⁻¹ ∈ H then F.1 x else 0 := by
    intro g
    change (if h : x * g⁻¹ ∈ H then τ.ρ ⟨x * g⁻¹, h⟩ (F.1 g) else 0) = _
    split_ifs with h
    · have hxg : (⟨x * g⁻¹, h⟩ : H).1 * g = x := by simp
      have hF := F.2 ⟨x * g⁻¹, h⟩ g
      rw [hxg] at hF
      exact hF.symm
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hcard : (Finset.univ.filter fun g : G => x * g⁻¹ ∈ H).card = Fintype.card H := by
    refine Finset.card_bij (fun g hg => (⟨x * g⁻¹, (Finset.mem_filter.mp hg).2⟩ : H))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro g₁ _ g₂ _ heq
      have h1 : x * g₁⁻¹ = x * g₂⁻¹ := congrArg Subtype.val heq
      exact inv_injective (mul_left_cancel h1)
    · intro h _
      refine ⟨(h : G)⁻¹ * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp
      · ext; simp
  rw [hcard, ← Nat.cast_smul_eq_nsmul ℂ]
  rfl

/-- Underlying `ℂ`-linear equivalence `(Ind_H^G τ)^∨ ≃ₗ[ℂ] Ind_H^G (τ^∨)` for a finite group `G`. -/
noncomputable def dual_indSubgroupFDRep_equiv {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (τ : FDRep ℂ H) :
    (dualFDRep (indSubgroupFDRep H τ) : Type) ≃ₗ[ℂ]
      (indSubgroupFDRep H (dualFDRep τ) : Type) := by
  classical
  have hH_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let dG := dualToLinear (indSubgroupFDRep H τ)
  let dH := dualToLinear τ
  let toFun : Module.Dual ℂ (indSubmodule H τ) →ₗ[ℂ] indSubmodule H (dualFDRep τ) :=
    { toFun := fun φ =>
        ⟨fun g =>
          dH.symm
            { toFun := fun u => φ (indicatorCoset H τ g u)
              map_add' := fun u v => by rw [indicatorCoset_add, map_add]
              map_smul' := fun c u => by rw [indicatorCoset_smul, map_smul]; rfl },
          fun h g => by
            apply dH.injective
            apply LinearMap.ext; intro u
            change φ (indicatorCoset H τ ((h : G) * g) u) = φ (indicatorCoset H τ g (τ.ρ h⁻¹ u))
            rw [indicatorCoset_mul_left]⟩
      map_add' := fun φ₁ φ₂ => by
        apply Subtype.ext; funext g; apply dH.injective; apply LinearMap.ext; intro u; rfl
      map_smul' := fun c φ => by
        apply Subtype.ext; funext g; apply dH.injective; apply LinearMap.ext; intro u; rfl }
  let invFun : indSubmodule H (dualFDRep τ) →ₗ[ℂ] Module.Dual ℂ (indSubmodule H τ) :=
    { toFun := fun ψ =>
        { toFun := fun F => (Fintype.card H : ℂ)⁻¹ * ∑ g : G, dH (ψ.1 g) (F.1 g)
          map_add' := fun F₁ F₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib, mul_add]
          map_smul' := fun c F => by
            simp only [SetLike.val_smul, Pi.smul_apply, map_smul, smul_eq_mul,
              ← Finset.mul_sum, RingHom.id_apply]
            ring }
      map_add' := fun ψ₁ ψ₂ => by
        apply LinearMap.ext; intro F
        change (Fintype.card H : ℂ)⁻¹ * ∑ g : G, (dH (ψ₁.1 g) (F.1 g) + dH (ψ₂.1 g) (F.1 g)) =
          (Fintype.card H : ℂ)⁻¹ * ∑ g : G, dH (ψ₁.1 g) (F.1 g) +
          (Fintype.card H : ℂ)⁻¹ * ∑ g : G, dH (ψ₂.1 g) (F.1 g)
        rw [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c ψ => by
        apply LinearMap.ext; intro F
        change (Fintype.card H : ℂ)⁻¹ * ∑ g : G, c * dH (ψ.1 g) (F.1 g) =
          c * ((Fintype.card H : ℂ)⁻¹ * ∑ g : G, dH (ψ.1 g) (F.1 g))
        rw [← Finset.mul_sum]; ring }
  have hleft : ∀ φ, invFun (toFun φ) = φ := by
    intro φ
    apply LinearMap.ext; intro F
    change (Fintype.card H : ℂ)⁻¹ * ∑ g : G, φ (indicatorCoset H τ g (F.1 g)) = φ F
    rw [← map_sum, sum_indicatorCoset_eq, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hH_ne]
  have hright : ∀ ψ, toFun (invFun ψ) = ψ := by
    intro ψ
    apply Subtype.ext; funext g; apply dH.injective; apply LinearMap.ext; intro u
    change (Fintype.card H : ℂ)⁻¹ * ∑ x : G, dH (ψ.1 x) ((indicatorCoset H τ g u).1 x) =
      dH (ψ.1 g) u
    have hterm : ∀ x : G, dH (ψ.1 x) ((indicatorCoset H τ g u).1 x) =
        if x * g⁻¹ ∈ H then dH (ψ.1 g) u else 0 := by
      intro x
      change dH (ψ.1 x) (if h : x * g⁻¹ ∈ H then τ.ρ ⟨x * g⁻¹, h⟩ u else 0) = _
      split_ifs with h
      · have hxg : (⟨x * g⁻¹, h⟩ : H).1 * g = x := by simp
        have hψ := ψ.2 ⟨x * g⁻¹, h⟩ g
        rw [hxg] at hψ
        have := LinearMap.congr_fun (congrArg dH hψ) (τ.ρ ⟨x * g⁻¹, h⟩ u)
        rw [this]
        change dH (ψ.1 g) (τ.ρ (⟨x * g⁻¹, h⟩⁻¹ : H) (τ.ρ ⟨x * g⁻¹, h⟩ u)) = dH (ψ.1 g) u
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      · exact map_zero (dH (ψ.1 x))
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hcard : (Finset.univ.filter fun x : G => x * g⁻¹ ∈ H).card = Fintype.card H := by
      refine Finset.card_bij (fun x hx => (⟨x * g⁻¹, (Finset.mem_filter.mp hx).2⟩ : H))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x₁ _ x₂ _ heq
        exact mul_right_cancel (congrArg Subtype.val heq)
      · intro h _
        refine ⟨(h : G) * g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp
        · ext; simp
    rw [hcard, nsmul_eq_mul, inv_mul_cancel_left₀ hH_ne]
  let eCore : Module.Dual ℂ (indSubmodule H τ) ≃ₗ[ℂ] indSubmodule H (dualFDRep τ) :=
    { toFun := toFun
      invFun := invFun
      map_add' := toFun.map_add
      map_smul' := toFun.map_smul
      left_inv := hleft
      right_inv := hright }
  exact dG.trans eCore

lemma dual_indSubgroupFDRep_equiv_comm {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (τ : FDRep ℂ H) (g₁ : G) (φ : dualFDRep (indSubgroupFDRep H τ)) :
    dual_indSubgroupFDRep_equiv H τ ((dualFDRep (indSubgroupFDRep H τ)).ρ g₁ φ) =
      (indSubgroupFDRep H (dualFDRep τ)).ρ g₁ (dual_indSubgroupFDRep_equiv H τ φ) := by
  classical
  apply Subtype.ext; funext g
  apply (dualToLinear τ).injective; apply LinearMap.ext; intro u
  change (dualToLinear (indSubgroupFDRep H τ) φ)
      (indSubgroupRep H τ g₁⁻¹ (indicatorCoset H τ g u)) =
    (dualToLinear (indSubgroupFDRep H τ) φ) (indicatorCoset H τ (g * g₁) u)
  rw [indSubgroupRep_indicatorCoset, inv_inv]

/-- **Dual of Induced Representation (`(Ind_H^G τ)^∨ ≅ Ind_H^G (τ^∨)`):**
Canonical `FDRep ℂ G` isomorphism for any finite group `G`, subgroup `H ≤ G`, and `τ : FDRep ℂ H`. -/
noncomputable def dual_indSubgroupFDRep_iso {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (τ : FDRep ℂ H) :
    dualFDRep (indSubgroupFDRep H τ) ≅ indSubgroupFDRep H (dualFDRep τ) :=
  mkFDRepIso (dual_indSubgroupFDRep_equiv H τ) (dual_indSubgroupFDRep_equiv_comm H τ)

/-- **Projection Formula (`V ⊗ Ind_H^G W ≅ Ind_H^G (V|_H ⊗ W)`):**
Canonical `FDRep ℂ G` isomorphism for any finite group `G`, subgroup `H ≤ G`, `V : FDRep ℂ G`,
and `W : FDRep ℂ H`. -/
noncomputable def tensor_indSubgroupFDRep_iso {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (V : FDRep ℂ G) (W : FDRep ℂ H) :
    tensorFDRep V (indSubgroupFDRep H W) ≅
      indSubgroupFDRep H (tensorFDRep (resFDRep H.subtype V) W) := by
  classical
  have hH_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let rV := resToCarrier H.subtype V
  let toFun : TensorProduct ℂ V (indSubmodule H W) →ₗ[ℂ]
      indSubmodule H (tensorFDRep (resFDRep H.subtype V) W) :=
    TensorProduct.lift
      { toFun := fun v =>
          { toFun := fun F =>
              ⟨fun g => rV.symm (V.ρ g v) ⊗ₜ[ℂ] F.1 g, fun h g => by
                change rV.symm (V.ρ ((h : G) * g) v) ⊗ₜ[ℂ] F.1 ((h : G) * g) =
                  rV.symm (V.ρ (h : G) (V.ρ g v)) ⊗ₜ[ℂ] W.ρ h (F.1 g)
                rw [F.2 h g, map_mul]; rfl⟩
            map_add' := fun F₁ F₂ => by
              apply Subtype.ext; funext g
              change rV.symm (V.ρ g v) ⊗ₜ[ℂ] (F₁.1 g + F₂.1 g) =
                rV.symm (V.ρ g v) ⊗ₜ[ℂ] F₁.1 g + rV.symm (V.ρ g v) ⊗ₜ[ℂ] F₂.1 g
              rw [TensorProduct.tmul_add]
            map_smul' := fun c F => by
              apply Subtype.ext; funext g
              change rV.symm (V.ρ g v) ⊗ₜ[ℂ] (c • F.1 g) =
                c • (rV.symm (V.ρ g v) ⊗ₜ[ℂ] F.1 g)
              rw [TensorProduct.tmul_smul] }
        map_add' := fun v₁ v₂ => by
          apply LinearMap.ext; intro F; apply Subtype.ext; funext g
          change rV.symm (V.ρ g (v₁ + v₂)) ⊗ₜ[ℂ] F.1 g =
            rV.symm (V.ρ g v₁) ⊗ₜ[ℂ] F.1 g + rV.symm (V.ρ g v₂) ⊗ₜ[ℂ] F.1 g
          rw [map_add, map_add, TensorProduct.add_tmul]
        map_smul' := fun c v => by
          apply LinearMap.ext; intro F; apply Subtype.ext; funext g
          change rV.symm (V.ρ g (c • v)) ⊗ₜ[ℂ] F.1 g =
            c • (rV.symm (V.ρ g v) ⊗ₜ[ℂ] F.1 g)
          rw [map_smul, map_smul, TensorProduct.smul_tmul'] }
  let termMap (g : G) : TensorProduct ℂ (resFDRep H.subtype V) W →ₗ[ℂ]
      TensorProduct ℂ V (indSubmodule H W) :=
    TensorProduct.lift
      { toFun := fun v =>
          { toFun := fun w => V.ρ g⁻¹ (rV v) ⊗ₜ[ℂ] indicatorCoset H W g w
            map_add' := fun w₁ w₂ => by rw [indicatorCoset_add, TensorProduct.tmul_add]
            map_smul' := fun c w => by rw [indicatorCoset_smul, TensorProduct.tmul_smul]; rfl }
        map_add' := fun v₁ v₂ => by
          apply LinearMap.ext; intro w
          change V.ρ g⁻¹ (rV (v₁ + v₂)) ⊗ₜ[ℂ] indicatorCoset H W g w =
            V.ρ g⁻¹ (rV v₁) ⊗ₜ[ℂ] indicatorCoset H W g w +
            V.ρ g⁻¹ (rV v₂) ⊗ₜ[ℂ] indicatorCoset H W g w
          rw [map_add, map_add, TensorProduct.add_tmul]
        map_smul' := fun c v => by
          apply LinearMap.ext; intro w
          change V.ρ g⁻¹ (rV (c • v)) ⊗ₜ[ℂ] indicatorCoset H W g w =
            c • (V.ρ g⁻¹ (rV v) ⊗ₜ[ℂ] indicatorCoset H W g w)
          rw [map_smul, map_smul, TensorProduct.smul_tmul'] }
  let invFun : indSubmodule H (tensorFDRep (resFDRep H.subtype V) W) →ₗ[ℂ]
      TensorProduct ℂ V (indSubmodule H W) :=
    { toFun := fun F => (Fintype.card H : ℂ)⁻¹ • ∑ g : G, termMap g (F.1 g)
      map_add' := fun F₁ F₂ => by
        have hsum : ∀ g : G, termMap g ((F₁ + F₂).1 g) = termMap g (F₁.1 g) + termMap g (F₂.1 g) :=
          fun g => map_add (termMap g) (F₁.1 g) (F₂.1 g)
        simp_rw [hsum, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c F => by
        have hsum : ∀ g : G, termMap g ((c • F).1 g) = c • termMap g (F.1 g) :=
          fun g => map_smul (termMap g) c (F.1 g)
        change (Fintype.card H : ℂ)⁻¹ • ∑ g : G, termMap g ((c • F).1 g) =
          c • ((Fintype.card H : ℂ)⁻¹ • ∑ g : G, termMap g (F.1 g))
        simp_rw [hsum, ← Finset.smul_sum, smul_comm c] }
  have hleft : ∀ z, invFun (toFun z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul v F =>
      change (Fintype.card H : ℂ)⁻¹ •
        ∑ g : G, V.ρ g⁻¹ (V.ρ g v) ⊗ₜ[ℂ] indicatorCoset H W g (F.1 g) = v ⊗ₜ[ℂ] F
      have hsimpl : ∀ g : G, V.ρ g⁻¹ (V.ρ g v) = v := fun g => by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      simp_rw [hsimpl]
      rw [← TensorProduct.tmul_sum, sum_indicatorCoset_eq, TensorProduct.tmul_smul,
        smul_smul, inv_mul_cancel₀ hH_ne, one_smul]
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hright : ∀ F, toFun (invFun F) = F := by
    intro F
    apply Subtype.ext; funext x
    have hval : (toFun (invFun F)).1 x =
        (Fintype.card H : ℂ)⁻¹ • ∑ g : G, (toFun (termMap g (F.1 g))).1 x := by
      change (toFun ((Fintype.card H : ℂ)⁻¹ • ∑ g : G, termMap g (F.1 g))).1 x = _
      rw [map_smul, map_sum]
      change (Fintype.card H : ℂ)⁻¹ •
        ((Submodule.subtype _) (∑ g : G, toFun (termMap g (F.1 g)))) x = _
      rw [map_sum, Finset.sum_apply]; rfl
    rw [hval]
    have hterm : ∀ g : G, (toFun (termMap g (F.1 g))).1 x =
        if x * g⁻¹ ∈ H then F.1 x else 0 := by
      intro g
      have hgen : ∀ t : TensorProduct ℂ (resFDRep H.subtype V) W,
          (toFun (termMap g t)).1 x =
            if h : x * g⁻¹ ∈ H then
              (tensorRep (resFDRep H.subtype V) W ⟨x * g⁻¹, h⟩) t
            else 0 := by
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul v w =>
          change rV.symm (V.ρ x (V.ρ g⁻¹ (rV v))) ⊗ₜ[ℂ] (indicatorCoset H W g w).1 x = _
          change rV.symm (V.ρ x (V.ρ g⁻¹ (rV v))) ⊗ₜ[ℂ]
            (if h : x * g⁻¹ ∈ H then W.ρ ⟨x * g⁻¹, h⟩ w else 0) = _
          split_ifs with h
          · rw [← Module.End.mul_apply, ← map_mul]; rfl
          · rw [TensorProduct.tmul_zero]
        | add t₁ t₂ h₁ h₂ =>
          rw [map_add, map_add]
          change (toFun (termMap g t₁)).1 x + (toFun (termMap g t₂)).1 x = _
          rw [h₁, h₂]
          split_ifs with h
          · exact (map_add _ t₁ t₂).symm
          · exact add_zero (0 : TensorProduct ℂ (resFDRep H.subtype V) W)
      rw [hgen (F.1 g)]
      split_ifs with h
      · have hxg : (⟨x * g⁻¹, h⟩ : H).1 * g = x := by simp
        have hF := F.2 ⟨x * g⁻¹, h⟩ g
        rw [hxg] at hF
        exact hF.symm
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hcard : (Finset.univ.filter fun g : G => x * g⁻¹ ∈ H).card = Fintype.card H := by
      refine Finset.card_bij (fun g hg => (⟨x * g⁻¹, (Finset.mem_filter.mp hg).2⟩ : H))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro g₁ _ g₂ _ heq
        exact inv_injective (mul_left_cancel (congrArg Subtype.val heq))
      · intro h _
        refine ⟨(h : G)⁻¹ * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp
        · ext; simp
    rw [hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hH_ne, one_smul]
  let eLin : (tensorFDRep V (indSubgroupFDRep H W) : Type) ≃ₗ[ℂ]
      (indSubgroupFDRep H (tensorFDRep (resFDRep H.subtype V) W) : Type) :=
    { toFun := toFun
      invFun := invFun
      map_add' := toFun.map_add
      map_smul' := toFun.map_smul
      left_inv := hleft
      right_inv := hright }
  refine mkFDRepIso eLin (fun g₁ z => ?_)
  have hlin : (eLin.toLinearMap ∘ₗ (tensorFDRep V (indSubgroupFDRep H W)).ρ g₁) =
      ((indSubgroupFDRep H (tensorFDRep (resFDRep H.subtype V) W)).ρ g₁ ∘ₗ eLin.toLinearMap) := by
    apply TensorProduct.ext'
    intro v F
    apply Subtype.ext; funext x
    change rV.symm (V.ρ x (V.ρ g₁ v)) ⊗ₜ[ℂ] F.1 (x * g₁) =
      rV.symm (V.ρ (x * g₁) v) ⊗ₜ[ℂ] F.1 (x * g₁)
    rw [map_mul]; rfl
  exact LinearMap.congr_fun hlin z

/-- **Mackey Double-Coset Decomposition for Arbitrary (Possibly Infinite) Local Group `D`:**
Given `φ : D →* G`, `H ≤ G`, `W : FDRep ℂ H`, and a complete system of double-coset representatives
`rep : ι → G` for `H \ G / im(φ)`, proves a `D`-equivariant `ℂ`-linear isomorphism
`indSubmodule H W ≃ₗ[ℂ] ∀ i : ι, indSubmodule (mackeySubgroup φ H (rep i)) (mackeyConjFDRep φ H W (rep i))`. -/
noncomputable def mackey_res_indSubgroup_equiv {D G ι : Type} [Group D] [Group G]
    (φ : D →* G) (H : Subgroup G) (W : FDRep ℂ H)
    (rep : ι → G)
    (hcoset : ∀ g : G, ∃! i : ι, ∃ h : H, ∃ d : D, g = (h : G) * rep i * φ d) :
    indSubmodule H W ≃ₗ[ℂ]
      (∀ i : ι, indSubmodule (mackeySubgroup φ H (rep i)) (mackeyConjFDRep φ H W (rep i))) := by
  classical
  let toFun : indSubmodule H W →
      (∀ i : ι, indSubmodule (mackeySubgroup φ H (rep i)) (mackeyConjFDRep φ H W (rep i))) :=
    fun F i =>
      ⟨fun d => F.1 (rep i * φ d), fun d₀ d => by
        have heq : rep i * φ (d₀.1 * d) = (rep i * φ d₀.1 * (rep i)⁻¹) * (rep i * φ d) := by
          simp [map_mul, mul_assoc]
        change F.1 (rep i * φ (d₀.1 * d)) = W.ρ ⟨rep i * φ d₀.1 * (rep i)⁻¹, d₀.2⟩ (F.1 (rep i * φ d))
        rw [heq]
        exact F.2 ⟨rep i * φ d₀.1 * (rep i)⁻¹, d₀.2⟩ (rep i * φ d)⟩
  have hwd : ∀ (f : ∀ i : ι,
        indSubmodule (mackeySubgroup φ H (rep i)) (mackeyConjFDRep φ H W (rep i)))
      (i : ι) (h₁ h₂ : H) (d₁ d₂ : D),
      (h₁ : G) * rep i * φ d₁ = (h₂ : G) * rep i * φ d₂ →
      W.ρ h₁ ((f i).1 d₁ : W) = W.ρ h₂ ((f i).1 d₂ : W) := by
    intro f i h₁ h₂ d₁ d₂ heq
    have hconj : rep i * φ (d₁ * d₂⁻¹) * (rep i)⁻¹ = (h₁ : G)⁻¹ * (h₂ : G) := by
      have h4 : rep i * φ d₁ = ((h₁ : G)⁻¹ * (h₂ : G)) * (rep i * φ d₂) := by
        calc rep i * φ d₁
            = (h₁ : G)⁻¹ * ((h₁ : G) * rep i * φ d₁) := by group
          _ = (h₁ : G)⁻¹ * ((h₂ : G) * rep i * φ d₂) := by rw [heq]
          _ = ((h₁ : G)⁻¹ * (h₂ : G)) * (rep i * φ d₂) := by group
      have h5 : rep i * φ d₁ * (φ d₂)⁻¹ * (rep i)⁻¹ = (h₁ : G)⁻¹ * (h₂ : G) := by
        rw [h4]; group
      simpa [map_mul, map_inv, mul_assoc] using h5
    have hmem : rep i * φ (d₁ * d₂⁻¹) * (rep i)⁻¹ ∈ H := by
      rw [hconj]
      exact H.mul_mem (H.inv_mem h₁.2) h₂.2
    let d₀ : mackeySubgroup φ H (rep i) := ⟨d₁ * d₂⁻¹, hmem⟩
    have hd1 : d₁ = d₀.1 * d₂ := by simp [d₀]
    let w : W := (f i).1 d₂
    have hf : ((f i).1 d₁ : W) = W.ρ ⟨rep i * φ d₀.1 * (rep i)⁻¹, d₀.2⟩ w := by
      have := (f i).2 d₀ d₂
      rw [← hd1] at this
      exact this
    have hprod : (⟨rep i * φ d₀.1 * (rep i)⁻¹, d₀.2⟩ : H) = h₁⁻¹ * h₂ := by
      ext; exact hconj
    change W.ρ h₁ ((f i).1 d₁ : W) = W.ρ h₂ w
    rw [hf, hprod, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  let evalInv (f : ∀ i : ι,
      indSubmodule (mackeySubgroup φ H (rep i)) (mackeyConjFDRep φ H W (rep i))) (g : G) : W :=
    let i := (hcoset g).choose
    let hex := (hcoset g).choose_spec.1
    let h := hex.choose
    let d := hex.choose_spec.choose
    W.ρ h ((f i).1 d : W)
  have hevalInv_eq : ∀ f i (h : H) (d : D),
      evalInv f ((h : G) * rep i * φ d) = W.ρ h ((f i).1 d : W) := by
    intro f i h d
    dsimp only [evalInv]
    set g := (h : G) * rep i * φ d
    have hi_eq : (hcoset g).choose = i :=
      (hcoset g).choose_spec.2 i ⟨h, d, rfl⟩ |>.symm
    have hstep : ∀ (j : ι) (hj : j = i) (h' : H) (d' : D),
        g = (h' : G) * rep j * φ d' → W.ρ h' ((f j).1 d' : W) = W.ρ h ((f i).1 d : W) := by
      intro j hj h' d' hspec
      subst hj
      exact hwd f j h' h d' d hspec.symm
    exact hstep (hcoset g).choose hi_eq
      (hcoset g).choose_spec.1.choose (hcoset g).choose_spec.1.choose_spec.choose
      (hcoset g).choose_spec.1.choose_spec.choose_spec
  let invFun : (∀ i : ι,
        indSubmodule (mackeySubgroup φ H (rep i)) (mackeyConjFDRep φ H W (rep i))) →
      indSubmodule H W := fun f =>
    ⟨evalInv f, fun h' g => by
      obtain ⟨i, ⟨h, d, hg⟩, _⟩ := hcoset g
      rw [hg]
      have hmul : (h' : G) * ((h : G) * rep i * φ d) = ((h' * h : H) : G) * rep i * φ d := by
        simp [mul_assoc]
      rw [hmul, hevalInv_eq f i (h' * h) d, hevalInv_eq f i h d, map_mul]
      rfl⟩
  exact
    { toFun := toFun
      invFun := invFun
      map_add' := fun F₁ F₂ => by ext i d; rfl
      map_smul' := fun c F => by ext i d; rfl
      left_inv := fun F => by
        ext g
        obtain ⟨i, ⟨h, d, hg⟩, _⟩ := hcoset g
        change evalInv (toFun F) g = F.1 g
        rw [hg, hevalInv_eq (toFun F) i h d]
        change W.ρ h (F.1 (rep i * φ d)) = F.1 ((h : G) * rep i * φ d)
        simpa [mul_assoc] using (F.2 h (rep i * φ d)).symm
      right_inv := fun f => by
        ext i d
        change evalInv f (rep i * φ d) = (f i).1 d
        have h1 : rep i * φ d = ((1 : H) : G) * rep i * φ d := by simp
        rw [h1, hevalInv_eq f i 1 d, map_one]; rfl }

lemma mackey_res_indSubgroup_equiv_apply {D G ι : Type} [Group D] [Group G]
    (φ : D →* G) (H : Subgroup G) (W : FDRep ℂ H)
    (rep : ι → G)
    (hcoset : ∀ g : G, ∃! i : ι, ∃ h : H, ∃ d : D, g = (h : G) * rep i * φ d)
    (d₁ : D) (F : indSubmodule H W) (i : ι) :
    mackey_res_indSubgroup_equiv φ H W rep hcoset (indSubgroupRep H W (φ d₁) F) i =
      indSubgroupRep (mackeySubgroup φ H (rep i)) (mackeyConjFDRep φ H W (rep i)) d₁
        (mackey_res_indSubgroup_equiv φ H W rep hcoset F i) := by
  ext d
  change F.1 (rep i * φ d * φ d₁) = F.1 (rep i * φ (d * d₁))
  rw [map_mul, mul_assoc]

/-- **Inertia-Orbit Cyclic Frobenius Block Isomorphism (`TeX 361–367`):**
For ANY (possibly infinite) local Weil group `D` with normal inertia subgroup `I ◁ D`, subgroup
`D_w ≤ D`, Frobenius element `Φ ∈ D`, residue degree `f ≥ 1`, and unramified coset representatives
`Φ^0, ..., Φ^{f-1}` for `D_w \ D / I`:
evaluation `F ↦ (k ↦ F (Φ^k))` is a `ℂ`-linear equivalence
`(Ind_{D_w}^D U)^I ≃ₗ[ℂ] (Fin f → U^{I_w})` (where `I_w = I.comap D_w.subtype`). -/
noncomputable def inertia_invariants_cyclic_shift_iso
    {D : Type} [Group D] (I : Subgroup D) [I.Normal] (D_w : Subgroup D)
    (Φ : D) (f : ℕ) [NeZero f] (U : FDRep ℂ D_w)
    (hcoset : ∀ d : D, ∃! k : Fin f, ∃ h : D_w, ∃ i : I, d = (h : D) * Φ ^ k.val * (i : D)) :
    Representation.invariants ((indSubgroupRep D_w U).comp I.subtype) ≃ₗ[ℂ]
      (Fin f → Representation.invariants (U.ρ.comp (I.comap D_w.subtype).subtype)) := by
  classical
  let I_w : Subgroup D_w := I.comap D_w.subtype
  let toFun : Representation.invariants ((indSubgroupRep D_w U).comp I.subtype) →
      (Fin f → Representation.invariants (U.ρ.comp I_w.subtype)) := fun F k =>
    ⟨F.1.1 (Φ ^ k.val), fun iw => by
      have hconj_mem : (Φ ^ k.val)⁻¹ * (iw.1 : D) * Φ ^ k.val ∈ I := by
        simpa [mul_assoc] using ‹I.Normal›.conj_mem (iw.1 : D) iw.2 (Φ ^ k.val)⁻¹
      have hF_inv := congrArg (fun G : indSubmodule D_w U => G.1 (Φ ^ k.val))
        (F.2 ⟨(Φ ^ k.val)⁻¹ * (iw.1 : D) * Φ ^ k.val, hconj_mem⟩)
      change U.ρ iw.1 (F.1.1 (Φ ^ k.val)) = F.1.1 (Φ ^ k.val)
      have h1 : U.ρ iw.1 (F.1.1 (Φ ^ k.val)) = F.1.1 ((iw.1 : D) * Φ ^ k.val) :=
        (F.1.2 iw.1 (Φ ^ k.val)).symm
      rw [h1]
      have h2 : (iw.1 : D) * Φ ^ k.val = Φ ^ k.val * ((Φ ^ k.val)⁻¹ * (iw.1 : D) * Φ ^ k.val) := by
        group
      rw [h2]
      exact hF_inv⟩
  have hwd : ∀ (v : Fin f → Representation.invariants (U.ρ.comp I_w.subtype))
      (k : Fin f) (h₁ h₂ : D_w) (i₁ i₂ : I),
      (h₁ : D) * Φ ^ k.val * (i₁ : D) = (h₂ : D) * Φ ^ k.val * (i₂ : D) →
      U.ρ h₁ (v k).1 = U.ρ h₂ (v k).1 := by
    intro v k h₁ h₂ i₁ i₂ heq
    have hconj : ((h₂⁻¹ * h₁ : D_w) : D) = Φ ^ k.val * ((i₂ * i₁⁻¹ : I) : D) * (Φ ^ k.val)⁻¹ := by
      have h3 : (h₁ : D) * (Φ ^ k.val * (i₁ : D)) = (h₂ : D) * (Φ ^ k.val * (i₂ : D)) := by
        simpa [mul_assoc] using heq
      have h4 : (h₂ : D)⁻¹ * (h₁ : D) * (Φ ^ k.val * (i₁ : D)) = Φ ^ k.val * (i₂ : D) := by
        rw [mul_assoc, h3, inv_mul_cancel_left]
      have h5 : (h₂ : D)⁻¹ * (h₁ : D) = Φ ^ k.val * (i₂ : D) * (i₁ : D)⁻¹ * (Φ ^ k.val)⁻¹ := by
        rw [← h4]; group
      simpa [mul_assoc] using h5
    have hmem : h₂⁻¹ * h₁ ∈ I_w := by
      change ((h₂⁻¹ * h₁ : D_w) : D) ∈ I
      rw [hconj]
      exact ‹I.Normal›.conj_mem _ (i₂ * i₁⁻¹).2 (Φ ^ k.val)
    have hv := (v k).2 ⟨h₂⁻¹ * h₁, hmem⟩
    change U.ρ (h₂⁻¹ * h₁) (v k).1 = (v k).1 at hv
    have := congrArg (U.ρ h₂) hv
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at this
    exact this
  let evalInv (v : Fin f → Representation.invariants (U.ρ.comp I_w.subtype)) (d : D) : U :=
    let k := (hcoset d).choose
    let hex := (hcoset d).choose_spec.1
    let h := hex.choose
    U.ρ h (v k).1
  have hevalInv_eq : ∀ v k (h : D_w) (i : I),
      evalInv v ((h : D) * Φ ^ k.val * (i : D)) = U.ρ h (v k).1 := by
    intro v k h i
    dsimp only [evalInv]
    set d := (h : D) * Φ ^ k.val * (i : D)
    have hk_eq : (hcoset d).choose = k :=
      (hcoset d).choose_spec.2 k ⟨h, i, rfl⟩ |>.symm
    have hstep : ∀ (k' : Fin f) (hk : k' = k) (h' : D_w) (i' : I),
        d = (h' : D) * Φ ^ k'.val * (i' : D) → U.ρ h' (v k').1 = U.ρ h (v k).1 := by
      intro k' hk h' i' hspec
      subst hk
      exact hwd v k' h' h i' i hspec.symm
    exact hstep (hcoset d).choose hk_eq
      (hcoset d).choose_spec.1.choose (hcoset d).choose_spec.1.choose_spec.choose
      (hcoset d).choose_spec.1.choose_spec.choose_spec
  let invFun : (Fin f → Representation.invariants (U.ρ.comp I_w.subtype)) →
      Representation.invariants ((indSubgroupRep D_w U).comp I.subtype) := fun v =>
    ⟨⟨evalInv v, fun h' d => by
      obtain ⟨k, ⟨h, i, hd⟩, _⟩ := hcoset d
      rw [hd]
      have hmul : (h' : D) * ((h : D) * Φ ^ k.val * (i : D)) =
          ((h' * h : D_w) : D) * Φ ^ k.val * (i : D) := by simp [mul_assoc]
      rw [hmul, hevalInv_eq v k (h' * h) i, hevalInv_eq v k h i, map_mul]
      rfl⟩,
    fun i' => by
      ext d
      obtain ⟨k, ⟨h, i, hd⟩, _⟩ := hcoset d
      change evalInv v (d * (i' : D)) = evalInv v d
      rw [hd]
      have hmul : (h : D) * Φ ^ k.val * (i : D) * (i' : D) =
          (h : D) * Φ ^ k.val * ((i * i' : I) : D) := by simp [mul_assoc]
      rw [hmul, hevalInv_eq v k h (i * i'), hevalInv_eq v k h i]⟩
  exact
    { toFun := toFun
      invFun := invFun
      map_add' := fun F₁ F₂ => by ext k; rfl
      map_smul' := fun c F => by ext k; rfl
      left_inv := fun F => by
        ext d
        obtain ⟨k, ⟨h, i, hd⟩, _⟩ := hcoset d
        change evalInv (toFun F) d = F.1.1 d
        rw [hd, hevalInv_eq (toFun F) k h i]
        change U.ρ h (F.1.1 (Φ ^ k.val)) = F.1.1 ((h : D) * Φ ^ k.val * (i : D))
        have h1 : U.ρ h (F.1.1 (Φ ^ k.val)) = F.1.1 ((h : D) * Φ ^ k.val) :=
          (F.1.2 h (Φ ^ k.val)).symm
        have h2 := congrArg (fun G : indSubmodule D_w U => G.1 ((h : D) * Φ ^ k.val)) (F.2 i)
        change F.1.1 ((h : D) * Φ ^ k.val * (i : D)) = F.1.1 ((h : D) * Φ ^ k.val) at h2
        rw [h1, h2]
      right_inv := fun v => by
        ext k
        change evalInv v (Φ ^ k.val) = (v k).1
        have h1 : Φ ^ k.val = ((1 : D_w) : D) * Φ ^ k.val * ((1 : I) : D) := by simp
        rw [h1, hevalInv_eq v k 1 1, map_one]; rfl }

/-- Frobenius endomorphism induced by `Φ ∈ D` on `(Ind_{D_w}^D U)^I` (for `I ◁ D`). -/
noncomputable def indFrobEndoOnInv {D : Type} [Group D] (I : Subgroup D) [I.Normal]
    (D_w : Subgroup D) (Φ : D) (U : FDRep ℂ D_w) :
    Module.End ℂ (Representation.invariants ((indSubgroupRep D_w U).comp I.subtype)) where
  toFun F :=
    ⟨indSubgroupRep D_w U Φ F.1, fun i => by
      have hconj : Φ⁻¹ * (i : D) * Φ ∈ I := by
        simpa [mul_assoc] using ‹I.Normal›.conj_mem i.1 i.2 Φ⁻¹
      have hFi := F.2 ⟨Φ⁻¹ * (i : D) * Φ, hconj⟩
      ext d
      change F.1.1 (d * (i : D) * Φ) = F.1.1 (d * Φ)
      have hmul : d * (i : D) * Φ = d * Φ * (Φ⁻¹ * (i : D) * Φ) := by group
      rw [hmul]
      exact congrArg (fun G : indSubmodule D_w U => G.1 (d * Φ)) hFi⟩
  map_add' F₁ F₂ := Subtype.ext (map_add _ F₁.1 F₂.1)
  map_smul' c F := Subtype.ext (map_smul _ c F.1)

/-- **Frobenius Intertwining on Inertia Orbits (`TeX 363–367`):**
Under `inertia_invariants_cyclic_shift_iso`, the action of `Φ` on `(Ind_{D_w}^D U)^I` equals
`cyclicShiftEndo f (subFrobEndoOnInv I D_w Φ_w U)` whenever `Φ^f = Φ_w * i₀` with `i₀ ∈ I`. -/
theorem inertia_invariants_cyclic_shift_frob
    {D : Type} [Group D] (I : Subgroup D) [I.Normal] (D_w : Subgroup D)
    (Φ : D) (f : ℕ) [NeZero f] (Φ_w : D_w) (U : FDRep ℂ D_w)
    (hcoset : ∀ d : D, ∃! k : Fin f, ∃ h : D_w, ∃ i : I, d = (h : D) * Φ ^ k.val * (i : D))
    (hret : ∃ i₀ : I, Φ ^ f = (Φ_w : D) * (i₀ : D))
    (F : Representation.invariants ((indSubgroupRep D_w U).comp I.subtype)) :
    inertia_invariants_cyclic_shift_iso I D_w Φ f U hcoset (indFrobEndoOnInv I D_w Φ U F) =
      cyclicShiftEndo f (subFrobEndoOnInv I D_w Φ_w U)
        (inertia_invariants_cyclic_shift_iso I D_w Φ f U hcoset F) := by
  ext k
  change F.1.1 (Φ ^ k.val * Φ) = _
  dsimp only [cyclicShiftEndo, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hlt
  · change F.1.1 (Φ ^ k.val * Φ) = F.1.1 (Φ ^ (k.val + 1))
    rw [pow_succ]
  · have hkf : k.val + 1 = f := by omega
    obtain ⟨i₀, hi₀⟩ := hret
    change F.1.1 (Φ ^ k.val * Φ) = U.ρ Φ_w (F.1.1 (Φ ^ 0))
    rw [← pow_succ, hkf, hi₀, pow_zero]
    have hF_inv := congrArg (fun G : indSubmodule D_w U => G.1 (Φ_w : D)) (F.2 i₀)
    change F.1.1 ((Φ_w : D) * (i₀ : D)) = F.1.1 (Φ_w : D) at hF_inv
    rw [hF_inv]
    simpa using F.1.2 Φ_w 1

/-- Distributivity `V ⊗ (∀ i : ι, M i) ≃ₗ[ℂ] ∀ i : ι, V ⊗ M i` for finite `ι`. -/
noncomputable def tensorPiEquiv {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] :
    TensorProduct ℂ V (∀ i : ι, M i) ≃ₗ[ℂ] (∀ i : ι, TensorProduct ℂ V (M i)) := by
  let toMap : TensorProduct ℂ V (∀ i : ι, M i) →ₗ[ℂ] (∀ i : ι, TensorProduct ℂ V (M i)) :=
    TensorProduct.lift
      { toFun := fun x =>
          { toFun := fun f i => x ⊗ₜ[ℂ] f i
            map_add' := fun f₁ f₂ => by funext i; exact TensorProduct.tmul_add x (f₁ i) (f₂ i)
            map_smul' := fun c f => by
              funext i
              change x ⊗ₜ[ℂ] (c • f i) = c • (x ⊗ₜ[ℂ] f i)
              exact TensorProduct.tmul_smul c x (f i) }
        map_add' := fun x₁ x₂ => by
          apply LinearMap.ext; intro f; funext i; exact TensorProduct.add_tmul x₁ x₂ (f i)
        map_smul' := fun c x => by
          apply LinearMap.ext; intro f; funext i
          change (c • x) ⊗ₜ[ℂ] f i = c • (x ⊗ₜ[ℂ] f i)
          exact TensorProduct.smul_tmul' c x (f i) }
  let singleLin (i : ι) : M i →ₗ[ℂ] (∀ j : ι, M j) :=
    { toFun := fun u => Pi.single i u
      map_add' := fun u₁ u₂ => Pi.single_add i u₁ u₂
      map_smul' := fun c u => Pi.single_smul i c u }
  let invMap : (∀ i : ι, TensorProduct ℂ V (M i)) →ₗ[ℂ] TensorProduct ℂ V (∀ i : ι, M i) :=
    { toFun := fun g => ∑ i : ι, TensorProduct.map LinearMap.id (singleLin i) (g i)
      map_add' := fun g₁ g₂ => by
        simp_rw [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        simp_rw [Pi.smul_apply, map_smul, ← Finset.smul_sum]
        rfl }
  have hleft : ∀ z, invMap (toMap z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x f =>
      change ∑ i : ι, x ⊗ₜ[ℂ] Pi.single i (f i) = x ⊗ₜ[ℂ] f
      rw [← TensorProduct.tmul_sum]
      congr 1; funext j
      rw [Finset.sum_apply]
      simp
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hright : ∀ g, toMap (invMap g) = g := by
    intro g
    funext j
    have hstep : ∀ (i : ι) (t : TensorProduct ℂ V (M i)),
        toMap (TensorProduct.map LinearMap.id (singleLin i) t) j =
          if h : i = j then Eq.mp (congrArg (fun k => TensorProduct ℂ V (M k)) h) t else 0 := by
      intro i t
      induction t using TensorProduct.inductionOn with
      | tmul x u =>
        change x ⊗ₜ[ℂ] Pi.single i u j = _
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      | add t₁ t₂ h₁ h₂ =>
        rw [map_add, map_add, Pi.add_apply, h₁, h₂]
        split_ifs with h
        · subst h; rfl
        · simp
    change (toMap (∑ i : ι, TensorProduct.map LinearMap.id (singleLin i) (g i))) j = g j
    rw [map_sum, Finset.sum_apply]
    simp_rw [hstep]
    simp
  exact
    { toFun := toMap
      invFun := invMap
      map_add' := toMap.map_add
      map_smul' := toMap.map_smul
      left_inv := hleft
      right_inv := hright }

/-- Local projection formula `V ⊗ Ind_{D_w}^D W ≃ₗ[ℂ] Ind_{D_w}^D (V|_{D_w} ⊗ W)` for ANY
(possibly infinite!) group `D`, subgroup `D_w ≤ D`, finite-dimensional `V : FDRep ℂ D`, and
`W : FDRep ℂ D_w`. -/
noncomputable def tensorIndProjEquiv {D : Type} [Group D] (D_w : Subgroup D)
    (V : FDRep ℂ D) (W : FDRep ℂ D_w) :
    TensorProduct ℂ V (indSubmodule D_w W) ≃ₗ[ℂ]
      indSubmodule D_w (tensorFDRep (resFDRep D_w.subtype V) W) := by
  let rV := resToCarrier D_w.subtype V
  let bV := Module.finBasis ℂ V
  let toMap : TensorProduct ℂ V (indSubmodule D_w W) →ₗ[ℂ]
      indSubmodule D_w (tensorFDRep (resFDRep D_w.subtype V) W) :=
    TensorProduct.lift
      { toFun := fun x =>
          { toFun := fun F =>
              ⟨fun d => rV.symm (V.ρ d x) ⊗ₜ[ℂ] F.1 d, fun h d => by
                change rV.symm (V.ρ ((h : D) * d) x) ⊗ₜ[ℂ] F.1 ((h : D) * d) =
                  rV.symm (V.ρ (h : D) (V.ρ d x)) ⊗ₜ[ℂ] W.ρ h (F.1 d)
                rw [F.2 h d, map_mul]; rfl⟩
            map_add' := fun F₁ F₂ => by
              apply Subtype.ext; funext d; exact TensorProduct.tmul_add _ _ _
            map_smul' := fun c F => by
              apply Subtype.ext; funext d; exact TensorProduct.tmul_smul _ _ _ }
        map_add' := fun x₁ x₂ => by
          apply LinearMap.ext; intro F; apply Subtype.ext; funext d
          change rV.symm (V.ρ d (x₁ + x₂)) ⊗ₜ[ℂ] F.1 d =
            rV.symm (V.ρ d x₁) ⊗ₜ[ℂ] F.1 d + rV.symm (V.ρ d x₂) ⊗ₜ[ℂ] F.1 d
          rw [map_add, map_add, TensorProduct.add_tmul]
        map_smul' := fun c x => by
          apply LinearMap.ext; intro F; apply Subtype.ext; funext d
          change rV.symm (V.ρ d (c • x)) ⊗ₜ[ℂ] F.1 d = c • (rV.symm (V.ρ d x) ⊗ₜ[ℂ] F.1 d)
          rw [map_smul, map_smul, TensorProduct.smul_tmul'] }
  let coordMap (k) (d : D) :
      TensorProduct ℂ (resFDRep D_w.subtype V) W →ₗ[ℂ] W :=
    (TensorProduct.lid ℂ W).toLinearMap ∘ₗ
      TensorProduct.map ((bV.coord k ∘ₗ V.ρ d⁻¹) ∘ₗ rV.toLinearMap) LinearMap.id
  let invComp (k) (G : indSubmodule D_w (tensorFDRep (resFDRep D_w.subtype V) W)) :
      indSubmodule D_w W :=
    ⟨fun d => coordMap k d (G.1 d), fun h d => by
      change coordMap k ((h : D) * d) (G.1 ((h : D) * d)) = W.ρ h (coordMap k d (G.1 d))
      have hG : (G.1 ((h : D) * d) : TensorProduct ℂ (resFDRep D_w.subtype V) W) =
          (tensorRep (resFDRep D_w.subtype V) W h) (G.1 d) := G.2 h d
      rw [hG]
      have hstep : ∀ t : TensorProduct ℂ (resFDRep D_w.subtype V) W,
          coordMap k ((h : D) * d) ((tensorRep (resFDRep D_w.subtype V) W h) t) =
            W.ρ h (coordMap k d t) := by
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul x w =>
          change (bV.coord k (V.ρ ((h : D) * d)⁻¹ (V.ρ (h : D) (rV x)))) • W.ρ h w =
            W.ρ h ((bV.coord k (V.ρ d⁻¹ (rV x))) • w)
          rw [map_smul]
          congr 2
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
      exact hstep (G.1 d)⟩
  let invMap : indSubmodule D_w (tensorFDRep (resFDRep D_w.subtype V) W) →ₗ[ℂ]
      TensorProduct ℂ V (indSubmodule D_w W) :=
    { toFun := fun G => ∑ k, bV k ⊗ₜ[ℂ] invComp k G
      map_add' := fun G₁ G₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← TensorProduct.tmul_add]
        congr 1; apply Subtype.ext; funext d; exact map_add (coordMap k d) (G₁.1 d) (G₂.1 d)
      map_smul' := fun c G => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← TensorProduct.tmul_smul]
        congr 1; apply Subtype.ext; funext d; exact map_smul (coordMap k d) c (G.1 d) }
  have hleft : ∀ z, invMap (toMap z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x F =>
      change ∑ k, bV k ⊗ₜ[ℂ] invComp k (toMap (x ⊗ₜ[ℂ] F)) = x ⊗ₜ[ℂ] F
      have hcoord : ∀ k, invComp k (toMap (x ⊗ₜ[ℂ] F)) = (bV.coord k x) • F := by
        intro k
        apply Subtype.ext; funext d
        change (bV.coord k (V.ρ d⁻¹ (V.ρ d x))) • F.1 d = (bV.coord k x) • F.1 d
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      simp_rw [hcoord, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
      simp only [Module.Basis.coord_apply]
      rw [bV.sum_repr]
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hright : ∀ G, toMap (invMap G) = G := by
    intro G
    apply Subtype.ext; funext d
    have hstep : ∀ t : TensorProduct ℂ (resFDRep D_w.subtype V) W,
        ∑ k, rV.symm (V.ρ d (bV k)) ⊗ₜ[ℂ] coordMap k d t = t := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul x w =>
        change ∑ k, rV.symm (V.ρ d (bV k)) ⊗ₜ[ℂ] ((bV.coord k (V.ρ d⁻¹ (rV x))) • w) = x ⊗ₜ[ℂ] w
        have hterm : ∀ k, rV.symm (V.ρ d (bV k)) ⊗ₜ[ℂ] ((bV.coord k (V.ρ d⁻¹ (rV x))) • w) =
            rV.symm (V.ρ d ((bV.coord k (V.ρ d⁻¹ (rV x))) • bV k)) ⊗ₜ[ℂ] w := fun k => by
          rw [← TensorProduct.smul_tmul, ← map_smul, ← map_smul]
        simp_rw [hterm]
        rw [← TensorProduct.sum_tmul, ← map_sum, ← map_sum]
        simp only [Module.Basis.coord_apply]
        rw [bV.sum_repr]
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        change rV.symm (rV x) ⊗ₜ[ℂ] w = x ⊗ₜ[ℂ] w
        rw [rV.symm_apply_apply]
      | add t₁ t₂ h₁ h₂ =>
        simp_rw [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, h₁, h₂]
    change (toMap (∑ k, bV k ⊗ₜ[ℂ] invComp k G)).1 d = G.1 d
    rw [map_sum]
    have hval : (∑ k, toMap (bV k ⊗ₜ[ℂ] invComp k G)).1 d =
        ∑ k, (toMap (bV k ⊗ₜ[ℂ] invComp k G)).1 d := by
      change ((Submodule.subtype (indSubmodule D_w (tensorFDRep (resFDRep D_w.subtype V) W)))
        (∑ k, toMap (bV k ⊗ₜ[ℂ] invComp k G))) d = _
      rw [map_sum, Finset.sum_apply]; rfl
    rw [hval]
    exact hstep (G.1 d)
  exact
    { toFun := toMap
      invFun := invMap
      map_add' := toMap.map_add
      map_smul' := toMap.map_smul
      left_inv := hleft
      right_inv := hright }

/-- **Complete Mackey + Inertia-Orbit Local Euler Factor Identity (`Lemma 2.1(iii)`, `TeX 357–367`):**
For ANY `LocalEulerData G` `D_down`, finite group `G`, subgroup `H ≤ G`, `τ : FDRep ℂ H`, place
`v : D_down.Place`, double-coset representatives `rep : ι → G` of `H \ G / im(D_down.toG v)`,
and for each `i : ι` a residue degree `f i ≥ 1` and return Frobenius
`Φ_w i ∈ mackeySubgroup (D_down.toG v) H (rep i)` satisfying the unramified coset and return
conditions, **proves directly** (without assuming any local Frobenius equivalence!):
`localEulerFactor D_down v (indSubgroupFDRep H τ) s =`
`∏ i : ι, (LinearMap.det (id - ((D_down.q v ^ f i : ℝ) : ℂ) ^ (-s) • Φ_w_on_Iw i))⁻¹`. -/
theorem localEulerFactor_ind_mackey_eq
    {G ι : Type} [Group G] [Fintype G] [Fintype ι]
    (D_down : LocalEulerData G) (v : D_down.Place)
    (H : Subgroup G) (τ : FDRep ℂ H)
    (rep : ι → G)
    (hmackey : ∀ g : G, ∃! i : ι, ∃ h : H, ∃ d : D_down.Decomp v,
      g = (h : G) * rep i * D_down.toG v d)
    (f : ι → ℕ) [∀ i, NeZero (f i)]
    (Φ_w : ∀ i : ι, mackeySubgroup (D_down.toG v) H (rep i))
    (hcoset : ∀ (i : ι) (d : D_down.Decomp v),
      ∃! k : Fin (f i), ∃ h : mackeySubgroup (D_down.toG v) H (rep i),
        ∃ u : D_down.inertia v, d = (h : D_down.Decomp v) * (D_down.frob v) ^ k.val * (u : D_down.Decomp v))
    (hret : ∀ i : ι, ∃ u₀ : D_down.inertia v,
      (D_down.frob v) ^ (f i) = ((Φ_w i : mackeySubgroup (D_down.toG v) H (rep i)) : D_down.Decomp v) * (u₀ : D_down.Decomp v))
    (s : ℂ) :
    localEulerFactor D_down v (indSubgroupFDRep H τ) s =
      ∏ i : ι,
        let D_i := mackeySubgroup (D_down.toG v) H (rep i)
        let U_i := tensorFDRep (resFDRep D_i.subtype (D_down.localV v))
          (mackeyConjFDRep (D_down.toG v) H (dualFDRep τ) (rep i))
        (LinearMap.det
          (LinearMap.id - ((D_down.q v ^ (f i) : ℝ) : ℂ) ^ (-s) •
            subFrobEndoOnInv (D_down.inertia v) D_i (Φ_w i) U_i))⁻¹ := by
  classical
  let D := D_down.Decomp v
  let I := D_down.inertia v
  let φ := D_down.toG v
  let Φ := D_down.frob v
  let V_v := D_down.localV v
  let D_i : ι → Subgroup D := fun i => mackeySubgroup φ H (rep i)
  let W_i : ∀ i : ι, FDRep ℂ (D_i i) := fun i => mackeyConjFDRep φ H (dualFDRep τ) (rep i)
  let U_i : ∀ i : ι, FDRep ℂ (D_i i) := fun i => tensorFDRep (resFDRep (D_i i).subtype V_v) (W_i i)
  let eResDual : (dualFDRep (resFDRep φ (indSubgroupFDRep H τ)) : Type) ≃ₗ[ℂ]
      (dualFDRep (indSubgroupFDRep H τ) : Type) :=
    LinearEquiv.refl ℂ _
  let eDual : (dualFDRep (resFDRep φ (indSubgroupFDRep H τ)) : Type) ≃ₗ[ℂ]
      indSubmodule H (dualFDRep τ) :=
    eResDual.trans (dual_indSubgroupFDRep_equiv H τ)
  let eMack := mackey_res_indSubgroup_equiv φ H (dualFDRep τ) rep hmackey
  let eAll : TensorProduct ℂ V_v (dualFDRep (resFDRep φ (indSubgroupFDRep H τ))) ≃ₗ[ℂ]
      (∀ i : ι, indSubmodule (D_i i) (U_i i)) :=
    ((TensorProduct.congr (LinearEquiv.refl ℂ V_v) (eDual.trans eMack)).trans
      (tensorPiEquiv (fun i => indSubmodule (D_i i) (W_i i)))).trans
      (LinearEquiv.piCongrRight fun i => tensorIndProjEquiv (D_i i) V_v (W_i i))
  have heAll_equiv : ∀ (d : D) (z : TensorProduct ℂ V_v (dualFDRep (resFDRep φ (indSubgroupFDRep H τ)))) (i : ι),
      eAll ((tensorFDRep V_v (dualFDRep (resFDRep φ (indSubgroupFDRep H τ)))).ρ d z) i =
        indSubgroupRep (D_i i) (U_i i) d (eAll z i) := by
    intro d z i
    have hlin : (LinearMap.proj i ∘ₗ eAll.toLinearMap ∘ₗ
        (tensorFDRep V_v (dualFDRep (resFDRep φ (indSubgroupFDRep H τ)))).ρ d) =
        (indSubgroupRep (D_i i) (U_i i) d ∘ₗ LinearMap.proj i ∘ₗ eAll.toLinearMap) := by
      apply TensorProduct.ext'
      intro x ψ
      apply Subtype.ext; funext d'
      have hdual_eq : eDual ((dualFDRep (resFDRep φ (indSubgroupFDRep H τ))).ρ d ψ) =
          indSubgroupRep H (dualFDRep τ) (φ d) (eDual ψ) := by
        have hact : eResDual ((dualFDRep (resFDRep φ (indSubgroupFDRep H τ))).ρ d ψ) =
            (dualFDRep (indSubgroupFDRep H τ)).ρ (φ d) (eResDual ψ) := by
          apply (dualToLinear (indSubgroupFDRep H τ)).injective
          apply LinearMap.ext; intro F
          change (dualToLinear (resFDRep φ (indSubgroupFDRep H τ)) ψ) (indSubgroupRep H τ (φ d⁻¹) F) =
            (dualToLinear (indSubgroupFDRep H τ) (eResDual ψ)) (indSubgroupRep H τ (φ d)⁻¹ F)
          rw [map_inv]; rfl
        change dual_indSubgroupFDRep_equiv H τ
            (eResDual ((dualFDRep (resFDRep φ (indSubgroupFDRep H τ))).ρ d ψ)) =
          (indSubgroupFDRep H (dualFDRep τ)).ρ (φ d) (dual_indSubgroupFDRep_equiv H τ (eResDual ψ))
        rw [hact]
        exact dual_indSubgroupFDRep_equiv_comm H τ (φ d) (eResDual ψ)
      change (resToCarrier (D_i i).subtype V_v).symm (V_v.ρ d' (V_v.ρ d x)) ⊗ₜ[ℂ]
          (eMack (eDual ((dualFDRep (resFDRep φ (indSubgroupFDRep H τ))).ρ d ψ)) i).1 d' =
        (resToCarrier (D_i i).subtype V_v).symm (V_v.ρ (d' * d) x) ⊗ₜ[ℂ]
          (eMack (eDual ψ) i).1 (d' * d)
      rw [hdual_eq, mackey_res_indSubgroup_equiv_apply, map_mul]; rfl
    exact LinearMap.congr_fun hlin z
  let eInv : localInvSpace D_down v (indSubgroupFDRep H τ) ≃ₗ[ℂ]
      (∀ i : ι, Representation.invariants ((indSubgroupRep (D_i i) (U_i i)).comp I.subtype)) :=
    { toFun := fun z i =>
        ⟨eAll z.1 i, fun u => by
          have hz : (tensorFDRep V_v (dualFDRep (resFDRep φ (indSubgroupFDRep H τ)))).ρ u.1 z.1 = z.1 :=
            z.2 u
          have h1 := heAll_equiv u.1 z.1 i
          rw [hz] at h1
          exact h1.symm⟩
      invFun := fun g =>
        ⟨eAll.symm (fun i => (g i).1), fun u => by
          apply eAll.injective
          funext i
          have h1 := heAll_equiv u.1 (eAll.symm fun j => (g j).1) i
          rw [eAll.apply_symm_apply] at h1
          have h2 : indSubgroupRep (D_i i) (U_i i) u.1 (g i).1 = (g i).1 := (g i).2 u
          have h3 : eAll (eAll.symm fun j => (g j).1) i = (g i).1 :=
            congrFun (eAll.apply_symm_apply fun j => (g j).1) i
          exact h1.trans (h2.trans h3.symm)⟩
      map_add' := fun u w => by
        funext i
        exact Subtype.ext (congrFun (eAll.map_add u.1 w.1) i)
      map_smul' := fun c u => by
        funext i
        exact Subtype.ext (congrFun (eAll.map_smul c u.1) i)
      left_inv := fun z => Subtype.ext (eAll.symm_apply_apply z.1)
      right_inv := fun g => by
        funext i; apply Subtype.ext; apply Subtype.ext; funext d'
        exact congrArg (fun F : indSubmodule (D_i i) (U_i i) => F.1 d')
          (congrFun (eAll.apply_symm_apply fun j => (g j).1) i) }
  let eFinal : localInvSpace D_down v (indSubgroupFDRep H τ) ≃ₗ[ℂ]
      (∀ i : ι, Fin (f i) → Representation.invariants ((U_i i).ρ.comp (I.comap (D_i i).subtype).subtype)) :=
    eInv.trans (LinearEquiv.piCongrRight fun i =>
      inertia_invariants_cyclic_shift_iso I (D_i i) Φ (f i) (U_i i) (hcoset i))
  have hconj : ∀ (x : localInvSpace D_down v (indSubgroupFDRep H τ)) (i : ι),
      eFinal (localFrobEndo D_down v (indSubgroupFDRep H τ) x) i =
        cyclicShiftEndo (f i) (subFrobEndoOnInv I (D_i i) (Φ_w i) (U_i i)) (eFinal x i) := by
    intro x i
    change inertia_invariants_cyclic_shift_iso I (D_i i) Φ (f i) (U_i i) (hcoset i)
        (eInv (localFrobEndo D_down v (indSubgroupFDRep H τ) x) i) = _
    have hinv_frob : eInv (localFrobEndo D_down v (indSubgroupFDRep H τ) x) i =
        indFrobEndoOnInv I (D_i i) Φ (U_i i) (eInv x i) := by
      apply Subtype.ext; apply Subtype.ext; funext d'
      exact congrArg (fun F : indSubmodule (D_i i) (U_i i) => F.1 d') (heAll_equiv Φ x.1 i)
    rw [hinv_frob]
    exact inertia_invariants_cyclic_shift_frob I (D_i i) Φ (f i) (Φ_w i) (U_i i)
      (hcoset i) (hret i) (eInv x i)
  exact localEulerFactor_cyclic_block_eq (D_down.q v) (D_down.hq v) f
    (fun i => Representation.invariants ((U_i i).ρ.comp (I.comap (D_i i).subtype).subtype))
    (localFrobEndo D_down v (indSubgroupFDRep H τ))
    (fun i => subFrobEndoOnInv I (D_i i) (Φ_w i) (U_i i)) eFinal hconj s

end BSDArtinCMRM.Proofs
