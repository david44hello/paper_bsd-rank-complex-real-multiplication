-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Proofs.RepTheoryCore
public import BSDArtinCMRM.Proofs.LocalArtinInduction

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open CategoryTheory
open scoped BigOperators TensorProduct Classical

/-! ### Local Direct-Sum Weil-Module Euler-Factor Splitting (`LocalDirectSumEuler.lean`)

Proves `localEulerFactor_piLocalV_eq_prod`:
whenever a local Weil module `D.localV v` decomposes `D.Decomp v`-equivariantly as a finite
direct sum `D.localV v ≅ piFDRep V_i` (covering Step 1 idempotent-orbit summands
`PaperInterfaces 194–196`, Step 3 `(j, σ)` splitting over `H₀` `250–267`, and
`IsogenousProductSystem` finite products `611–637`), the local Euler factor splits as the finite
product `localEulerFactor D v ρ s = ∏ i, localEulerFactor (D_i i) () ρ s` for every `ρ` and `s`.
-/

/-- **Local Direct-Sum Weil-Module Euler-Factor Splitting (`localEulerFactor_piLocalV_eq_prod`):**
If `D.localV v ≅ piFDRep V_i` as `D.Decomp v`-representations, then for every `ρ : FDRep ℂ G`
and `s : ℂ`, `localEulerFactor D v ρ s = ∏ i, localEulerFactor (D_i i) () ρ s`, where `D_i i`
carries the `i`-th summand `V_i i` with the same `(q v, Decomp v, inertia v, frob v, toG v)`. -/
theorem localEulerFactor_piLocalV_eq_prod
    {G ι : Type} [Group G] [Fintype ι]
    (D : LocalEulerData G) (v : D.Place)
    (V_i : ι → FDRep ℂ (D.Decomp v))
    (eV : D.localV v ≅ piFDRep V_i)
    (ρ : FDRep ℂ G) (s : ℂ) :
    let D_i : ι → LocalEulerData G := fun i =>
      { Place := Unit, q := fun _ => D.q v, hq := fun _ => D.hq v,
        Decomp := fun _ => D.Decomp v, inertia := fun _ => D.inertia v,
        frob := fun _ => D.frob v, toG := fun _ => D.toG v,
        localV := fun _ => V_i i }
    localEulerFactor D v ρ s = ∏ i : ι, localEulerFactor (D_i i) () ρ s := by
  intro D_i
  let R := dualFDRep (resFDRep (D.toG v) ρ)
  let unwrapPi : piFDRep V_i ≃ₗ[ℂ] (∀ i : ι, V_i i) := LinearEquiv.refl ℂ (∀ i : ι, V_i i)
  let projComp : ∀ i : ι, D.localV v →ₗ[ℂ] V_i i := fun i =>
    { toFun := fun u => unwrapPi (fdrepHomLinear eV.hom u) i
      map_add' := fun u₁ u₂ => congrFun (map_add (unwrapPi.toLinearMap.comp (fdrepHomLinear eV.hom)) u₁ u₂) i
      map_smul' := fun c u => congrFun (map_smul (unwrapPi.toLinearMap.comp (fdrepHomLinear eV.hom)) c u) i }
  let inclComp : ∀ i : ι, V_i i →ₗ[ℂ] D.localV v := fun i =>
    { toFun := fun w => fdrepHomLinear eV.inv (unwrapPi.symm (Pi.single i w))
      map_add' := fun w₁ w₂ => by
        rw [Pi.single_add, map_add, LinearMap.map_add]
      map_smul' := fun c w => by
        rw [Pi.single_smul, map_smul, LinearMap.map_smul]; rfl }
  let Φ : TensorProduct ℂ (D.localV v) R →ₗ[ℂ] (∀ i : ι, TensorProduct ℂ (V_i i) R) :=
    LinearMap.pi fun i => TensorProduct.map (projComp i) LinearMap.id
  let Ψ : (∀ i : ι, TensorProduct ℂ (V_i i) R) →ₗ[ℂ] TensorProduct ℂ (D.localV v) R :=
    ∑ i : ι, (TensorProduct.map (inclComp i) LinearMap.id).comp (LinearMap.proj i)
  have hΨΦ : ∀ t : TensorProduct ℂ (D.localV v) R, Ψ (Φ t) = t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | tmul u r =>
      have hterm : ∀ i : ι,
          ((TensorProduct.map (inclComp i) LinearMap.id).comp (LinearMap.proj i)) (Φ (u ⊗ₜ[ℂ] r)) =
            (inclComp i (projComp i u)) ⊗ₜ[ℂ] r := fun _ => rfl
      rw [show Ψ (Φ (u ⊗ₜ[ℂ] r)) =
        ∑ i : ι, ((TensorProduct.map (inclComp i) LinearMap.id).comp (LinearMap.proj i))
          (Φ (u ⊗ₜ[ℂ] r)) from LinearMap.sum_apply _ _ _]
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← TensorProduct.sum_tmul]
      congr 1
      have hsum : (∑ i : ι, inclComp i (projComp i u)) =
          fdrepHomLinear eV.inv (unwrapPi.symm
            (∑ i : ι, Pi.single (M := fun j : ι => V_i j) i (unwrapPi (fdrepHomLinear eV.hom u) i))) := by
        simp only [inclComp, projComp, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      have hpi : (∑ i : ι, Pi.single (M := fun j : ι => V_i j) i (unwrapPi (fdrepHomLinear eV.hom u) i)) =
          unwrapPi (fdrepHomLinear eV.hom u) := by
        ext j; simp [Finset.sum_apply]
      rw [hsum, hpi, LinearEquiv.symm_apply_apply]
      exact congrArg (fun f => fdrepHomLinear f u) eV.hom_inv_id
  have hΦΨ : ∀ f : ∀ i : ι, TensorProduct ℂ (V_i i) R, Φ (Ψ f) = f := by
    intro f
    have hf_sum : f = ∑ k : ι, Pi.single k (f k) := by ext j; simp [Finset.sum_apply]
    rw [hf_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    induction f k using TensorProduct.inductionOn with
    | add a b ha hb => rw [Pi.single_add, map_add, map_add, ha, hb]
    | tmul w r =>
      have hΨ_s : Ψ (Pi.single (M := fun j : ι => TensorProduct ℂ (V_i j) R) k (w ⊗ₜ[ℂ] r)) =
          (inclComp k w) ⊗ₜ[ℂ] r := by
        simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      rw [hΨ_s]; ext j
      have hinv : unwrapPi (fdrepHomLinear eV.hom (inclComp k w)) =
          Pi.single (M := fun l : ι => V_i l) k w := by
        change unwrapPi (fdrepHomLinear eV.hom (fdrepHomLinear eV.inv (unwrapPi.symm (Pi.single k w)))) = _
        have h := congrArg (fun g => fdrepHomLinear g (unwrapPi.symm (Pi.single (M := fun l => V_i l) k w)))
          eV.inv_hom_id
        exact (congrArg unwrapPi h).trans (LinearEquiv.apply_symm_apply unwrapPi _)
      change (unwrapPi (fdrepHomLinear eV.hom (inclComp k w)) j) ⊗ₜ[ℂ] r =
        Pi.single (M := fun l : ι => TensorProduct ℂ (V_i l) R) k (w ⊗ₜ[ℂ] r) j
      rw [hinv]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
  have hΦ_act : ∀ (d : D.Decomp v) (t : TensorProduct ℂ (D.localV v) R) (i : ι),
      Φ (TensorProduct.map ((D.localV v).ρ d) (R.ρ d) t) i =
        TensorProduct.map ((V_i i).ρ d) (R.ρ d) (Φ t i) := by
    intro d t i
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, Pi.add_apply, h₁, h₂]
    | tmul u r =>
      change (unwrapPi (fdrepHomLinear eV.hom ((D.localV v).ρ d u)) i) ⊗ₜ[ℂ] (R.ρ d r) =
        ((V_i i).ρ d (unwrapPi (fdrepHomLinear eV.hom u) i)) ⊗ₜ[ℂ] (R.ρ d r)
      congr 1
      exact congrFun (congrArg unwrapPi (fdrep_hom_comm eV.hom d u)) i
  let eInv : localInvSpace D v ρ ≃ₗ[ℂ]
      (∀ i : ι, Fin 1 → localInvSpace (D_i i) () ρ) :=
    { toFun := fun x i _ =>
        ⟨Φ x.1 i, fun k => by
          have hk0 : TensorProduct.map ((D.localV v).ρ k.1) (R.ρ k.1) x.1 = x.1 := x.2 k
          have hk := congrArg (fun z => Φ z i) hk0
          exact (hΦ_act k.1 x.1 i).symm.trans hk⟩
      invFun := fun y =>
        ⟨Ψ (fun i => (y i 0).1), fun k => by
          have hΦ_inj : Function.Injective Φ := fun a b hab => by rw [← hΨΦ a, ← hΨΦ b, hab]
          apply hΦ_inj
          funext i
          change Φ (TensorProduct.map ((D.localV v).ρ k.1) (R.ρ k.1) (Ψ (fun j => (y j 0).1))) i =
            Φ (Ψ (fun j => (y j 0).1)) i
          have h1 := hΦ_act k.1 (Ψ (fun j => (y j 0).1)) i
          have h2 : Φ (Ψ (fun j => (y j 0).1)) i = (y i 0).1 := congrFun (hΦΨ _) i
          rw [h1, h2]
          exact (y i 0).2 k⟩
      map_add' := fun x₁ x₂ => funext fun i => funext fun _ => Subtype.ext (by
        change Φ (x₁.1 + x₂.1) i = Φ x₁.1 i + Φ x₂.1 i; rw [map_add, Pi.add_apply])
      map_smul' := fun c x => funext fun i => funext fun _ => Subtype.ext (by
        change Φ (c • x.1) i = c • Φ x.1 i; rw [map_smul, Pi.smul_apply])
      left_inv := fun x => Subtype.ext (hΨΦ x.1)
      right_inv := fun y => funext fun i => funext fun r => Subtype.ext <| by
        have hr : r = 0 := Fin.eq_zero r
        subst hr
        exact congrFun (hΦΨ (fun j => (y j 0).1)) i }
  have hconj : ∀ (x : localInvSpace D v ρ) (i : ι),
      eInv (localFrobEndo D v ρ x) i =
        cyclicShiftEndo 1 (localFrobEndo (D_i i) () ρ) (eInv x i) := by
    intro x i; funext r
    have hr : r = 0 := Fin.eq_zero r
    subst hr
    apply Subtype.ext
    exact hΦ_act (D.frob v) x.1 i
  have hres := localEulerFactor_cyclic_block_eq (D.q v) (D.hq v) (fun _ : ι => 1)
    (fun i => localInvSpace (D_i i) () ρ) (localFrobEndo D v ρ)
    (fun i => localFrobEndo (D_i i) () ρ) eInv hconj s
  simpa [D_i, localEulerFactor] using hres

end BSDArtinCMRM.Proofs
