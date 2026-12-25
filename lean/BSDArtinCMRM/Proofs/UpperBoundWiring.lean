-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Proofs.BaseChangeInvariants
public import BSDArtinCMRM.Proofs.AnalyticBridge
public import BSDArtinCMRM.Proofs.AnalyticBridgeExtra
public import BSDArtinCMRM.Proofs.AnalyticCore
public import BSDArtinCMRM.Proofs.Block1InterfaceWiring
public import BSDArtinCMRM.Proofs.CyclicDescentScaling

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open CategoryTheory
open scoped BigOperators Classical

/-! ### Block 4 Completion (`UpperBoundWiring.lean`): CM Aggregate & RM Proposition 3.6 Upper Bounds

Handles arbitrary rank `m` (including `g = dim A = 1`) and strictly nonempty positively-weighted `S_good n`:
1. **`cm_upper_bound_K_of_split_bounds`** (`PaperInterfaces 345`):
   Discharges `PotentiallyCMSystem.upper_bound_K` using ONLY the trivial-subgroup (`H = ⊥`)
   cyclic reduction (`CyclicCMReductionData (⊥ : Subgroup G_K)`), summing ONLY the real
   trivial-character split bounds `dim_{E'} A₀(K) ≤ ord_{s=1} L(A₀/K, σ, 1)`.
2. **`rm_upper_bound_m_zero`**, **`rm_upper_bound_dim_one`**, **`averaged_Q_sample_bound`**, and
   **`rm_upper_bound_sigmaK_of_gain_and_Q`** (`PaperInterfaces 450`, Proposition 3.6 `TeX 1609–1710`):
   - `rm_upper_bound_dim_one` explicitly takes `g = dim A = 1` with **arbitrary** `m = rk_E A(Y)`
     (`TeX 1620–1621`, NOT restricted to `m = 1`!);
   - Requires `(S_good n).Nonempty` AND strictly positive total good-prime weight
     `0 < ∑ q ∈ S_good n, w_good n q` in BOTH `averaged_Q_sample_bound` and
     `rm_upper_bound_sigmaK_of_gain_and_Q`, ensuring `prop_upper_rm_angle_irrational` is applied
     non-vacuously to at least one positively-weighted good prime in every sample while never
     imposing nonzero trace on the split matching prime `p_star n`!
-/

/-! ### Part 1: Trivial-Subgroup CM Aggregate Upper Bound (`PaperInterfaces 345`) -/

/-- Exact `Module.finrank ℂ` of a finite direct-sum `piFDRep`. -/
private lemma finrank_piFDRep {G ι : Type} [Group G] [Fintype ι] (V : ι → FDRep ℂ G) :
    Module.finrank ℂ (piFDRep V) = ∑ i : ι, Module.finrank ℂ (V i) := by
  change Module.finrank ℂ (∀ i : ι, V i) = ∑ i : ι, Module.finrank ℂ (V i)
  exact Module.finrank_pi_fintype ℂ

/-- Exact `Module.finrank ℂ` preservation under an `FDRep ℂ G` isomorphism. -/
private lemma finrank_eq_of_fdrep_iso {G : Type} [Group G] {V W : FDRep ℂ G}
    (hiso : Nonempty (V ≅ W)) : Module.finrank ℂ V = Module.finrank ℂ W := by
  obtain ⟨iso⟩ := hiso
  let e : (V : Type) ≃ₗ[ℂ] (W : Type) :=
    { toFun := fdrepHomLinear iso.hom
      invFun := fdrepHomLinear iso.inv
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x => congrArg (fun f => fdrepHomLinear f x) iso.hom_inv_id
      right_inv := fun y => congrArg (fun f => fdrepHomLinear f y) iso.inv_hom_id }
  exact e.finrank_eq

/-- On a subsingleton group `G`, `indSubgroupFDRep K (oneDimFDRep 1) ≅ oneDimFDRep 1` for any subgroup `K`. -/
private noncomputable def indSubgroup_oneDim_one_iso_of_subsingleton
    {G : Type} [Group G] [Fintype G] [Subsingleton G] (K : Subgroup G) :
    indSubgroupFDRep K (oneDimFDRep (1 : K →* ℂˣ)) ≅ oneDimFDRep (1 : G →* ℂˣ) :=
  mkFDRepIso
    { toFun := fun f => f.1 1
      invFun := fun c => ⟨fun _ => c, fun _ _ => by change c = (1 : ℂ) • c; simp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => Subtype.ext (funext fun g => by
        have hg : g = 1 := Subsingleton.elim g 1
        subst hg; rfl)
      right_inv := fun _ => rfl }
    (fun g f => by
      have hg : g = 1 := Subsingleton.elim g 1
      subst hg
      change f.1 (1 * 1) = (1 : ℂ) • f.1 1
      simp)

/-- On the trivial subgroup `H = ⊥` (where `|H| = 1`), the Step 1 orthogonal idempotents derived
from `D.mwDecomp` give `finrank ℂ D.mwRep = ∑ i, finrank ℂ (D.factorMW i)`. -/
private lemma finrank_mwRep_eq_sum_factorMW_of_subsingleton
    {H mwSpaceQ : Type} [Group H] [Fintype H] [IsCyclic H] [Subsingleton H]
    [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH) :
    Module.finrank ℂ D.mwRep = ∑ i : Fin D.numFactors, Module.finrank ℂ (D.factorMW i) := by
  have : ∀ k, (D.stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (D.stabSub k)
  have hq_sub : ∀ i : Fin D.numFactors, Subsingleton (H ⧸ D.stabSub i) := fun i =>
    ⟨fun a b => Quotient.inductionOn₂' a b fun x y => by
      have hxy : x = y := Subsingleton.elim x y; subst hxy; rfl⟩
  have hproj := orth_idempotent_orbit_from_decomp mwRepQ D.stabSub D.factorSpaceQ
    D.mwDecomp D.mwDecomp_perm
  let Φ : mwSpaceQ →ₗ[ℚ] (∀ i : Fin D.numFactors, LinearMap.range (D.projQ i 1)) :=
    LinearMap.pi fun i =>
      { toFun := fun w => ⟨D.projQ i 1 w, ⟨w, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (map_add _ a b)
        map_smul' := fun c a => Subtype.ext (map_smul _ c a) }
  let Ψ : (∀ i : Fin D.numFactors, LinearMap.range (D.projQ i 1)) →ₗ[ℚ] mwSpaceQ :=
    ∑ i : Fin D.numFactors, (LinearMap.range (D.projQ i 1)).subtype.comp (LinearMap.proj i)
  have hsum1 : (∑ i : Fin D.numFactors, D.projQ i 1) = LinearMap.id := by
    have hs := hproj.2.2.1
    have heq : ∀ i : Fin D.numFactors,
        (∑ q : H ⧸ D.stabSub i, D.projQ i q) = D.projQ i 1 := by
      intro i
      rw [Finset.sum_eq_single (1 : H ⧸ D.stabSub i)]
      · intro q _ hq; exact absurd ((hq_sub i).elim q 1) hq
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hs]
    exact Finset.sum_congr rfl fun i _ => (heq i).symm
  have hΨΦ : ∀ w : mwSpaceQ, Ψ (Φ w) = w := fun w => by
    have h1 : Ψ (Φ w) = ∑ i : Fin D.numFactors, D.projQ i 1 w := by
      simp only [Ψ, Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_subtype]
    rw [h1]
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun hsum1 w
  have hΦΨ : ∀ v : ∀ i : Fin D.numFactors, LinearMap.range (D.projQ i 1), Φ (Ψ v) = v := by
    intro v; funext i; apply Subtype.ext
    have h1 : (Φ (Ψ v) i).1 = D.projQ i 1 (∑ j : Fin D.numFactors, (v j).1) := by
      simp only [Ψ, Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_subtype]
    rw [h1, map_sum, Finset.sum_eq_single i]
    · rcases (v i).2 with ⟨z, hz⟩
      rw [← hz]; exact LinearMap.congr_fun (hproj.1 i 1) z
    · intro j _ hj
      rcases (v j).2 with ⟨z, hz⟩
      rw [← hz]; exact LinearMap.congr_fun (hproj.2.1 i 1 j 1 (Or.inl hj.symm)) z
    · intro h; exact absurd (Finset.mem_univ i) h
  let eQ : mwSpaceQ ≃ₗ[ℚ] (∀ i : Fin D.numFactors, LinearMap.range (D.projQ i 1)) :=
    { toFun := Φ, invFun := Ψ, map_add' := Φ.map_add, map_smul' := Φ.map_smul,
      left_inv := hΨΦ, right_inv := hΦΨ }
  have hfinQ : Module.finrank ℚ mwSpaceQ =
      ∑ i : Fin D.numFactors, Module.finrank ℚ (LinearMap.range (D.projQ i 1)) := by
    rw [eQ.finrank_eq, Module.finrank_pi_fintype ℚ]
  have hfin_rat : ∀ {W : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
      {G : Type} [Group G] (ρ : Representation ℚ G W),
      Module.finrank ℂ (ratBaseChangeFDRep ρ) = Module.finrank ℚ W := by
    intro W _ _ _ G _ ρ
    let b := Module.finBasis ℚ W
    change Module.finrank ℂ (TensorProduct ℚ ℂ W) = Module.finrank ℚ W
    rw [Module.finrank_eq_card_basis (b.baseChange ℂ), Module.finrank_eq_card_basis b]
    simp
  unfold CyclicCMReductionData.mwRep CyclicCMReductionData.factorMW
  rw [hfin_rat mwRepQ, hfinQ]
  refine Finset.sum_congr rfl fun i _ => (hfin_rat (D.factorRepQ i)).symm

/-- Analytic order additivity for a finite product of entire non-zero-germ functions at `s = 1`. -/
private lemma analyticOrderNatAt_finset_prod_eq_sum {ι : Type*} (S : Finset ι)
    (L : ι → ℂ → ℂ) (h_ana : ∀ i ∈ S, AnalyticOnNhd ℂ (L i) Set.univ)
    (h_ne : ∀ i ∈ S, analyticOrderAt (L i) 1 ≠ ⊤) :
    analyticOrderAt (fun s => ∏ i ∈ S, L i s) 1 ≠ ⊤ ∧
    analyticOrderNatAt (fun s => ∏ i ∈ S, L i s) 1 = ∑ i ∈ S, analyticOrderNatAt (L i) 1 := by
  have h_ord : analyticOrderAt (fun s => ∏ i ∈ S, L i s) 1 = ∑ i ∈ S, analyticOrderAt (L i) 1 := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero
    | @insert a S ha ih =>
      have hfun : (fun s => ∏ i ∈ insert a S, L i s) = fun s => L a s * ∏ i ∈ S, L i s := by
        ext s; exact Finset.prod_insert ha
      rw [hfun, Finset.sum_insert ha, ← ih (fun i hi => h_ana i (Finset.mem_insert_of_mem hi))
        (fun i hi => h_ne i (Finset.mem_insert_of_mem hi))]
      exact analyticOrderAt_mul (h_ana a (Finset.mem_insert_self a S) 1 trivial)
        (Finset.analyticAt_fun_prod S fun i hi => h_ana i (Finset.mem_insert_of_mem hi) 1 trivial)
  have h_top : analyticOrderAt (fun s => ∏ i ∈ S, L i s) 1 ≠ ⊤ := by
    rw [h_ord]
    clear h_ord
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      exact WithTop.add_ne_top.mpr ⟨h_ne a (Finset.mem_insert_self a S),
        ih (fun i hi => h_ana i (Finset.mem_insert_of_mem hi))
          (fun i hi => h_ne i (Finset.mem_insert_of_mem hi))⟩
  refine ⟨h_top, ?_⟩
  have hcast : ((analyticOrderNatAt (fun s => ∏ i ∈ S, L i s) 1 : ℕ) : ENat) =
      ((∑ i ∈ S, analyticOrderNatAt (L i) 1 : ℕ) : ENat) := by
    unfold analyticOrderNatAt
    rw [Nat.cast_sum, ENat.natCast_toNat h_top, h_ord]
    refine Finset.sum_congr rfl fun i hi => (ENat.natCast_toNat (h_ne i hi)).symm
  exact Nat.cast_injective hcast

/-- **Block 4 Theorem 1 (`cm_upper_bound_K_of_split_bounds`, `PaperInterfaces`):**
Discharges `PotentiallyCMSystem.upper_bound_K` directly from the trivial-subgroup (`H = ⊥`)
cyclic reduction `D : CyclicCMReductionData (⊥ : Subgroup G_K) W_KQ ...` and ONLY the real
trivial-character per-embedding split bounds `dim_{E'} (range (splitProjQ i j)) ≤ ord_{s=1} (splitLFun i j σ 1)`
(proving `mwRep`, `lFun`, Step 1, and Step 3 automatically — NO raw `upper_bound_K`!). -/
theorem cm_upper_bound_K_of_split_bounds
    {G_K W_KQ : Type} [Group G_K] [Fintype G_K]
    [AddCommGroup W_KQ] [Module ℚ W_KQ] [FiniteDimensional ℚ W_KQ]
    (mwRepKQ : Representation ℚ G_K W_KQ)
    (eulerK : LocalEulerData G_K)
    (lFunK : FDRep ℂ G_K → (ℂ → ℂ))
    (hlFunK_ana : ∀ ρ, AnalyticOnNhd ℂ (lFunK ρ) Set.univ)
    (hlFunK_euler : HasEulerProduct eulerK lFunK)
    (D : CyclicCMReductionData (⊥ : Subgroup G_K) W_KQ
      (mwRepKQ.comp (⊥ : Subgroup G_K).subtype) (restrictEulerData eulerK (⊥ : Subgroup G_K)))
    (h_split_upper : ∀ (i : Fin D.numFactors) (j : Fin (D.numSplit i)) (σ : D.splitField i j →+* ℝ),
      let _ : ∀ k, (D.stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (D.stabSub k)
      Module.finrank (D.splitField i j) (LinearMap.range (D.splitProjQ i j)) ≤
        analyticOrderNatAt (D.splitLFun i j σ 1) 1) :
    let _ : ∀ k, (D.stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (D.stabSub k)
    let lFunBaseK := lFunK (indSubgroupFDRep (⊥ : Subgroup G_K) (trivialFDRep _))
    Module.finrank ℂ (ratBaseChangeFDRep mwRepKQ) =
      ∑ i : Fin D.numFactors, ∑ j : Fin (D.numSplit i), ∑ _σ : D.splitField i j →+* ℝ,
        Module.finrank (D.splitField i j) (LinearMap.range (D.splitProjQ i j)) ∧
    analyticOrderAt lFunBaseK 1 ≠ ⊤ ∧
    analyticOrderNatAt lFunBaseK 1 =
      ∑ i : Fin D.numFactors, ∑ j : Fin (D.numSplit i), ∑ σ : D.splitField i j →+* ℝ,
        analyticOrderNatAt (D.splitLFun i j σ 1) 1 ∧
    Module.finrank ℂ (ratBaseChangeFDRep mwRepKQ) ≤ analyticOrderNatAt lFunBaseK 1 := by
  let _ : ∀ k, (D.stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (D.stabSub k)
  let lFunBaseK := lFunK (indSubgroupFDRep (⊥ : Subgroup G_K) (trivialFDRep _))
  have h_mw : Nonempty (D.mwRep ≅ resFDRep (⊥ : Subgroup G_K).subtype (ratBaseChangeFDRep mwRepKQ)) :=
    ⟨ratBaseChange_res_iso (⊥ : Subgroup G_K).subtype mwRepKQ⟩
  have hdim_tot : Module.finrank ℂ (ratBaseChangeFDRep mwRepKQ) =
      ∑ i : Fin D.numFactors, ∑ j : Fin (D.numSplit i), ∑ _σ : D.splitField i j →+* ℝ,
        Module.finrank (D.splitField i j) (LinearMap.range (D.splitProjQ i j)) := by
    have h1 : Module.finrank ℂ (ratBaseChangeFDRep mwRepKQ) = Module.finrank ℂ D.mwRep :=
      (finrank_eq_of_fdrep_iso h_mw).symm
    rw [h1, finrank_mwRep_eq_sum_factorMW_of_subsingleton D]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := finrank_eq_of_fdrep_iso ⟨cyclicCMReductionData_step3_mw_iso_proved D i⟩
    change Module.finrank ℂ (D.factorMW i) = _ at h3
    rw [h3, finrank_piFDRep]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [finrank_piFDRep]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact finrank_baseChangeFDRep (Complex.ofRealHom.comp σ) (D.splitRepE i j)
  have h_lFun : lFunBaseK = D.lFun 1 := by
    have htriv_iso : trivialFDRep (⊥ : Subgroup G_K) ≅ oneDimFDRep (1 : (⊥ : Subgroup G_K) →* ℂˣ) :=
      mkFDRepIso (LinearEquiv.refl ℂ ℂ) fun _ x => by change x = (1 : ℂ) • x; simp
    have hlFun_eq1 : lFunBaseK = lFunK (indSubgroupFDRep (⊥ : Subgroup G_K) (oneDimFDRep 1)) :=
      lFun_iso_of_eulerProduct eulerK lFunK hlFunK_ana hlFunK_euler ⟨indMapIso _ htriv_iso⟩
    have hcyc := cyclicCMReductionData_lFun_analytic_and_euler D 1
    rw [hlFun_eq1]
    exact global_lFun_indSubgroup_eq_single eulerK (⊥ : Subgroup G_K) (oneDimFDRep 1)
      (lFunK (indSubgroupFDRep (⊥ : Subgroup G_K) (oneDimFDRep 1))) (D.lFun 1)
      (hlFunK_ana _) hcyc.1 (hlFunK_euler _) hcyc.2.2
  have h_step3_lFun : ∀ (i : Fin D.numFactors) (s : ℂ),
      D.factorLFun i (oneDimFDRep (1 : (D.stabSub i) →* ℂˣ)) s =
        ∏ j : Fin (D.numSplit i), ∏ σ : D.splitField i j →+* ℝ,
          D.splitLFun i j σ (1 : (D.centerFixInStab i) →* ℂˣ) s := by
    intro i s
    have hiso : D.factorLFun i (oneDimFDRep (1 : (D.stabSub i) →* ℂˣ)) =
        D.factorLFun i (indSubgroupFDRep (D.centerFixInStab i) (oneDimFDRep 1)) :=
      lFun_iso_of_eulerProduct (D.factorEuler i) (D.factorLFun i)
        (fun τ => (completed_lFun_entire_and_nonzero_germ _ (D.factorLFun_completed i τ)).1)
        (D.factorLFun_euler i) ⟨(indSubgroup_oneDim_one_iso_of_subsingleton (D.centerFixInStab i)).symm⟩
    rw [hiso]
    exact congrFun (cyclicCMReductionData_step3_lFun_eq D i 1) s
  have hL_eq : lFunBaseK = fun s =>
      ∏ i : Fin D.numFactors, ∏ j : Fin (D.numSplit i), ∏ σ : D.splitField i j →+* ℝ,
        D.splitLFun i j σ 1 s := by
    ext s; rw [h_lFun]
    change (∏ i : Fin D.numFactors, D.factorLFun i (oneDimFDRep ((1 : (⊥ : Subgroup G_K) →* ℂˣ).comp (D.stabSub i).subtype)) s) = _
    refine Finset.prod_congr rfl fun i _ => ?_
    have hcomp1 : (1 : (⊥ : Subgroup G_K) →* ℂˣ).comp (D.stabSub i).subtype = 1 := by ext; rfl
    rw [hcomp1]
    exact h_step3_lFun i s
  have hsplit_ana : ∀ (i : Fin D.numFactors) (j : Fin (D.numSplit i)) (σ : D.splitField i j →+* ℝ),
      AnalyticOnNhd ℂ (D.splitLFun i j σ 1) Set.univ ∧ analyticOrderAt (D.splitLFun i j σ 1) 1 ≠ ⊤ :=
    fun i j σ => completed_lFun_entire_and_nonzero_germ _ (D.splitLFun_completed i j σ 1)
  have hinner_ord : ∀ (i : Fin D.numFactors) (j : Fin (D.numSplit i)),
      AnalyticOnNhd ℂ (fun s => ∏ σ : D.splitField i j →+* ℝ, D.splitLFun i j σ 1 s) Set.univ ∧
      analyticOrderAt (fun s => ∏ σ : D.splitField i j →+* ℝ, D.splitLFun i j σ 1 s) 1 ≠ ⊤ ∧
      analyticOrderNatAt (fun s => ∏ σ : D.splitField i j →+* ℝ, D.splitLFun i j σ 1 s) 1 =
        ∑ σ : D.splitField i j →+* ℝ, analyticOrderNatAt (D.splitLFun i j σ 1) 1 := by
    intro i j
    have hana : AnalyticOnNhd ℂ (fun s => ∏ σ : D.splitField i j →+* ℝ, D.splitLFun i j σ 1 s) Set.univ :=
      fun s hs => Finset.analyticAt_fun_prod Finset.univ fun σ _ => (hsplit_ana i j σ).1 s hs
    have hord := analyticOrderNatAt_finset_prod_eq_sum Finset.univ
      (fun σ => D.splitLFun i j σ 1)
      (fun σ _ => (hsplit_ana i j σ).1)
      (fun σ _ => (hsplit_ana i j σ).2)
    exact ⟨hana, hord.1, hord.2⟩
  have hmid_ord : ∀ i : Fin D.numFactors,
      AnalyticOnNhd ℂ (fun s => ∏ j : Fin (D.numSplit i), ∏ σ : D.splitField i j →+* ℝ,
          D.splitLFun i j σ 1 s) Set.univ ∧
      analyticOrderAt (fun s => ∏ j : Fin (D.numSplit i), ∏ σ : D.splitField i j →+* ℝ,
          D.splitLFun i j σ 1 s) 1 ≠ ⊤ ∧
      analyticOrderNatAt (fun s => ∏ j : Fin (D.numSplit i), ∏ σ : D.splitField i j →+* ℝ,
          D.splitLFun i j σ 1 s) 1 =
        ∑ j : Fin (D.numSplit i), ∑ σ : D.splitField i j →+* ℝ,
          analyticOrderNatAt (D.splitLFun i j σ 1) 1 := by
    intro i
    have hana : AnalyticOnNhd ℂ (fun s => ∏ j : Fin (D.numSplit i), ∏ σ : D.splitField i j →+* ℝ,
        D.splitLFun i j σ 1 s) Set.univ :=
      fun s hs => Finset.analyticAt_fun_prod Finset.univ fun j _ => (hinner_ord i j).1 s hs
    have hord := analyticOrderNatAt_finset_prod_eq_sum Finset.univ
      (fun j s => ∏ σ : D.splitField i j →+* ℝ, D.splitLFun i j σ 1 s)
      (fun j _ => (hinner_ord i j).1) (fun j _ => (hinner_ord i j).2.1)
    refine ⟨hana, hord.1, hord.2.trans (Finset.sum_congr rfl fun j _ => (hinner_ord i j).2.2)⟩
  have htop_ord := analyticOrderNatAt_finset_prod_eq_sum Finset.univ
    (fun i s => ∏ j : Fin (D.numSplit i), ∏ σ : D.splitField i j →+* ℝ, D.splitLFun i j σ 1 s)
    (fun i _ => (hmid_ord i).1) (fun i _ => (hmid_ord i).2.1)
  have hord_ne : analyticOrderAt lFunBaseK 1 ≠ ⊤ := by rw [hL_eq]; exact htop_ord.1
  have hord_sum : analyticOrderNatAt lFunBaseK 1 =
      ∑ i : Fin D.numFactors, ∑ j : Fin (D.numSplit i), ∑ σ : D.splitField i j →+* ℝ,
        analyticOrderNatAt (D.splitLFun i j σ 1) 1 := by
    rw [hL_eq, htop_ord.2]
    exact Finset.sum_congr rfl fun i _ => (hmid_ord i).2.2
  have hle : Module.finrank ℂ (ratBaseChangeFDRep mwRepKQ) ≤ analyticOrderNatAt lFunBaseK 1 := by
    rw [hdim_tot, hord_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ => ?_
    exact h_split_upper i j σ
  exact ⟨hdim_tot, hord_ne, hord_sum, hle⟩

/-! ### Part 2: Proposition 3.6 RM Upper Bound Wiring (`PaperInterfaces 450`, `TeX 1609–1710`) -/

/-- Explicit `m = 0` branch for `SelfAdjointRMSystem.upper_bound_sigmaK`. -/
theorem rm_upper_bound_m_zero (r : ℕ) : (0 : ℕ) ≤ r := Nat.zero_le r

/-- Explicit dimension-one (`g = dim A = 1`) branch with **arbitrary** `m = rk_E A(Y)` (`TeX 1620–1621`):
an elliptic curve over `Y` can have arbitrary Mordell–Weil rank `m ≥ 0` (NOT restricted to `m = 1`).
Handles `m = 0` directly and `m ≥ 1` via the conjugate-curve field comparison on `d_Y = [Y : ℚ]`
conjugate curves (`prop_upper_rm_gain_squeeze`), concluding `m ≤ r`. -/
theorem rm_upper_bound_dim_one (g m r : ℕ) (_hg : g = 1)
    (h_dim1 : 1 ≤ m → ∀ lam : ℕ, 1 ≤ lam →
      ∃ (N_seq : ℕ → ℕ) (p_star err1 err2 : ℕ → ℝ),
        Filter.Tendsto (fun n => (N_seq n : ℝ)) Filter.atTop Filter.atTop ∧
        Filter.Tendsto p_star Filter.atTop Filter.atTop ∧
        Filter.Tendsto err1 Filter.atTop (nhds 0) ∧
        Filter.Tendsto err2 Filter.atTop (nhds 0) ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) * (1 + (p_star n)⁻¹) - err1 n ≤
            (1 + 5 / (N_seq n : ℝ)) *
              ((m : ℝ) * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) +
                (r : ℝ) * (1 + (p_star n)⁻¹) ^ 2 + err2 n)) :
    m ≤ r := by
  by_cases hm0 : m = 0
  · subst hm0; exact rm_upper_bound_m_zero r
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hreal : (m : ℝ) ≤ (r : ℝ) :=
    prop_upper_rm_gain_squeeze.2.2 (m : ℝ) (r : ℝ) (Nat.cast_nonneg m) (h_dim1 hm1)
  exact_mod_cast hreal

/-- **Averaged Four-Interval-Pair `Q`-Sample Bound with Non-Vacuous Irrationality on Good Primes (`TeX 1684–1708`):**
Separates the split matching prime `p*` (which MAY have trace zero!) from a **strictly nonempty,
positively weighted** finite sample of good degree-one first-power primes `q ∈ S_good`
(`S_good.Nonempty`, `0 < ∑ q ∈ S_good, w_good q`, `q ≥ 5`, nonzero trace `a_q ∈ 𝒪_E` with Weil
bound `≤ 2√q` and `q ∣ a_q² → q ∣ a_q`), trace-zero shift primes `S_zero`, and higher-power / bad
prime contributions `E_hi`:
1. Proves `θ_q / π ∉ ℚ` for EVERY good prime `q ∈ S_good` via `prop_upper_rm_angle_irrational`,
   and certifies that at least one positively-weighted `q ∈ S_good` actually witnesses it;
2. Averages the four-interval-pair comparison inequality across the sample (`S_good`, `S_zero`,
   `E_hi`) to deduce the exact upper bound on the averaged `Q` term! -/
theorem averaged_Q_sample_bound
    {E α : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    (ν : E →+* ℝ)
    (S_good S_zero : Finset α)
    (_hgood_nonempty : S_good.Nonempty)
    (q_prime : α → ℕ) (a_trace : α → NumberField.RingOfIntegers E) (θ : α → ℝ)
    (hgood_p : ∀ q ∈ S_good, 5 ≤ q_prime q)
    (hgood_ne : ∀ q ∈ S_good, a_trace q ≠ 0)
    (hgood_weil : ∀ q ∈ S_good, ∀ τ : E →+* ℝ, |τ (a_trace q : E)| ≤ 2 * Real.sqrt (q_prime q : ℝ))
    (hgood_unram : ∀ q ∈ S_good,
      ((q_prime q : NumberField.RingOfIntegers E) ∣ (a_trace q) ^ 2) →
        ((q_prime q : NumberField.RingOfIntegers E) ∣ a_trace q))
    (hgood_cos : ∀ q ∈ S_good, 2 * Real.cos (θ q) = ν (a_trace q : E) / Real.sqrt (q_prime q : ℝ))
    (w_good w_zero Q_good Q_zero : α → ℝ) (B_good B_zero : α → ℝ) (E_hi target err_Q : ℝ)
    (hw_good_nn : ∀ q ∈ S_good, 0 ≤ w_good q)
    (hw_good_pos : 0 < ∑ q ∈ S_good, w_good q)
    (hw_zero_nn : ∀ q ∈ S_zero, 0 ≤ w_zero q)
    (hQ_good_le : ∀ q ∈ S_good, (∀ rat : ℚ, θ q ≠ (rat : ℝ) * Real.pi) → Q_good q ≤ B_good q)
    (hQ_zero_le : ∀ q ∈ S_zero, Q_zero q ≤ B_zero q)
    (hsum_le : (∑ q ∈ S_good, w_good q * B_good q) + (∑ q ∈ S_zero, w_zero q * B_zero q) + E_hi ≤
      target + err_Q) :
    (∀ q ∈ S_good, ∀ rat : ℚ, θ q ≠ (rat : ℝ) * Real.pi) ∧
    (∃ q ∈ S_good, 0 < w_good q ∧ ∀ rat : ℚ, θ q ≠ (rat : ℝ) * Real.pi) ∧
    ((∑ q ∈ S_good, w_good q * Q_good q) + (∑ q ∈ S_zero, w_zero q * Q_zero q) + E_hi ≤
      target + err_Q) := by
  have hirr : ∀ q ∈ S_good, ∀ rat : ℚ, θ q ≠ (rat : ℝ) * Real.pi := fun q hq =>
    prop_upper_rm_angle_irrational (q_prime q) (hgood_p q hq) (a_trace q) (hgood_ne q hq)
      (hgood_weil q hq) (hgood_unram q hq) ν (θ q) (hgood_cos q hq)
  have hex_pos : ∃ q ∈ S_good, 0 < w_good q := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ q ∈ S_good, w_good q ≤ 0 := Finset.sum_nonpos hall
    linarith
  obtain ⟨q₀, hq₀_mem, hq₀_pos⟩ := hex_pos
  refine ⟨hirr, ⟨q₀, hq₀_mem, hq₀_pos, hirr q₀ hq₀_mem⟩, ?_⟩
  have h1 : ∑ q ∈ S_good, w_good q * Q_good q ≤ ∑ q ∈ S_good, w_good q * B_good q :=
    Finset.sum_le_sum fun q hq =>
      mul_le_mul_of_nonneg_left (hQ_good_le q hq (hirr q hq)) (hw_good_nn q hq)
  have h2 : ∑ q ∈ S_zero, w_zero q * Q_zero q ≤ ∑ q ∈ S_zero, w_zero q * B_zero q :=
    Finset.sum_le_sum fun q hq =>
      mul_le_mul_of_nonneg_left (hQ_zero_le q hq) (hw_zero_nn q hq)
  linarith

/-- **Block 4 Theorem 2 (`rm_upper_bound_sigmaK_of_gain_and_Q`, Prop. 3.6 `TeX 1609–1710`):**
Wires the exact coupled gain lower bound, every `W_j` upper bound (`j : Fin (N_seq n)`), and the
averaged four-interval-pair `Q`-comparison (with **`(S_good n).Nonempty` and strictly positive
total weight `0 < ∑ q ∈ S_good n, w_good n q`**, `prop_upper_rm_angle_irrational` proved on every
good prime `q ∈ S_good n`, trace-zero shift bits `S_zero n`, higher-power term `E_hi n`, and NO
nonzero-trace requirement on the split matching prime `p_star n`!) using the **EXACT SAME
`(N_seq n, p_star n)`** across all bounds, concluding **`m ≤ r`**!
Handles `m = 0` directly and `m ≥ 1` (for arbitrary `m` and any `g ≥ 1`) via the exact
`2 ∑ (j+3)/N = N + 5` gain averaging identity and `prop_upper_rm_gain_squeeze`. -/
theorem rm_upper_bound_sigmaK_of_gain_and_Q
    {E α : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    (ν : E →+* ℝ) (m r : ℕ)
    (h_analytic : 1 ≤ m → ∀ lam : ℕ, 1 ≤ lam →
      ∃ (N_seq : ℕ → ℕ) (p_star err_gain err_W err_Q : ℕ → ℝ)
        (gainTerm : ∀ n, Fin (N_seq n) → ℝ)
        (S_good S_zero : ℕ → Finset α)
        (q_prime : ℕ → α → ℕ) (a_trace : ℕ → α → NumberField.RingOfIntegers E) (θ : ℕ → α → ℝ)
        (w_good w_zero Q_good Q_zero B_good B_zero : ℕ → α → ℝ) (E_hi : ℕ → ℝ),
        Filter.Tendsto (fun n => (N_seq n : ℝ)) Filter.atTop Filter.atTop ∧
        Filter.Tendsto p_star Filter.atTop Filter.atTop ∧
        Filter.Tendsto err_gain Filter.atTop (nhds 0) ∧
        Filter.Tendsto err_W Filter.atTop (nhds 0) ∧
        Filter.Tendsto err_Q Filter.atTop (nhds 0) ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          0 < N_seq n ∧
          -- (a) Strictly nonempty, positively weighted good degree-one first-power primes (NOT `p*`!)
          (S_good n).Nonempty ∧
          0 < ∑ q ∈ S_good n, w_good n q ∧
          (∀ q ∈ S_good n,
            5 ≤ q_prime n q ∧ a_trace n q ≠ 0 ∧
            (∀ τ : E →+* ℝ, |τ (a_trace n q : E)| ≤ 2 * Real.sqrt (q_prime n q : ℝ)) ∧
            (((q_prime n q : NumberField.RingOfIntegers E) ∣ (a_trace n q) ^ 2) →
              ((q_prime n q : NumberField.RingOfIntegers E) ∣ a_trace n q)) ∧
            2 * Real.cos (θ n q) = ν (a_trace n q : E) / Real.sqrt (q_prime n q : ℝ)) ∧
          -- (b) Nonnegative sample weights & per-prime Q bounds (using irrationality on `S_good n`
          --     plus trace-zero shift bits `S_zero n` and higher-power term `E_hi n`)
          (∀ q ∈ S_good n, 0 ≤ w_good n q) ∧
          (∀ q ∈ S_zero n, 0 ≤ w_zero n q) ∧
          (∀ q ∈ S_good n, (∀ rat : ℚ, θ n q ≠ (rat : ℝ) * Real.pi) → Q_good n q ≤ B_good n q) ∧
          (∀ q ∈ S_zero n, Q_zero n q ≤ B_zero n q) ∧
          ((∑ q ∈ S_good n, w_good n q * B_good n q) + (∑ q ∈ S_zero n, w_zero n q * B_zero n q) + E_hi n ≤
            (r : ℝ) * (1 + (p_star n)⁻¹) ^ 2 + err_Q n) ∧
          -- (c) Gain lower bound using the EXACT SAME `(N_seq n, p_star n)`
          (2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) * (1 + (p_star n)⁻¹) - err_gain n ≤
            ((N_seq n : ℝ)⁻¹) * ∑ j : Fin (N_seq n), gainTerm n j) ∧
          -- (d) Every `W_j` upper bound using the EXACT SAME `(N_seq n, p_star n)` and averaged `Q`
          (∀ j : Fin (N_seq n),
            gainTerm n j ≤
              (2 * (((j : ℕ) : ℝ) + 3) / (N_seq n : ℝ)) *
                ((m : ℝ) * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) +
                  ((∑ q ∈ S_good n, w_good n q * Q_good n q) +
                   (∑ q ∈ S_zero n, w_zero n q * Q_zero n q) + E_hi n) +
                  err_W n))) :
    m ≤ r := by
  by_cases hm0 : m = 0
  · subst hm0; exact rm_upper_bound_m_zero r
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hreal : (m : ℝ) ≤ (r : ℝ) := by
    refine prop_upper_rm_gain_squeeze.2.2 (m : ℝ) (r : ℝ) (Nat.cast_nonneg m) fun lam hlam => ?_
    obtain ⟨N_seq, p_star, err_gain, err_W, err_Q, gainTerm, S_good, S_zero, q_prime, a_trace, θ,
      w_good, w_zero, Q_good, Q_zero, B_good, B_zero, E_hi, hN, hp, heg, heW, heQ, hev⟩ :=
      h_analytic hm1 lam hlam
    refine ⟨N_seq, p_star, err_gain, fun n => err_Q n + err_W n, hN, hp, heg, ?_, ?_⟩
    · simpa using heQ.add heW
    · filter_upwards [hev] with n hn
      obtain ⟨hNpos, hSgood_ne, hSgood_wpos, hgood, hwg, hwz, hQg, hQz, hQsum, hgain_lb, hWj_ub⟩ := hn
      have hQ_bound := (averaged_Q_sample_bound ν (S_good n) (S_zero n) hSgood_ne
        (q_prime n) (a_trace n) (θ n)
        (fun q hq => (hgood q hq).1)
        (fun q hq => (hgood q hq).2.1)
        (fun q hq => (hgood q hq).2.2.1)
        (fun q hq => (hgood q hq).2.2.2.1)
        (fun q hq => (hgood q hq).2.2.2.2)
        (w_good n) (w_zero n) (Q_good n) (Q_zero n) (B_good n) (B_zero n) (E_hi n)
        ((r : ℝ) * (1 + (p_star n)⁻¹) ^ 2) (err_Q n) hwg hSgood_wpos hwz hQg hQz hQsum).2.2
      set A_lam : ℝ := ((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)
      set Q_avg : ℝ := (∑ q ∈ S_good n, w_good n q * Q_good n q) +
        (∑ q ∈ S_zero n, w_zero n q * Q_zero n q) + E_hi n
      have hNposR : (0 : ℝ) < (N_seq n : ℝ) := Nat.cast_pos.mpr hNpos
      have hweight_nn : ∀ j : Fin (N_seq n), 0 ≤ 2 * (((j : ℕ) : ℝ) + 3) / (N_seq n : ℝ) :=
        fun j => by positivity
      have hsum_j : ∑ j : Fin (N_seq n), gainTerm n j ≤
          (∑ j : Fin (N_seq n), 2 * (((j : ℕ) : ℝ) + 3) / (N_seq n : ℝ)) *
            ((m : ℝ) * A_lam + ((r : ℝ) * (1 + (p_star n)⁻¹) ^ 2 + (err_Q n + err_W n))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := hWj_ub j
        have h2 : (m : ℝ) * A_lam + Q_avg + err_W n ≤
            (m : ℝ) * A_lam + ((r : ℝ) * (1 + (p_star n)⁻¹) ^ 2 + (err_Q n + err_W n)) := by
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (hweight_nn j))
      have hgain_id : ∑ j : Fin (N_seq n), 2 * (((j : ℕ) : ℝ) + 3) / (N_seq n : ℝ) =
          (N_seq n : ℝ) + 5 := by
        have h0 := prop_upper_rm_gain_squeeze.1 (N_seq n) hNpos
        rw [Finset.mul_sum] at h0
        simpa [mul_div_assoc] using h0
      have havg_j : ((N_seq n : ℝ)⁻¹) * ∑ j : Fin (N_seq n), gainTerm n j ≤
          (1 + 5 / (N_seq n : ℝ)) *
            ((m : ℝ) * A_lam + (r : ℝ) * (1 + (p_star n)⁻¹) ^ 2 + (err_Q n + err_W n)) := by
        have hmul := mul_le_mul_of_nonneg_left hsum_j (inv_nonneg.mpr hNposR.le)
        rw [hgain_id] at hmul
        have hdiv : ((N_seq n : ℝ)⁻¹) * ((N_seq n : ℝ) + 5) = 1 + 5 / (N_seq n : ℝ) := by
          field_simp [hNposR.ne']
        have hrhs_eq : ((N_seq n : ℝ)⁻¹) * (((N_seq n : ℝ) + 5) *
              ((m : ℝ) * A_lam + ((r : ℝ) * (1 + (p_star n)⁻¹) ^ 2 + (err_Q n + err_W n)))) =
            (1 + 5 / (N_seq n : ℝ)) *
              ((m : ℝ) * A_lam + (r : ℝ) * (1 + (p_star n)⁻¹) ^ 2 + (err_Q n + err_W n)) := by
          rw [← mul_assoc, hdiv]; ring
        linarith
      exact hgain_lb.trans havg_j
  exact_mod_cast hreal

end BSDArtinCMRM.Proofs
