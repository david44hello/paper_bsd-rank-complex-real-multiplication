-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Proofs.AnalyticBridge
public import BSDArtinCMRM.Proofs.EulerProductAnalytic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators

/-! ### Local-to-Global Artin Induction & Factor-Product Euler Identities (Lemma 2.1(iii)–(iv))

Derives global Artin-induction and finite-product `L`-function equalities strictly from:
1. Local Frobenius cyclic-block decompositions on inertia-invariant spaces (`cyclicShiftEndo`,
   matching `cyclicBlockMatrix f A` and `lem_local_artin_cyclic_det`),
2. Exact finite place fibers `π : Place_up → Place_down` and residue-degree cardinality laws
   `q_w = q_v ^ f_w`,
3. Fiberwise infinite-product regrouping (`hasProd_fiberwise`) and finite products of convergent
   Euler products (`hasProd_finset_prod`) on `Re s > 3/2`, and
4. Analytic continuation (`entire_eq_of_eq_on_halfPlane` via `AnalyticOnNhd.eq_of_eventuallyEq`).

No half-plane `L`-function equality is assumed: every global identity is deduced from the local
Frobenius blocks and place-fiber data. -/

/-- Explicit product basis on `∀ i : ι, V i` built from component bases `b i` over finite index
sets. -/
noncomputable def piSigmaBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (b : ∀ i : ι, Module.Basis (κ i) ℂ (V i)) :
    Module.Basis (Σ i : ι, κ i) ℂ (∀ i : ι, V i) :=
  Module.Basis.ofRepr
    { toFun := fun v => Finsupp.equivFunOnFinite.symm fun p => (b p.1).repr (v p.1) p.2
      invFun := fun f i => (b i).repr.symm (Finsupp.equivFunOnFinite.symm fun k => f ⟨i, k⟩)
      map_add' := fun u v => by
        ext ⟨i, k⟩
        change (b i).repr (u i + v i) k = (b i).repr (u i) k + (b i).repr (v i) k
        simp
      map_smul' := fun c v => by
        ext ⟨i, k⟩
        change (b i).repr (c • v i) k = c * (b i).repr (v i) k
        simp
      left_inv := fun v => by
        ext i
        apply (b i).repr.injective
        ext k
        dsimp only
        rw [(b i).repr.apply_symm_apply]
        rfl
      right_inv := fun f => by
        ext ⟨i, k⟩
        change (b i).repr ((b i).repr.symm (Finsupp.equivFunOnFinite.symm fun k => f ⟨i, k⟩)) k =
          f ⟨i, k⟩
        rw [(b i).repr.apply_symm_apply]
        rfl }

lemma piSigmaBasis_repr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (b : ∀ i : ι, Module.Basis (κ i) ℂ (V i)) (v : ∀ i : ι, V i) (i : ι) (k : κ i) :
    (piSigmaBasis b).repr v ⟨i, k⟩ = (b i).repr (v i) k :=
  rfl

lemma piSigmaBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (b : ∀ i : ι, Module.Basis (κ i) ℂ (V i)) (i : ι) (k : κ i) :
    piSigmaBasis b ⟨i, k⟩ = Pi.single i (b i k) := by
  apply (piSigmaBasis b).repr.injective
  ext ⟨j, l⟩
  rw [Module.Basis.repr_self, piSigmaBasis_repr]
  by_cases hij : j = i
  · subst hij
    rw [Pi.single_eq_same, Module.Basis.repr_self]
    by_cases hkl : l = k
    · subst hkl; simp
    · simp [hkl]
  · rw [Pi.single_eq_of_ne hij, map_zero, Finsupp.zero_apply]
    have hne : (⟨i, k⟩ : Σ i, κ i) ≠ ⟨j, l⟩ := fun h => hij (congrArg Sigma.fst h).symm
    simp [hne]

/-- **Basis-Free Cyclic Block Return Determinant Identity:**
For `f ≥ 1`, any finite-dimensional complex space `U`, `T : Module.End ℂ U`, and `c : ℂ`,
`LinearMap.det (id - c • cyclicShiftEndo f T) = LinearMap.det (id - c ^ f • T)`. -/
theorem det_id_sub_smul_cyclicShiftEndo
    (f : ℕ) [NeZero f] {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (T : Module.End ℂ U) (c : ℂ) :
    LinearMap.det (LinearMap.id - c • cyclicShiftEndo f T) =
      LinearMap.det (LinearMap.id - c ^ f • T) := by
  let bU := Module.finBasis ℂ U
  let n := Module.finrank ℂ U
  let bProd : Module.Basis (Fin f × Fin n) ℂ (Fin f → U) :=
    (piSigmaBasis fun _ : Fin f => bU).reindex (Equiv.sigmaEquivProd (Fin f) (Fin n))
  let A : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix bU bU T
  have hmat : LinearMap.toMatrix bProd bProd (cyclicShiftEndo f T) = cyclicBlockMatrix f A := by
    ext ⟨k, i⟩ ⟨l, j⟩
    rw [LinearMap.toMatrix_apply]
    have hb_apply : bProd (l, j) = Pi.single l (bU j) := by
      simpa [bProd] using piSigmaBasis_apply (fun _ : Fin f => bU) l j
    have hrepr : ∀ (w : Fin f → U), bProd.repr w (k, i) = bU.repr (w k) i := fun w => rfl
    rw [hrepr, hb_apply]
    dsimp only [cyclicShiftEndo, LinearMap.coe_mk, AddHom.coe_mk, cyclicBlockMatrix]
    by_cases hlt : k.val + 1 < f
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      by_cases hkl : l.val = k.val + 1
      · simp only [hkl, ↓reduceIte]
        have hl_eq : (⟨k.val + 1, hlt⟩ : Fin f) = l := Fin.ext hkl.symm
        rw [hl_eq, Pi.single_eq_same, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · simp only [hkl, ↓reduceIte]
        have hl_ne : (⟨k.val + 1, hlt⟩ : Fin f) ≠ l := fun h => hkl (congrArg Fin.val h).symm
        rw [Pi.single_eq_of_ne hl_ne, map_zero, Finsupp.zero_apply]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      by_cases h0 : l.val = 0
      · simp only [h0, ↓reduceIte]
        have hl0 : (⟨0, NeZero.pos f⟩ : Fin f) = l := Fin.ext h0.symm
        rw [hl0, Pi.single_eq_same]
        exact (LinearMap.toMatrix_apply bU bU T i j).symm
      · simp only [h0, ↓reduceIte]
        have hl_ne : (⟨0, NeZero.pos f⟩ : Fin f) ≠ l := fun h => h0 (congrArg Fin.val h).symm
        rw [Pi.single_eq_of_ne hl_ne, map_zero, map_zero, Finsupp.zero_apply]
  have hdet_lhs : LinearMap.det (LinearMap.id - c • cyclicShiftEndo f T) =
      (1 - c • cyclicBlockMatrix f A).det := by
    rw [← LinearMap.det_toMatrix bProd, map_sub, map_smul, LinearMap.toMatrix_id, hmat]
  have hdet_rhs : LinearMap.det (LinearMap.id - c ^ f • T) = (1 - c ^ f • A).det := by
    rw [← LinearMap.det_toMatrix bU, map_sub, map_smul, LinearMap.toMatrix_id]
  rw [hdet_lhs, hdet_rhs]
  exact lem_local_artin_cyclic_det f A c

/-- Determinant of a block-diagonal endomorphism on a finite-set dependent product
`(i : S) → V i.1`, proved by `Finset` induction using `LinearMap.det_prodMap`. -/
lemma det_piMap_finset {ι : Type*} [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (T : ∀ i : ι, Module.End ℂ (V i)) (S : Finset ι) :
    LinearMap.det
      ({ toFun := fun (v : ∀ i : S, V i.1) i => T i.1 (v i)
         map_add' := fun u v => funext fun i => (T i.1).map_add (u i) (v i)
         map_smul' := fun c v => funext fun i => (T i.1).map_smul c (v i) } :
        Module.End ℂ (∀ i : S, V i.1)) =
      ∏ i ∈ S, LinearMap.det (T i) := by
  induction S using Finset.induction_on with
  | empty =>
    have heq :
        ({ toFun := fun (v : ∀ i : (∅ : Finset ι), V i.1) i => T i.1 (v i)
           map_add' := fun u v => funext fun i => (T i.1).map_add (u i) (v i)
           map_smul' := fun c v => funext fun i => (T i.1).map_smul c (v i) } :
          Module.End ℂ (∀ i : (∅ : Finset ι), V i.1)) = LinearMap.id := by
      apply LinearMap.ext
      intro v
      funext i
      exact (Finset.notMem_empty i.1 i.2).elim
    rw [heq, LinearMap.det_id, Finset.prod_empty]
  | @insert j S' hj ih =>
    let e : (∀ i : (insert j S' : Finset ι), V i.1) ≃ₗ[ℂ] (V j × (∀ i : S', V i.1)) :=
      { toFun := fun v => (v ⟨j, Finset.mem_insert_self j S'⟩,
          fun i => v ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i =>
          if h : i.1 = j then Eq.mp (congrArg V h.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun v => by
          funext ⟨i, hi⟩
          dsimp only
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨vj, vs⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨i, hi⟩
            have hne : i ≠ j := fun h => hj (h ▸ hi)
            simp [hne] }
    let M_ins : Module.End ℂ (∀ i : (insert j S' : Finset ι), V i.1) :=
      { toFun := fun v i => T i.1 (v i)
        map_add' := fun u v => funext fun i => (T i.1).map_add (u i) (v i)
        map_smul' := fun c v => funext fun i => (T i.1).map_smul c (v i) }
    let M_sub : Module.End ℂ (∀ i : S', V i.1) :=
      { toFun := fun v i => T i.1 (v i)
        map_add' := fun u v => funext fun i => (T i.1).map_add (u i) (v i)
        map_smul' := fun c v => funext fun i => (T i.1).map_smul c (v i) }
    have hconj : (T j).prodMap M_sub =
        (e : _ →ₗ[ℂ] _) ∘ₗ M_ins ∘ₗ (e.symm : _ →ₗ[ℂ] _) := by
      apply LinearMap.ext
      rintro ⟨vj, vs⟩
      apply Prod.ext
      · simp [e, M_ins, M_sub]
      · funext ⟨i, hi⟩
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [e, M_ins, M_sub, hne]
    have hdet_eq : LinearMap.det M_ins = LinearMap.det ((T j).prodMap M_sub) := by
      rw [hconj, LinearMap.det_conj]
    rw [hdet_eq, LinearMap.det_prodMap, ih, Finset.prod_insert hj]

/-- Determinant of a block-diagonal endomorphism on a finite product `(i : ι) → V i`. -/
lemma det_piMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (T : ∀ i : ι, Module.End ℂ (V i)) :
    LinearMap.det
      ({ toFun := fun v i => T i (v i)
         map_add' := fun u v => by ext i; exact map_add (T i) (u i) (v i)
         map_smul' := fun c v => by ext i; exact map_smul (T i) c (v i) } :
        Module.End ℂ (∀ i : ι, V i)) =
      ∏ i : ι, LinearMap.det (T i) := by
  let e : (∀ i : ι, V i) ≃ₗ[ℂ] (∀ i : (Finset.univ : Finset ι), V i.1) :=
    { toFun := fun v i => v i.1
      invFun := fun v i => v ⟨i, Finset.mem_univ i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let M_all : Module.End ℂ (∀ i : ι, V i) :=
    { toFun := fun v i => T i (v i)
      map_add' := fun u v => by ext i; exact map_add (T i) (u i) (v i)
      map_smul' := fun c v => by ext i; exact map_smul (T i) c (v i) }
  let M_univ : Module.End ℂ (∀ i : (Finset.univ : Finset ι), V i.1) :=
    { toFun := fun v i => T i.1 (v i)
      map_add' := fun u v => funext fun i => (T i.1).map_add (u i) (v i)
      map_smul' := fun c v => funext fun i => (T i.1).map_smul c (v i) }
  have hconj : M_univ = (e : _ →ₗ[ℂ] _) ∘ₗ M_all ∘ₗ (e.symm : _ →ₗ[ℂ] _) := by
    ext v i; rfl
  have hdet_eq : LinearMap.det M_all = LinearMap.det M_univ := by
    rw [hconj, LinearMap.det_conj]
  exact hdet_eq.trans (det_piMap_finset T Finset.univ)

/-- Power compatibility `((q : ℂ) ^ (-s)) ^ f = ((q ^ f : ℝ) : ℂ) ^ (-s)` for `q > 0` and
`f : ℕ`. -/
lemma cpow_neg_pow_eq_pow_cpow_neg {q : ℝ} (hq : 0 < q) (f : ℕ) (s : ℂ) :
    ((q : ℂ) ^ (-s)) ^ f = ((q ^ f : ℝ) : ℂ) ^ (-s) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hqf_pos : 0 < q ^ f := pow_pos hq f
  have hqfC : ((q ^ f : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqf_pos.ne'
  rw [Complex.cpow_def_of_ne_zero hqC, Complex.cpow_def_of_ne_zero hqfC, ← Complex.exp_nat_mul]
  congr 1
  rw [← Complex.ofReal_log hq.le, ← Complex.ofReal_log hqf_pos.le, Real.log_pow]
  push_cast
  ring

/-- **Local Artin Induction / Place-Fiber Block Decomposition Identity (Lemma 2.1(iii)):**
If a downstairs local Frobenius endomorphism `F_v : Module.End ℂ V_v` at a place with residue
cardinality `q_v > 1` is linearly conjugate to the direct sum over a finite fiber `W_v` of
cyclic block shifts `cyclicShiftEndo (f w) (F_w)` with residue degrees `f w ≥ 1`, then for
every `s : ℂ`:
`det(I - q_v^{-s} F_v)⁻¹ = ∏ w : W_v, det(I - (q_v^{f w})^{-s} F_w)⁻¹`. -/
theorem localEulerFactor_cyclic_block_eq
    {W_v V_v : Type*} [Fintype W_v]
    [AddCommGroup V_v] [Module ℂ V_v] [FiniteDimensional ℂ V_v]
    (q_v : ℝ) (hq : 1 < q_v)
    (f : W_v → ℕ) [∀ w, NeZero (f w)]
    (U : W_v → Type*) [∀ w, AddCommGroup (U w)] [∀ w, Module ℂ (U w)]
    [∀ w, FiniteDimensional ℂ (U w)]
    (F_v : Module.End ℂ V_v) (F_up : ∀ w : W_v, Module.End ℂ (U w))
    (e : V_v ≃ₗ[ℂ] (∀ w : W_v, Fin (f w) → U w))
    (hconj : ∀ (x : V_v) (w : W_v),
      e (F_v x) w = cyclicShiftEndo (f w) (F_up w) (e x w))
    (s : ℂ) :
    (LinearMap.det (LinearMap.id - ((q_v : ℝ) : ℂ) ^ (-s) • F_v))⁻¹ =
      ∏ w : W_v,
        (LinearMap.det (LinearMap.id - ((q_v ^ (f w) : ℝ) : ℂ) ^ (-s) • F_up w))⁻¹ := by
  classical
  let T_pi : Module.End ℂ (∀ w : W_v, Fin (f w) → U w) :=
    { toFun := fun v w => cyclicShiftEndo (f w) (F_up w) (v w)
      map_add' := fun u v => funext fun w =>
        (cyclicShiftEndo (f w) (F_up w)).map_add (u w) (v w)
      map_smul' := fun c v => funext fun w =>
        (cyclicShiftEndo (f w) (F_up w)).map_smul c (v w) }
  have hconj_pi : ∀ x : V_v, e (F_v x) = T_pi (e x) := fun x => funext fun w => hconj x w
  have hdet_eq : LinearMap.det (LinearMap.id - ((q_v : ℝ) : ℂ) ^ (-s) • F_v) =
      LinearMap.det (LinearMap.id - ((q_v : ℝ) : ℂ) ^ (-s) • T_pi) :=
    det_id_sub_smul_conj e F_v T_pi hconj_pi _
  let compEndo : ∀ w : W_v, Module.End ℂ (Fin (f w) → U w) :=
    fun w => LinearMap.id - ((q_v : ℝ) : ℂ) ^ (-s) • cyclicShiftEndo (f w) (F_up w)
  have hsub_eq :
      LinearMap.id - ((q_v : ℝ) : ℂ) ^ (-s) • T_pi =
      ({ toFun := fun v w => compEndo w (v w)
         map_add' := fun u v => funext fun w => (compEndo w).map_add (u w) (v w)
         map_smul' := fun c v => funext fun w => (compEndo w).map_smul c (v w) } :
        Module.End ℂ (∀ w : W_v, Fin (f w) → U w)) := by
    ext v w k
    rfl
  rw [hdet_eq, hsub_eq, det_piMap compEndo, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  congr 1
  dsimp only [compEndo]
  rw [det_id_sub_smul_cyclicShiftEndo (f w) (F_up w) (((q_v : ℝ) : ℂ) ^ (-s)),
    cpow_neg_pow_eq_pow_cpow_neg (by linarith : 0 < q_v) (f w) s]

/-- **Fiberwise Infinite-Product Regrouping:**
If `g : W → ℂ` has infinite product `L` (`HasProd g L`) and `π : W → V` has finite fibers
`∀ v, Fintype {w : W // π w = v}`, then the fiberwise products `v ↦ ∏ w : {w // π w = v}, g w`
have the exact same infinite product `L`. -/
lemma hasProd_fiberwise {W V : Type*} (π : W → V)
    [∀ v : V, Fintype {w : W // π w = v}]
    {g : W → ℂ} {L : ℂ} (hg : HasProd g L) :
    HasProd (fun v : V => ∏ w : {w : W // π w = v}, g w.1) L := by
  classical
  let pull : Finset V → Finset W :=
    fun S => S.biUnion fun v => (Finset.univ : Finset {w : W // π w = v}).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hpull_prod : ∀ S : Finset V,
      ∏ v ∈ S, (∏ w : {w : W // π w = v}, g w.1) = ∏ w ∈ pull S, g w := by
    intro S
    rw [Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [Finset.prod_map]
      rfl
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        Subtype.exists] at hw₁ hw₂
      obtain ⟨_, h1, rfl⟩ := hw₁
      obtain ⟨_, h2, heq⟩ := hw₂
      exact hne (h1.symm.trans (heq ▸ h2))
  have hpull_tendsto : Filter.Tendsto pull Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro T
    refine ⟨T.image π, fun S hS w hw => ?_⟩
    simp only [pull, Finset.mem_biUnion, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, Subtype.exists]
    exact ⟨π w, hS (Finset.mem_image_of_mem π hw), w, rfl, rfl⟩
  unfold HasProd
  have heq : (fun S : Finset V => ∏ v ∈ S, ∏ w : {w : W // π w = v}, g w.1) =
      (fun T : Finset W => ∏ w ∈ T, g w) ∘ pull := funext hpull_prod
  rw [heq]
  exact hg.comp hpull_tendsto

/-- Finite product of convergent infinite products over the same index type `P`. -/
lemma hasProd_finset_prod {P ι : Type*} (S : Finset ι)
    (f : ι → P → ℂ) (a : ι → ℂ) (hf : ∀ i ∈ S, HasProd (f i) (a i)) :
    HasProd (fun v : P => ∏ i ∈ S, f i v) (∏ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert j S hj ih =>
    have hfun : (fun v : P => ∏ i ∈ insert j S, f i v) =
        fun v => f j v * ∏ i ∈ S, f i v := by
      ext v; exact Finset.prod_insert hj
    rw [hfun, Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j S)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Global Artin Induction from Local Cyclic Frobenius Blocks & Place Fibers (Lemma 2.1(iii)):**
Given downstairs and upstairs `LocalEulerData` with entire `L`-functions `L_down`, `L_up` having
Euler products on `Re s > 3/2`, a place projection `π : D_up.Place → D_down.Place` with finite
fibers, residue degrees `f w ≥ 1` satisfying `D_up.q w = (D_down.q (π w)) ^ (f w)`, and at every
downstairs place `v` a `ℂ`-linear equivalence intertwining `localFrobEndo D_down v ρ_down` with the
direct sum over `w ∈ π⁻¹(v)` of `cyclicShiftEndo (f w) (localFrobEndo D_up w ρ_up)`, proves
`L_down = L_up` on all of `ℂ`. -/
theorem global_artin_induction_of_place_fibers
    {G_down G_up : Type} [Group G_down] [Group G_up]
    (D_down : LocalEulerData G_down) (D_up : LocalEulerData G_up)
    (ρ_down : FDRep ℂ G_down) (ρ_up : FDRep ℂ G_up)
    (L_down L_up : ℂ → ℂ)
    (h_ana_down : AnalyticOnNhd ℂ L_down Set.univ)
    (h_ana_up : AnalyticOnNhd ℂ L_up Set.univ)
    (h_euler_down : ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      HasProd (fun v : D_down.Place => localEulerFactor D_down v ρ_down s) (L_down s))
    (h_euler_up : ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      HasProd (fun w : D_up.Place => localEulerFactor D_up w ρ_up s) (L_up s))
    (π : D_up.Place → D_down.Place)
    [∀ v : D_down.Place, Fintype {w : D_up.Place // π w = v}]
    (f : D_up.Place → ℕ) [∀ w, NeZero (f w)]
    (hq_eq : ∀ w : D_up.Place, D_up.q w = (D_down.q (π w)) ^ (f w))
    (hlocal : ∀ v : D_down.Place,
      ∃ e : localInvSpace D_down v ρ_down ≃ₗ[ℂ]
          (∀ w : {w : D_up.Place // π w = v}, Fin (f w.1) → localInvSpace D_up w.1 ρ_up),
        ∀ (x : localInvSpace D_down v ρ_down) (w : {w : D_up.Place // π w = v}),
          e (localFrobEndo D_down v ρ_down x) w =
            cyclicShiftEndo (f w.1) (localFrobEndo D_up w.1 ρ_up) (e x w)) :
    L_down = L_up := by
  refine entire_eq_of_eq_on_halfPlane h_ana_down h_ana_up fun s hs => ?_
  have h1 := h_euler_down s hs
  have h2 := hasProd_fiberwise π (h_euler_up s hs)
  have hfun : (fun v : D_down.Place => localEulerFactor D_down v ρ_down s) =
      (fun v : D_down.Place =>
        ∏ w : {w : D_up.Place // π w = v}, localEulerFactor D_up w.1 ρ_up s) := by
    ext v
    obtain ⟨e, hconj⟩ := hlocal v
    have hblk := localEulerFactor_cyclic_block_eq (D_down.q v) (D_down.hq v)
      (fun w : {w : D_up.Place // π w = v} => f w.1)
      (fun w => localInvSpace D_up w.1 ρ_up)
      (localFrobEndo D_down v ρ_down)
      (fun w => localFrobEndo D_up w.1 ρ_up) e hconj s
    change (LinearMap.det (LinearMap.id - ((D_down.q v : ℝ) : ℂ) ^ (-s) •
        localFrobEndo D_down v ρ_down))⁻¹ = _
    rw [hblk]
    refine Finset.prod_congr rfl fun w _ => ?_
    unfold localEulerFactor
    rw [hq_eq w.1, w.2]
  rw [hfun] at h1
  exact h1.unique h2

/-- Every inertia-invariant space `localInvSpace D v ρ` is finite-dimensional over `ℂ`. -/
lemma localInvSpace_finiteDimensional {G : Type} [Group G] (D : LocalEulerData G)
    (v : D.Place) (ρ : FDRep ℂ G) : FiniteDimensional ℂ (localInvSpace D v ρ) :=
  inferInstance

/-- **Global Finite-Product Factorization from Local Block Decompositions & Place Fibers**
(models `IsogenousProductSystem.lFun_eq`, `CyclicCMReductionData.lFun_step1_eq`, and
`CyclicCMReductionData.step3_lFun_eq` uniformly):
Given a combined `LocalEulerData G_tot` with entire `L_tot` and a finite family `i : ι` of factor
`LocalEulerData (G_i i)` with entire `L_i i`, each with finite place fibers `π i : Place_i → Place_tot`
and residue degrees `f i w ≥ 1` satisfying `(D_i i).q w = (D_tot.q (π i w)) ^ (f i w)`, if at every
base place `v : D_tot.Place` the combined Frobenius endomorphism `localFrobEndo D_tot v ρ_tot` is
linearly conjugate to the direct sum over `i : ι` and `w ∈ (π i)⁻¹(v)` of the cyclic block shifts
`cyclicShiftEndo (f i w) (localFrobEndo (D_i i) w (ρ_i i))`, then on all of `ℂ`:
`∀ s : ℂ, L_tot s = ∏ i : ι, L_i i s`. -/
theorem global_finite_product_of_local_block_decomp
    {ι G_tot : Type} [Fintype ι] [Group G_tot]
    (D_tot : LocalEulerData G_tot) (ρ_tot : FDRep ℂ G_tot) (L_tot : ℂ → ℂ)
    (h_ana_tot : AnalyticOnNhd ℂ L_tot Set.univ)
    (h_euler_tot : ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      HasProd (fun v : D_tot.Place => localEulerFactor D_tot v ρ_tot s) (L_tot s))
    (G_i : ι → Type) [∀ i, Group (G_i i)]
    (D_i : ∀ i, LocalEulerData (G_i i)) (ρ_i : ∀ i, FDRep ℂ (G_i i)) (L_i : ι → ℂ → ℂ)
    (h_ana_i : ∀ i, AnalyticOnNhd ℂ (L_i i) Set.univ)
    (h_euler_i : ∀ (i : ι) (s : ℂ), (3 / 2 : ℝ) < s.re →
      HasProd (fun w : (D_i i).Place => localEulerFactor (D_i i) w (ρ_i i) s) (L_i i s))
    (π : ∀ i : ι, (D_i i).Place → D_tot.Place)
    [hfin_fib : ∀ i v, Fintype {w : (D_i i).Place // π i w = v}]
    (f : ∀ i : ι, (D_i i).Place → ℕ) [∀ i w, NeZero (f i w)]
    (hq_eq : ∀ (i : ι) (w : (D_i i).Place), (D_i i).q w = (D_tot.q (π i w)) ^ (f i w))
    (hlocal : ∀ v : D_tot.Place,
      ∃ e : localInvSpace D_tot v ρ_tot ≃ₗ[ℂ]
          (∀ p : (Σ i : ι, {w : (D_i i).Place // π i w = v}),
            Fin (f p.1 p.2.1) → localInvSpace (D_i p.1) p.2.1 (ρ_i p.1)),
        ∀ (x : localInvSpace D_tot v ρ_tot)
          (p : Σ i : ι, {w : (D_i i).Place // π i w = v}),
          e (localFrobEndo D_tot v ρ_tot x) p =
            cyclicShiftEndo (f p.1 p.2.1) (localFrobEndo (D_i p.1) p.2.1 (ρ_i p.1)) (e x p)) :
    ∀ s : ℂ, L_tot s = ∏ i : ι, L_i i s := by
  have h_ana_prod : AnalyticOnNhd ℂ (fun s => ∏ i : ι, L_i i s) Set.univ := by
    intro s hs
    have hprod : ∀ S : Finset ι, AnalyticAt ℂ (fun z => ∏ i ∈ S, L_i i z) s := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simpa using (analyticAt_const (v := (1 : ℂ)))
      | @insert j S hj ih =>
        have hstep : (fun z => ∏ i ∈ insert j S, L_i i z) =
            fun z => L_i j z * ∏ i ∈ S, L_i i z := by
          ext z; exact Finset.prod_insert hj
        rw [hstep]
        exact (h_ana_i j s hs).mul ih
    exact hprod Finset.univ
  have heq_fn : L_tot = fun s => ∏ i : ι, L_i i s := by
    refine entire_eq_of_eq_on_halfPlane h_ana_tot h_ana_prod fun s hs => ?_
    have h1 := h_euler_tot s hs
    have hfib := fun i : ι =>
      @hasProd_fiberwise (D_i i).Place D_tot.Place (π i) (hfin_fib i)
        (fun w => localEulerFactor (D_i i) w (ρ_i i) s) (L_i i s) (h_euler_i i s hs)
    have h2 := hasProd_finset_prod Finset.univ
      (fun i v => @Finset.prod _ _ _ (@Finset.univ _ (hfin_fib i v))
        (fun w => localEulerFactor (D_i i) w.1 (ρ_i i) s))
      (fun i => L_i i s) (fun i _ => hfib i)
    have hfun : (fun v : D_tot.Place => localEulerFactor D_tot v ρ_tot s) =
        (fun v : D_tot.Place => ∏ i : ι,
          @Finset.prod _ _ _ (@Finset.univ _ (hfin_fib i v))
            (fun w => localEulerFactor (D_i i) w.1 (ρ_i i) s)) := by
      ext v
      obtain ⟨e, hconj⟩ := hlocal v
      let _ : ∀ i : ι, Fintype {w : (D_i i).Place // π i w = v} := fun i => hfin_fib i v
      have _ : ∀ p : (Σ i : ι, {w : (D_i i).Place // π i w = v}),
          FiniteDimensional ℂ (localInvSpace (D_i p.1) p.2.1 (ρ_i p.1)) :=
        fun p => localInvSpace_finiteDimensional (D_i p.1) p.2.1 (ρ_i p.1)
      have _ : FiniteDimensional ℂ (localInvSpace D_tot v ρ_tot) :=
        localInvSpace_finiteDimensional D_tot v ρ_tot
      let g_sig : (Σ i : ι, {w : (D_i i).Place // π i w = v}) → ℂ :=
        fun p => localEulerFactor (D_i p.1) p.2.1 (ρ_i p.1) s
      have hblk := localEulerFactor_cyclic_block_eq (D_tot.q v) (D_tot.hq v)
        (fun p : (Σ i : ι, {w : (D_i i).Place // π i w = v}) => f p.1 p.2.1)
        (fun p => localInvSpace (D_i p.1) p.2.1 (ρ_i p.1))
        (localFrobEndo D_tot v ρ_tot)
        (fun p => localFrobEndo (D_i p.1) p.2.1 (ρ_i p.1)) e hconj s
      have hsig_eq : localEulerFactor D_tot v ρ_tot s = ∏ p, g_sig p :=
        hblk.trans (Finset.prod_congr rfl fun p _ => by
          have hq_p : (D_tot.q v) ^ (f p.1 p.2.1) = (D_i p.1).q p.2.1 := by
            rw [hq_eq p.1 p.2.1, p.2.2]
          dsimp only [g_sig]
          unfold localEulerFactor
          rw [hq_p])
      exact hsig_eq.trans (Fintype.prod_sigma g_sig)
    rw [hfun] at h1
    exact h1.unique h2
  intro s
  exact congrFun heq_fn s

/-- Wrapper calling `global_finite_product_of_local_block_decomp` directly from
`HasLocalBlockDecomp`. -/
theorem global_finite_product_of_hasLocalBlockDecomp
    {ι G_tot : Type} [Fintype ι] [Group G_tot]
    (D_tot : LocalEulerData G_tot) (ρ_tot : FDRep ℂ G_tot) (L_tot : ℂ → ℂ)
    (h_ana_tot : AnalyticOnNhd ℂ L_tot Set.univ)
    (h_euler_tot : ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      HasProd (fun v : D_tot.Place => localEulerFactor D_tot v ρ_tot s) (L_tot s))
    (G_i : ι → Type) [∀ i, Group (G_i i)]
    (D_i : ∀ i, LocalEulerData (G_i i)) (ρ_i : ∀ i, FDRep ℂ (G_i i)) (L_i : ι → ℂ → ℂ)
    (h_ana_i : ∀ i, AnalyticOnNhd ℂ (L_i i) Set.univ)
    (h_euler_i : ∀ (i : ι) (s : ℂ), (3 / 2 : ℝ) < s.re →
      HasProd (fun w : (D_i i).Place => localEulerFactor (D_i i) w (ρ_i i) s) (L_i i s))
    (hblk : HasLocalBlockDecomp D_tot ρ_tot G_i D_i ρ_i) :
    ∀ s : ℂ, L_tot s = ∏ i : ι, L_i i s := by
  obtain ⟨π, hfin, f, hf, hq_eq, hlocal⟩ := hblk
  let _ : ∀ i v, Fintype {w : (D_i i).Place // π i w = v} := hfin
  let _ : ∀ i w, NeZero (f i w) := hf
  exact global_finite_product_of_local_block_decomp D_tot ρ_tot L_tot h_ana_tot h_euler_tot
    G_i D_i ρ_i L_i h_ana_i h_euler_i π f hq_eq hlocal

end BSDArtinCMRM.Proofs
