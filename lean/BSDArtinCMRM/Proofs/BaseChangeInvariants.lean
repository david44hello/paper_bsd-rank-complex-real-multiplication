-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Proofs.RepTheoryCore
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators
open CategoryTheory

/-! ### Track A1: Inflation-Invariants Adjunction (Eliminates `mw_inflation` & `mwSigma_inflation`) -/

/-- Action of `invariantsFDRep π hsurj V` on `π x` agrees with `V.ρ x`. -/
lemma invariantsFDRep_act {G_K G_P : Type} [Group G_K] [Group G_P]
    (π : G_K →* G_P) (hsurj : Function.Surjective π) (V : FDRep ℂ G_K) (x : G_K)
    (v : Representation.invariants (V.ρ.comp π.ker.subtype)) :
    ((invariantsFDRep π hsurj V).ρ (π x) v).1 = V.ρ x v.1 := by
  change V.ρ (Classical.choose (hsurj (π x))) v.1 = V.ρ x v.1
  exact invariants_act_eq_of_map_eq π V (Classical.choose_spec (hsurj (π x))) v

/-- Explicit `ℂ`-linear equivalence `(resFDRep π ρ ⟶ V) ≃ₗ[ℂ] (ρ ⟶ invariantsFDRep π hsurj V)`
for any surjective homomorphism `π : G_K →* G_P` (models Lemma 2.1(iv):
`Hom_{Gal(K/F)}(inf ρ, V_K) ≅ Hom_{Gal(P/F)}(ρ, V_K^{Gal(K/P)})`). -/
noncomputable def inflationInvariantsEquiv {G_K G_P : Type} [Group G_K] [Group G_P]
    (π : G_K →* G_P) (hsurj : Function.Surjective π) (ρ : FDRep ℂ G_P) (V : FDRep ℂ G_K) :
    (resFDRep π ρ ⟶ V) ≃ₗ[ℂ] (ρ ⟶ invariantsFDRep π hsurj V) where
  toFun f := mkFDRepHom
    { toFun := fun (w : ρ) =>
        ⟨fdrepHomLinear f (w : resFDRep π ρ), fun k => by
          have hc := fdrep_hom_comm f (k : G_K) (w : resFDRep π ρ)
          change V.ρ (k : G_K) (fdrepHomLinear f (w : resFDRep π ρ)) =
            fdrepHomLinear f (w : resFDRep π ρ)
          rw [← hc]
          have hk : π k.1 = 1 := k.2
          change fdrepHomLinear f (ρ.ρ (π k.1) w) = fdrepHomLinear f (w : resFDRep π ρ)
          rw [hk, map_one]; rfl⟩
      map_add' := fun u w => Subtype.ext ((fdrepHomLinear f).map_add u w)
      map_smul' := fun c w => Subtype.ext ((fdrepHomLinear f).map_smul c w) }
    (fun g w => by
      obtain ⟨x, rfl⟩ := hsurj g
      apply Subtype.ext
      have hact := invariantsFDRep_act π hsurj V x
        ⟨fdrepHomLinear f (w : resFDRep π ρ), fun k => by
          have hc := fdrep_hom_comm f (k : G_K) (w : resFDRep π ρ)
          change V.ρ (k : G_K) (fdrepHomLinear f (w : resFDRep π ρ)) =
            fdrepHomLinear f (w : resFDRep π ρ)
          rw [← hc]
          have hk : π k.1 = 1 := k.2
          change fdrepHomLinear f (ρ.ρ (π k.1) w) = fdrepHomLinear f (w : resFDRep π ρ)
          rw [hk, map_one]; rfl⟩
      exact (fdrep_hom_comm f x (w : resFDRep π ρ)).trans hact.symm)
  invFun g := mkFDRepHom
    { toFun := fun (w : resFDRep π ρ) => (fdrepHomLinear g (w : ρ)).1
      map_add' := fun u w => congrArg Subtype.val ((fdrepHomLinear g).map_add (u : ρ) (w : ρ))
      map_smul' := fun c w => congrArg Subtype.val ((fdrepHomLinear g).map_smul c (w : ρ)) }
    (fun x (w : resFDRep π ρ) => by
      have hc := congrArg Subtype.val (fdrep_hom_comm g (π x) (w : ρ))
      exact hc.trans (invariantsFDRep_act π hsurj V x (fdrepHomLinear g (w : ρ))))
  map_add' _ _ := fdrepHom_ext fun _ => Subtype.ext rfl
  map_smul' _ _ := fdrepHom_ext fun _ => Subtype.ext rfl
  left_inv _ := fdrepHom_ext fun _ => rfl
  right_inv _ := fdrepHom_ext fun _ => Subtype.ext rfl

/-- Inflation compatibility is a theorem:
`homMultiplicity (resFDRep π ρ) V = homMultiplicity ρ (invariantsFDRep π hsurj V)`. -/
theorem homMultiplicity_inflation_invariants {G_K G_P : Type} [Group G_K] [Group G_P]
    (π : G_K →* G_P) (hsurj : Function.Surjective π) (ρ : FDRep ℂ G_P) (V : FDRep ℂ G_K) :
    homMultiplicity (resFDRep π ρ) V = homMultiplicity ρ (invariantsFDRep π hsurj V) :=
  LinearEquiv.finrank_eq (inflationInvariantsEquiv π hsurj ρ V)

/-- `U`-invariants of `invariantsFDRep π hsurj V` equal `(U.comap π)`-invariants of `V`. -/
theorem finrank_invariants_res_invariantsFDRep {G_K G_P : Type} [Group G_K] [Group G_P]
    (π : G_K →* G_P) (hsurj : Function.Surjective π) (V : FDRep ℂ G_K) (U : Subgroup G_P) :
    Module.finrank ℂ (Representation.invariants (resFDRep U.subtype (invariantsFDRep π hsurj V)).ρ) =
      Module.finrank ℂ (Representation.invariants (V.ρ.comp (U.comap π).subtype)) := by
  have heq : Representation.invariants (resFDRep U.subtype (invariantsFDRep π hsurj V)).ρ ≃ₗ[ℂ]
      Representation.invariants (V.ρ.comp (U.comap π).subtype) :=
    { toFun := fun v =>
        ⟨v.1.1, fun x => by
          have hv : ((invariantsFDRep π hsurj V).ρ (π x.1) v.1).1 = v.1.1 :=
            congrArg Subtype.val (v.2 ⟨π x.1, x.2⟩)
          exact (invariantsFDRep_act π hsurj V x.1 v.1).symm.trans hv⟩
      invFun := fun v =>
        ⟨⟨v.1, fun k => by
          have hk : k.1 ∈ U.comap π := by
            show π k.1 ∈ U
            have hk1 : π k.1 = 1 := k.2
            rw [hk1]; exact U.one_mem
          exact v.2 ⟨k.1, hk⟩⟩,
         fun u => by
          obtain ⟨x, hx⟩ := hsurj u.1
          apply Subtype.ext
          have hvx : x ∈ U.comap π := by
            show π x ∈ U; rw [hx]; exact u.2
          have hact := invariantsFDRep_act π hsurj V x
            ⟨v.1, fun k => v.2 ⟨k.1, by
              show π k.1 ∈ U; have hk1 : π k.1 = 1 := k.2; rw [hk1]; exact U.one_mem⟩⟩
          change ((invariantsFDRep π hsurj V).ρ u.1 _).1 = v.1
          rw [← hx, hact]
          exact v.2 ⟨x, hvx⟩⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  exact LinearEquiv.finrank_eq heq

/-- Full `G_P`-invariants of `invariantsFDRep π hsurj V` equal `G_K`-invariants of `V`. -/
theorem finrank_invariants_invariantsFDRep {G_K G_P : Type} [Group G_K] [Group G_P]
    (π : G_K →* G_P) (hsurj : Function.Surjective π) (V : FDRep ℂ G_K) :
    Module.finrank ℂ (Representation.invariants (invariantsFDRep π hsurj V).ρ) =
      Module.finrank ℂ (Representation.invariants V.ρ) := by
  have heq : Representation.invariants (invariantsFDRep π hsurj V).ρ ≃ₗ[ℂ]
      Representation.invariants V.ρ :=
    { toFun := fun v =>
        ⟨v.1.1, fun x => by
          have hv : ((invariantsFDRep π hsurj V).ρ (π x) v.1).1 = v.1.1 :=
            congrArg Subtype.val (v.2 (π x))
          exact (invariantsFDRep_act π hsurj V x v.1).symm.trans hv⟩
      invFun := fun v =>
        ⟨⟨v.1, fun k => v.2 k.1⟩, fun g => by
          obtain ⟨x, rfl⟩ := hsurj g
          apply Subtype.ext
          exact (invariantsFDRep_act π hsurj V x ⟨v.1, fun k => v.2 k.1⟩).trans (v.2 x)⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  exact LinearEquiv.finrank_eq heq

/-! ### Track A2: Flat Base-Change Invariance of `E`-Dimensions Across Real Embeddings `σ : E ↪ ℝ` -/

/-- `finrank ℂ (baseChangeFDRep σ ρE) = finrank E W`. -/
theorem finrank_baseChangeFDRep {E G W : Type} [Field E] [Group G]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (σ : E →+* ℂ) (ρE : Representation E G W) :
    Module.finrank ℂ (baseChangeFDRep σ ρE) = Module.finrank E W := by
  let _ : Algebra E ℂ := σ.toAlgebra
  let b := Module.finBasis E W
  have hb := b.baseChange ℂ
  change Module.finrank ℂ (TensorProduct E ℂ W) = Module.finrank E W
  rw [Module.finrank_eq_card_basis hb, Module.finrank_eq_card_basis b]
  simp

/-- Flat base change of invariants: for any field embedding `σ : E →+* ℂ` and any finite-dimensional
`E`-representation `ρE` of a group `H`,
`finrank ℂ (invariants (baseChangeRep σ ρE)) = finrank E (invariants ρE)`.
In particular, `dim_ℂ V_{Y, σ}^H = dim_E W^H` is automatically independent of `σ : E ↪ ℝ`! -/
theorem finrank_invariants_baseChange {E H W : Type} [Field E] [Group H]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (σ : E →+* ℂ) (ρE : Representation E H W) :
    Module.finrank ℂ (Representation.invariants (baseChangeFDRep σ ρE).ρ) =
      Module.finrank E (Representation.invariants ρE) := by
  classical
  let _ : Algebra E ℂ := σ.toAlgebra
  let K : Submodule E W := Representation.invariants ρE
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
  let bK : Module.Basis (Fin (Module.finrank E K)) E K := Module.finBasis E K
  let bC : Module.Basis (Fin (Module.finrank E C)) E C := Module.finBasis E C
  let eW : (K × C) ≃ₗ[E] W := Submodule.prodEquivOfIsCompl K C hKC
  let bSum : Module.Basis (Fin (Module.finrank E K) ⊕ Fin (Module.finrank E C)) E W :=
    (bK.prod bC).map eW
  let bSumℂ := bSum.baseChange ℂ
  have hinj_on_C : ∀ c : C, (∀ h : H, ρE h c.1 = c.1) → c = 0 := by
    intro c hc
    have hmemBot : c.1 ∈ K ⊓ C := ⟨hc, c.2⟩
    rw [hKC.inf_eq_bot] at hmemBot
    exact Subtype.ext ((Submodule.mem_bot E).mp hmemBot)
  have hbSum_inl : ∀ i, bSum (Sum.inl i) = (bK i).1 := fun i => by
    have h1 : (bK.prod bC) (Sum.inl i) = (bK i, 0) := by
      simp [Module.Basis.prod_apply]
    rw [Module.Basis.map_apply, h1]
    exact add_zero (bK i).1
  have hbSum_inr : ∀ j, bSum (Sum.inr j) = (bC j).1 := fun j => by
    have h1 : (bK.prod bC) (Sum.inr j) = (0, bC j) := by
      simp [Module.Basis.prod_apply]
    rw [Module.Basis.map_apply, h1]
    exact zero_add (bC j).1
  have hmem_inl : ∀ i : Fin (Module.finrank E K),
      bSumℂ (Sum.inl i) ∈ Representation.invariants (baseChangeRepAlg ρE) := by
    intro i h
    change LinearMap.baseChange ℂ (ρE h) (bSumℂ (Sum.inl i)) = bSumℂ (Sum.inl i)
    rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, hbSum_inl i, (bK i).2 h]
  let T : W →ₗ[E] (H → W) :=
    { toFun := fun w h => ρE h w - w
      map_add' := fun u v => funext fun h => by simp [map_add]; abel
      map_smul' := fun a w => funext fun h => by simp [map_smul, smul_sub] }
  have hTC_inj : Function.Injective (T.comp C.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    apply hinj_on_C c
    intro h
    have h0 : ρE h c.1 - c.1 = 0 := congrFun hc h
    exact sub_eq_zero.mp h0
  have hli_C : LinearIndependent E (fun j : Fin (Module.finrank E C) => T (bC j).1) :=
    bC.linearIndependent.map' (T.comp C.subtype) (LinearMap.ker_eq_bot.mpr hTC_inj)
  have hinr_zero : ∀ (x : TensorProduct E ℂ W),
      x ∈ Representation.invariants (baseChangeRepAlg ρE) →
      ∀ j : Fin (Module.finrank E C), bSumℂ.repr x (Sum.inr j) = 0 := by
    intro x hx
    have hsub : ∀ h : H,
        ∑ j : Fin (Module.finrank E C),
          bSumℂ.repr x (Sum.inr j) • (1 ⊗ₜ[E] (ρE h (bC j).1 - (bC j).1) : TensorProduct E ℂ W) = 0 := by
      intro h
      have hxh : LinearMap.baseChange ℂ (ρE h) x - x = 0 := sub_eq_zero.mpr (hx h)
      have hexp : x = (∑ i, bSumℂ.repr x (Sum.inl i) • bSumℂ (Sum.inl i)) +
          (∑ j, bSumℂ.repr x (Sum.inr j) • bSumℂ (Sum.inr j)) := by
        conv_lhs => rw [← bSumℂ.sum_repr x]
        exact Fintype.sum_sum_type _
      have hact : LinearMap.baseChange ℂ (ρE h) x - x =
          ∑ j, bSumℂ.repr x (Sum.inr j) •
            (LinearMap.baseChange ℂ (ρE h) (bSumℂ (Sum.inr j)) - bSumℂ (Sum.inr j)) := by
        conv_lhs => rw [hexp]
        rw [map_add, map_sum, map_sum]
        have hfix : ∑ i, LinearMap.baseChange ℂ (ρE h) (bSumℂ.repr x (Sum.inl i) • bSumℂ (Sum.inl i)) =
            ∑ i, bSumℂ.repr x (Sum.inl i) • bSumℂ (Sum.inl i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          exact congrArg (bSumℂ.repr x (Sum.inl i) • ·) (hmem_inl i h)
        rw [hfix, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, ← smul_sub]
      rw [hact] at hxh
      rw [← hxh]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [Module.Basis.baseChange_apply, hbSum_inr j, LinearMap.baseChange_tmul, TensorProduct.tmul_sub]
    have hcoord : ∀ (h : H) (s : Fin (Module.finrank E K) ⊕ Fin (Module.finrank E C)),
        ∑ j : Fin (Module.finrank E C),
          bSumℂ.repr x (Sum.inr j) * σ (bSum.repr (T (bC j).1 h) s) = 0 := by
      intro h s
      have h0 := congrArg (fun z => bSumℂ.repr z s) (hsub h)
      simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sum, map_smul,
        Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      change σ (bSum.repr (T (bC j).1 h) s) = bSumℂ.repr ((1 : ℂ) ⊗ₜ[E] T (bC j).1 h) s
      have hrep := bSum.sum_repr (T (bC j).1 h)
      conv_rhs => rw [← hrep]
      rw [TensorProduct.tmul_sum, map_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
      have hterm : ∀ t,
          bSumℂ.repr ((1 : ℂ) ⊗ₜ[E] (bSum.repr (T (bC j).1 h) t • bSum t)) s =
            if t = s then σ (bSum.repr (T (bC j).1 h) t) else 0 := by
        intro t
        have htmul : ((1 : ℂ) ⊗ₜ[E] (bSum.repr (T (bC j).1 h) t • bSum t)) =
            σ (bSum.repr (T (bC j).1 h) t) • bSumℂ t := by
          rw [TensorProduct.tmul_smul, Module.Basis.baseChange_apply, ← algebraMap_smul ℂ]
          rfl
        rw [htmul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hts : t = s
        · subst hts; simp
        · simp [hts]
      simp_rw [hterm]
      simp
    let I := H × (Fin (Module.finrank E K) ⊕ Fin (Module.finrank E C))
    let mat : Fin (Module.finrank E C) → I → E := fun j hs => bSum.repr (T (bC j).1 hs.1) hs.2
    have hli_mat : LinearIndependent E mat := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hT0 : ∑ j, g j • T (bC j).1 = 0 := by
        funext h
        apply bSum.repr.injective
        ext s
        simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
        have h1 : (∑ j, g j • T (bC j).1) h = ∑ j, g j • T (bC j).1 h := by
          simp [Finset.sum_apply]
        rw [h1, map_sum]
        have h2 := congrFun hg (h, s)
        simpa [mat, Finset.sum_apply] using h2
      exact Fintype.linearIndependent_iff.mp hli_C g hT0
    suffices hgen : ∀ (n : ℕ) (v : Fin n → I → E), LinearIndependent E v →
        ∀ (c : Fin n → ℂ), (∀ i : I, ∑ j : Fin n, c j * σ (v j i) = 0) → ∀ j, c j = 0 by
      exact hgen _ mat hli_mat (fun j => bSumℂ.repr x (Sum.inr j)) (fun hs => hcoord hs.1 hs.2)
    intro n
    induction n with
    | zero => intro _ _ _ _ j; exact j.elim0
    | succ n ih =>
      intro v hv c hc
      have hv0_ne : v 0 ≠ 0 := hv.ne_zero 0
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, v 0 i₀ ≠ 0 := Function.ne_iff.mp hv0_ne
      let r : Fin n → E := fun k => v k.succ i₀ / v 0 i₀
      let v' : Fin n → I → E := fun k i => v k.succ i - r k * v 0 i
      have hv' : LinearIndependent E v' := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        let gFull : Fin (n + 1) → E := Fin.cons (-∑ k : Fin n, g k * r k) g
        have hfull : ∑ j : Fin (n + 1), gFull j • v j = 0 := by
          funext i
          rw [Fin.sum_univ_succ]
          simp only [gFull, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Finset.sum_apply, Pi.zero_apply]
          have hgi := congrFun hg i
          simp only [v', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi
          calc -(∑ k : Fin n, g k * r k) * v 0 i + ∑ k : Fin n, g k * v k.succ i
              = ∑ k : Fin n, g k * (v k.succ i - r k * v 0 i) := by
                rw [neg_mul, Finset.sum_mul, neg_add_eq_sub, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ => by ring
            _ = 0 := hgi
        have hgFull0 := Fintype.linearIndependent_iff.mp hv gFull hfull
        intro k
        simpa [gFull] using hgFull0 k.succ
      have hc' : ∀ i : I, ∑ k : Fin n, c k.succ * σ (v' k i) = 0 := by
        intro i
        have h1 := hc i
        have h0 := hc i₀
        rw [Fin.sum_univ_succ] at h1 h0
        have hσ0 : σ (v 0 i₀) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hi₀
        have hc0 : c 0 = -(∑ k : Fin n, c k.succ * σ (v k.succ i₀)) / σ (v 0 i₀) := by
          rw [eq_div_iff hσ0]
          linear_combination h0
        calc ∑ k : Fin n, c k.succ * σ (v' k i)
            = ∑ k : Fin n, (c k.succ * σ (v k.succ i) -
                c k.succ * σ (v k.succ i₀) / σ (v 0 i₀) * σ (v 0 i)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [v', r, map_sub, map_mul, map_div₀]
              ring
          _ = (∑ k : Fin n, c k.succ * σ (v k.succ i)) -
                ((∑ k : Fin n, c k.succ * σ (v k.succ i₀)) / σ (v 0 i₀)) * σ (v 0 i) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
          _ = c 0 * σ (v 0 i) + ∑ k : Fin n, c k.succ * σ (v k.succ i) := by
              rw [hc0]; ring
          _ = 0 := h1
      have htail : ∀ k : Fin n, c k.succ = 0 := ih v' hv' (fun k => c k.succ) hc'
      have hhead : c 0 = 0 := by
        have h0 := hc i₀
        rw [Fin.sum_univ_succ] at h0
        simp only [htail, zero_mul, Finset.sum_const_zero, add_zero] at h0
        have hσ0 : σ (v 0 i₀) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hi₀
        exact (mul_eq_zero.mp h0).resolve_right hσ0
      intro j
      exact Fin.cases hhead htail j
  let equivInv : (Fin (Module.finrank E K) → ℂ) ≃ₗ[ℂ]
      Representation.invariants (baseChangeRepAlg ρE) :=
    { toFun := fun f =>
        ⟨∑ i, f i • bSumℂ (Sum.inl i),
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem_inl i)⟩
      invFun := fun x i => bSumℂ.repr x.1 (Sum.inl i)
      map_add' := fun f g => Subtype.ext (by
        change ∑ i, (f i + g i) • bSumℂ (Sum.inl i) =
          (∑ i, f i • bSumℂ (Sum.inl i)) + (∑ i, g i • bSumℂ (Sum.inl i))
        simp_rw [add_smul, Finset.sum_add_distrib])
      map_smul' := fun a f => Subtype.ext (by
        change ∑ i, (a * f i) • bSumℂ (Sum.inl i) = a • ∑ i, f i • bSumℂ (Sum.inl i)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => mul_smul a (f i) _)
      left_inv := fun f => funext fun i => by
        change bSumℂ.repr (∑ j, f j • bSumℂ (Sum.inl j)) (Sum.inl i) = f i
        rw [map_sum]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
        have hterm : ∀ j, f j * (if Sum.inl j = (Sum.inl i : Fin (Module.finrank E K) ⊕
            Fin (Module.finrank E C)) then (1 : ℂ) else 0) = if j = i then f j else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        simp_rw [hterm]
        simp
      right_inv := fun x => Subtype.ext <| by
        change ∑ i, bSumℂ.repr x.1 (Sum.inl i) • bSumℂ (Sum.inl i) = x.1
        conv_rhs => rw [← bSumℂ.sum_repr x.1]
        rw [Fintype.sum_sum_type]
        have h0 : ∑ j : Fin (Module.finrank E C), bSumℂ.repr x.1 (Sum.inr j) • bSumℂ (Sum.inr j) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hinr_zero x.1 x.2 j, zero_smul]
        rw [h0, add_zero] }
  change Module.finrank ℂ (Representation.invariants (baseChangeRepAlg ρE)) = Module.finrank E K
  rw [← LinearEquiv.finrank_eq equivInv, Module.finrank_fin_fun]

/-- Restriction of `baseChangeFDRep σ ρE` along a homomorphism `φ : H →* G` is definitionally
`baseChangeFDRep σ (ρE.comp φ)`. -/
lemma resFDRep_baseChangeFDRep {E H G W : Type} [Field E] [Group H] [Group G]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (σ : E →+* ℂ) (φ : H →* G) (ρE : Representation E G W) :
    resFDRep φ (baseChangeFDRep σ ρE) = baseChangeFDRep σ (ρE.comp φ) := rfl

end BSDArtinCMRM
