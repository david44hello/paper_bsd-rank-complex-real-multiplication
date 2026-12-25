-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Proofs.RepTheoryCore
public import BSDArtinCMRM.Proofs.EulerProductAnalytic
public import BSDArtinCMRM.Proofs.AssemblyReductions
public import BSDArtinCMRM.Proofs.Prop64EKernel
public import BSDArtinCMRM.Proofs.LocalArtinInduction
public import BSDArtinCMRM.Proofs.Block1InterfaceWiring
public import BSDArtinCMRM.Proofs.EquivarianceAndIntegratedProp64
public import BSDArtinCMRM.Proofs.Block5FullClosure
public import BSDArtinCMRM.Inputs.Assembly
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators
open CategoryTheory

/-! ### Track A3, A4 & A5: Generalized Cyclic Induction Decomposition & Twisted Automorphism Scaling -/

/-- Exact isomorphism `indSubgroupFDRep H (piFDRep V) ≅ piFDRep (fun i => indSubgroupFDRep H (V i))`. -/
noncomputable def indPiIso {G ι : Type} [Group G] [Fintype G] [Fintype ι]
    (H : Subgroup G) (V : ι → FDRep ℂ H) :
    indSubgroupFDRep H (piFDRep V) ≅ piFDRep (fun i => indSubgroupFDRep H (V i)) :=
  mkFDRepIso
    { toFun := fun f i => ⟨fun g => f.1 g i, fun h g => congrFun (f.2 h g) i⟩
      invFun := fun fs => ⟨fun g i => (fs i).1 g, fun h g => funext fun i => (fs i).2 h g⟩
      map_add' := fun _ _ => funext fun _ => Subtype.ext rfl
      map_smul' := fun _ _ => funext fun _ => Subtype.ext rfl
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => funext fun _ => Subtype.ext rfl }
    (fun _ _ => funext fun _ => Subtype.ext rfl)

/-- Exact isomorphism `indSubgroupFDRep H (prodFDRep V W) ≅ prodFDRep (indSubgroupFDRep H V) (indSubgroupFDRep H W)`. -/
noncomputable def indProdIso {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (V W : FDRep ℂ H) :
    indSubgroupFDRep H (prodFDRep V W) ≅ prodFDRep (indSubgroupFDRep H V) (indSubgroupFDRep H W) :=
  mkFDRepIso
    { toFun := fun f =>
        (⟨fun g => (f.1 g).1, fun h g => congrArg Prod.fst (f.2 h g)⟩,
         ⟨fun g => (f.1 g).2, fun h g => congrArg Prod.snd (f.2 h g)⟩)
      invFun := fun p =>
        ⟨fun g => (p.1.1 g, p.2.1 g), fun h g => Prod.ext (p.1.2 h g) (p.2.2 h g)⟩
      map_add' := fun _ _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun _ _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
    (fun _ _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

/-- Analytic order of a finite product of analytic non-zero-germ functions is the sum of orders. -/
lemma analyticOrderNatAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hana : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) Set.univ ∧ analyticOrderAt (f i) 1 ≠ ⊤) :
    AnalyticOnNhd ℂ (fun z => ∏ i ∈ s, f i z) Set.univ ∧
    analyticOrderAt (fun z => ∏ i ∈ s, f i z) 1 ≠ ⊤ ∧
    analyticOrderNatAt (fun z => ∏ i ∈ s, f i z) 1 = ∑ i ∈ s, analyticOrderNatAt (f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using (analyticOnNhd_const (𝕜 := ℂ) (v := (1 : ℂ)) (s := Set.univ)), ?_, ?_⟩
    · simp only [Finset.prod_empty, ne_eq, analyticOrderAt_eq_top]
      intro h
      have h1 : (1 : ℂ) = 0 := h.self_of_nhds
      exact one_ne_zero h1
    · have h0 : analyticOrderAt (fun _ : ℂ => (1 : ℂ)) 1 = 0 := by
        rw [AnalyticAt.analyticOrderAt_eq_zero (analyticAt_const)]
        exact one_ne_zero
      simp [analyticOrderNatAt, h0]
  | insert a s ha ih =>
    have hfa := hana a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hana i (Finset.mem_insert_of_mem hi))
    have hfn : (fun z => ∏ i ∈ insert a s, f i z) = f a * (fun z => ∏ i ∈ s, f i z) := by
      ext z; exact Finset.prod_insert ha
    rw [hfn, Finset.sum_insert ha]
    have hana_prod : AnalyticOnNhd ℂ (f a * (fun z => ∏ i ∈ s, f i z)) Set.univ :=
      hfa.1.mul ih'.1
    have hord_mul : analyticOrderAt (f a * (fun z => ∏ i ∈ s, f i z)) 1 =
        analyticOrderAt (f a) 1 + analyticOrderAt (fun z => ∏ i ∈ s, f i z) 1 :=
      analyticOrderAt_mul (hfa.1 1 (Set.mem_univ 1)) (ih'.1 1 (Set.mem_univ 1))
    have hne : analyticOrderAt (f a * (fun z => ∏ i ∈ s, f i z)) 1 ≠ ⊤ := by
      rw [hord_mul]
      exact WithTop.add_ne_top.mpr ⟨hfa.2, ih'.2.1⟩
    refine ⟨hana_prod, hne, ?_⟩
    rw [analyticOrderNatAt_mul (hfa.1 1 (Set.mem_univ 1)) (ih'.1 1 (Set.mem_univ 1))
      hfa.2 ih'.2.1, ih'.2.2]

/-- Transitivity of induction from the trivial subgroup:
`Ind_H^G (Ind_⊥^H 1) ≅ Ind_⊥^G 1`. -/
noncomputable def indTransBotIso {G : Type} [Group G] [Fintype G] (H : Subgroup G) [Fintype H] :
    indSubgroupFDRep H (indSubgroupFDRep (⊥ : Subgroup H) (trivialFDRep _)) ≅
      indSubgroupFDRep (⊥ : Subgroup G) (trivialFDRep _) :=
  mkFDRepIso
    { toFun := fun f =>
        ⟨fun g => (f.1 g).1 1, fun k g => by
          have hk : (k : G) = 1 := Subgroup.mem_bot.mp k.2
          change (f.1 ((k : G) * g)).1 1 = (f.1 g).1 1
          rw [hk, one_mul]⟩
      invFun := fun F =>
        ⟨fun g => ⟨fun h => F.1 ((h : G) * g), fun k h => by
          have hk : (k : H) = 1 := Subgroup.mem_bot.mp k.2
          change F.1 ((((k : H) * h : H) : G) * g) = F.1 ((h : G) * g)
          rw [hk, one_mul]⟩,
         fun h g => by
          apply Subtype.ext; funext x
          change F.1 ((x : G) * ((h : G) * g)) = F.1 (((x * h : H) : G) * g)
          simp [mul_assoc]⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      left_inv := fun f => by
        apply Subtype.ext; funext g
        apply Subtype.ext; funext h
        have h2 := f.2 h g
        have h3 : ((f.1 ((h : G) * g)).1 1) = (f.1 g).1 (1 * h) :=
          congrArg (fun u => u.1 1) h2
        simpa using h3
      right_inv := fun F => by
        apply Subtype.ext; funext g
        change F.1 ((1 : G) * g) = F.1 g
        simp }
    (fun _ _ => Subtype.ext rfl)

/-- Functoriality of `indSubgroupFDRep` on isomorphisms. -/
noncomputable def indMapIso {G : Type} [Group G] [Fintype G] (H : Subgroup G)
    {τ₁ τ₂ : FDRep ℂ H} (e : τ₁ ≅ τ₂) :
    indSubgroupFDRep H τ₁ ≅ indSubgroupFDRep H τ₂ :=
  mkFDRepIso
    { toFun := fun (f : indSubgroupFDRep H τ₁) =>
        ⟨fun g => fdrepHomLinear e.hom (f.1 g), fun h g => by
          change fdrepHomLinear e.hom (f.1 ((h : G) * g)) = τ₂.ρ h (fdrepHomLinear e.hom (f.1 g))
          rw [f.2 h g, fdrep_hom_comm e.hom h (f.1 g)]⟩
      invFun := fun (f : indSubgroupFDRep H τ₂) =>
        ⟨fun g => fdrepHomLinear e.inv (f.1 g), fun h g => by
          change fdrepHomLinear e.inv (f.1 ((h : G) * g)) = τ₁.ρ h (fdrepHomLinear e.inv (f.1 g))
          rw [f.2 h g, fdrep_hom_comm e.inv h (f.1 g)]⟩
      map_add' := fun _ _ => Subtype.ext (funext fun g => (fdrepHomLinear e.hom).map_add _ _)
      map_smul' := fun c _ => Subtype.ext (funext fun g => (fdrepHomLinear e.hom).map_smul c _)
      left_inv := fun (f : indSubgroupFDRep H τ₁) => Subtype.ext (funext fun g => by
        have h : fdrepHomLinear (e.hom ≫ e.inv) (f.1 g) = f.1 g := by
          rw [e.hom_inv_id]; rfl
        exact h)
      right_inv := fun (f : indSubgroupFDRep H τ₂) => Subtype.ext (funext fun g => by
        have h : fdrepHomLinear (e.inv ≫ e.hom) (f.1 g) = f.1 g := by
          rw [e.inv_hom_id]; rfl
        exact h) }
    (fun _ _ => Subtype.ext rfl)

/-- Dependent cast helper for `piReindexIso`. -/
lemma dep_cast_eq {ι : Type*} (V : ι → Type*) {a b : ι} (h : a = b) (x : V a) :
    HEq (cast (congrArg V h) x) x := by
  subst h; rfl

/-- Reindexing isomorphism for `piFDRep` along an equivalence `e : ι₁ ≃ ι₂`. -/
noncomputable def piReindexIso {G ι₁ ι₂ : Type} [Group G] [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (V : ι₂ → FDRep ℂ G) :
    piFDRep V ≅ piFDRep (fun k : ι₁ => V (e k)) :=
  mkFDRepIso
    { toFun := fun v k => v (e k)
      invFun := fun w i => cast (congrArg (fun x => (V x : Type)) (e.apply_symm_apply i)) (w (e.symm i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => funext fun i => eq_of_heq <|
        (dep_cast_eq (fun x => (V x : Type)) (e.apply_symm_apply i) (v (e (e.symm i)))).trans
          (by rw [e.apply_symm_apply i])
      right_inv := fun w => funext fun k => eq_of_heq <|
        (dep_cast_eq (fun x => (V x : Type)) (e.apply_symm_apply (e k)) (w (e.symm (e k)))).trans
          (by rw [e.symm_apply_apply k]) }
    (fun _ _ => rfl)

/-- Any `L : FDRep ℂ G → (ℂ → ℂ)` invariant under iso and multiplicative on `prodFDRep`
is multiplicative on arbitrary finite `piFDRep`. -/
lemma lFun_pi_eq_prod {G ι : Type} [Group G] [Fintype ι]
    (L : FDRep ℂ G → (ℂ → ℂ))
    (hL_ana : ∀ ρ, AnalyticOnNhd ℂ (L ρ) Set.univ ∧ analyticOrderAt (L ρ) 1 ≠ ⊤)
    (hL_iso : ∀ {ρ₁ ρ₂ : FDRep ℂ G}, Nonempty (ρ₁ ≅ ρ₂) → L ρ₁ = L ρ₂)
    (hL_prod : ∀ ρ₁ ρ₂ : FDRep ℂ G, L (prodFDRep ρ₁ ρ₂) = fun s => L ρ₁ s * L ρ₂ s)
    (V : ι → FDRep ℂ G) :
    ∀ s : ℂ, L (piFDRep V) s = ∏ i : ι, L (V i) s := by
  classical
  suffices hfin : ∀ (n : ℕ) (W : Fin n → FDRep ℂ G) (s : ℂ),
      L (piFDRep W) s = ∏ i : Fin n, L (W i) s by
    let e := (Fintype.equivFin ι).symm
    have hiso := piReindexIso e V
    intro s
    rw [hL_iso ⟨hiso⟩, hfin _ _ s]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  intro n
  induction n with
  | zero =>
    intro W s
    have hiso0 : piFDRep W ≅ prodFDRep (piFDRep W) (piFDRep W) :=
      mkFDRepIso
        { toFun := fun _ => (fun i => i.elim0, fun i => i.elim0)
          invFun := fun _ i => i.elim0
          map_add' := fun _ _ => Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)
          map_smul' := fun _ _ => Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)
          left_inv := fun _ => funext fun i => i.elim0
          right_inv := fun _ => Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0) }
        (fun _ _ => Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0))
    have hsq : ∀ z, L (piFDRep W) z = L (piFDRep W) z * L (piFDRep W) z := fun z =>
      congrFun ((hL_iso ⟨hiso0⟩).trans (hL_prod _ _)) z
    have hconst : ∀ z, L (piFDRep W) z = 1 := by
      have hne0 : ∃ z₀, L (piFDRep W) z₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have htop : analyticOrderAt (L (piFDRep W)) 1 = ⊤ :=
          analyticOrderAt_eq_top.mpr (Filter.Eventually.of_forall hall)
        exact (hL_ana (piFDRep W)).2 htop
      have hcont : Continuous (L (piFDRep W)) := (hL_ana (piFDRep W)).1.continuousOn.comp_continuous
        continuous_id (fun _ => Set.mem_univ _)
      have h01 : ∀ z, L (piFDRep W) z = 0 ∨ L (piFDRep W) z = 1 := fun z => by
        have h := hsq z
        have hmul : L (piFDRep W) z * (L (piFDRep W) z - 1) = 0 := by linear_combination -h
        rcases mul_eq_zero.mp hmul with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      have hclopen : IsClopen {z : ℂ | L (piFDRep W) z = 1} := by
        refine ⟨isClosed_eq hcont continuous_const, ?_⟩
        have heq : {z : ℂ | L (piFDRep W) z = 1} = {z : ℂ | L (piFDRep W) z ≠ 0} := by
          ext z; simp only [Set.mem_ofPred_eq]
          constructor
          · intro h1; rw [h1]; exact one_ne_zero
          · intro hne; exact (h01 z).resolve_left hne
        rw [heq]
        exact isOpen_ne_fun hcont continuous_const
      obtain ⟨z₀, hz₀⟩ := hne0
      have hz1 : L (piFDRep W) z₀ = 1 := (h01 z₀).resolve_left hz₀
      have huniv : {z : ℂ | L (piFDRep W) z = 1} = Set.univ := hclopen.eq_univ ⟨z₀, hz1⟩
      intro z
      have hz : z ∈ {z : ℂ | L (piFDRep W) z = 1} := by rw [huniv]; trivial
      exact hz
    simp [hconst s]
  | succ n ih =>
    intro W s
    have hiso : piFDRep W ≅ prodFDRep (W 0) (piFDRep (fun k : Fin n => W k.succ)) :=
      mkFDRepIso
        { toFun := fun v => (v 0, fun k => v k.succ)
          invFun := fun p => Fin.cons p.1 p.2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun v => funext fun i => Fin.cases rfl (fun _ => rfl) i
          right_inv := fun _ => rfl }
        (fun _ _ => rfl)
    rw [hL_iso ⟨hiso⟩, hL_prod]
    dsimp only
    rw [ih (fun k => W k.succ) s, Fin.prod_univ_succ]

/-- For a finite cyclic group `H` and subgroup `H₀ ≤ H`, `QuotChars H₀ ≃ ((H ⧸ H₀) →* ℂˣ)`. -/
lemma quotChars_equiv_quotient {H : Type} [Group H] [Finite H] [IsCyclic H]
    (H₀ : Subgroup H) :
    Nonempty (QuotChars H₀ ≃ ((H ⧸ H₀) →* ℂˣ)) := by
  classical
  have _ : H₀.Normal := Subgroup.normal_of_isMulCommutative H₀
  refine ⟨{
    toFun := fun η => QuotientGroup.lift H₀ η.1 η.2
    invFun := fun ψ => ⟨ψ.comp (QuotientGroup.mk' H₀), fun h hh => by
      simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      rw [(QuotientGroup.eq_one_iff h).mpr hh, map_one]⟩
    left_inv := fun η => by apply Subtype.ext; ext h; rfl
    right_inv := fun ψ => by
      apply MonoidHom.ext; intro q
      exact QuotientGroup.induction_on q fun _ => rfl
  }⟩

/-- Cardinality of `QuotChars H₀` equals `H₀.index` for any finite cyclic group `H`. -/
lemma card_quotChars_eq_index {H : Type} [Group H] [Fintype H] [IsCyclic H]
    (H₀ : Subgroup H) :
    Fintype.card (QuotChars H₀) = H₀.index := by
  classical
  have _ : H₀.Normal := Subgroup.normal_of_isMulCommutative H₀
  let _ : Fintype (H ⧸ H₀) := Fintype.ofFinite (H ⧸ H₀)
  obtain ⟨e⟩ := quotChars_equiv_quotient H₀
  rw [Fintype.card_congr e]
  have _ : IsCyclic (H ⧸ H₀) := isCyclic_of_surjective (QuotientGroup.mk' H₀)
    (QuotientGroup.mk'_surjective H₀)
  have hcard : Fintype.card ((H ⧸ H₀) →* ℂˣ) = Fintype.card (H ⧸ H₀) := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H ⧸ H₀)
    have hord : orderOf g = Fintype.card (H ⧸ H₀) := by
      rw [← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
    have hpos : 0 < Fintype.card (H ⧸ H₀) := Fintype.card_pos_iff.mpr ⟨1⟩
    let m : ℕ+ := ⟨Fintype.card (H ⧸ H₀), hpos⟩
    let _ : Fintype (rootsOfUnity m ℂ) := Fintype.ofFinite _
    have hζ_pow : ∀ ζ : rootsOfUnity m ℂ, (ζ : ℂˣ) ^ (Fintype.card (H ⧸ H₀) : ℤ) = 1 := by
      intro ζ
      have h1 : (ζ : ℂˣ) ^ (m : ℕ) = 1 := (mem_rootsOfUnity m ζ.1).mp ζ.2
      exact_mod_cast h1
    have hbij : ((H ⧸ H₀) →* ℂˣ) ≃ rootsOfUnity m ℂ :=
      { toFun := fun ψ => ⟨ψ g, by
          rw [mem_rootsOfUnity]
          change ψ g ^ Fintype.card (H ⧸ H₀) = 1
          rw [← map_pow, ← hord, pow_orderOf_eq_one, map_one]⟩
        invFun := fun ζ =>
          { toFun := fun x =>
              (ζ : ℂˣ) ^ (Classical.choose (Subgroup.mem_zpowers_iff.mp (hg x)))
            map_one' := by
              have h1 := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hg 1))
              obtain ⟨k, hk⟩ := orderOf_dvd_iff_zpow_eq_one.mpr h1
              rw [hk, zpow_mul, hord, hζ_pow ζ, one_zpow]
            map_mul' := fun x y => by
              set ax := Classical.choose (Subgroup.mem_zpowers_iff.mp (hg x))
              set ay := Classical.choose (Subgroup.mem_zpowers_iff.mp (hg y))
              set axy := Classical.choose (Subgroup.mem_zpowers_iff.mp (hg (x * y)))
              have hx : g ^ ax = x := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hg x))
              have hy : g ^ ay = y := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hg y))
              have hxy : g ^ axy = x * y :=
                Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hg (x * y)))
              have heq : g ^ (axy - (ax + ay)) = 1 := by
                rw [zpow_sub, zpow_add, hxy, hx, hy, mul_inv_cancel]
              obtain ⟨k, hk⟩ := orderOf_dvd_iff_zpow_eq_one.mpr heq
              have hsub : axy = (ax + ay) + (orderOf g : ℤ) * k := by omega
              rw [hsub, zpow_add, zpow_add, zpow_mul, hord, hζ_pow ζ, one_zpow, mul_one] }
        left_inv := fun ψ => by
          ext x
          have hx := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hg x))
          change ((ψ g) ^ Classical.choose (Subgroup.mem_zpowers_iff.mp (hg x)) : ℂˣ).val = (ψ x : ℂ)
          rw [← map_zpow, hx]
        right_inv := fun ζ => by
          apply Subtype.ext
          set ag := Classical.choose (Subgroup.mem_zpowers_iff.mp (hg g))
          have hag : g ^ ag = g := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hg g))
          have heq : g ^ (ag - 1) = 1 := by rw [zpow_sub, zpow_one, hag, mul_inv_cancel]
          obtain ⟨k, hk⟩ := orderOf_dvd_iff_zpow_eq_one.mpr heq
          have hsub : ag = 1 + (orderOf g : ℤ) * k := by omega
          change (ζ : ℂˣ) ^ ag = (ζ : ℂˣ)
          rw [hsub, zpow_add, zpow_one, zpow_mul, hord, hζ_pow ζ, one_zpow, mul_one] }
    rw [Fintype.card_congr hbij, ← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity m]
    rfl
  rw [hcard, ← Nat.card_eq_fintype_card]
  exact (Subgroup.index_eq_card H₀).symm

/-- Character orthogonality on `QuotChars H₀` for a finite cyclic group `H`:
`∑ η : QuotChars H₀, (η x : ℂ) = if x ∈ H₀ then H₀.index else 0`. -/
lemma sum_quotChars_apply {H : Type} [Group H] [Fintype H] [IsCyclic H]
    (H₀ : Subgroup H) [DecidablePred (· ∈ H₀)] (x : H) :
    ∑ η : QuotChars H₀, (η.1 x : ℂ) = if x ∈ H₀ then (H₀.index : ℂ) else 0 := by
  classical
  have _ : H₀.Normal := Subgroup.normal_of_isMulCommutative H₀
  let _ : Fintype (H ⧸ H₀) := Fintype.ofFinite (H ⧸ H₀)
  by_cases hx : x ∈ H₀
  · simp only [hx, ↓reduceIte]
    have h1 : ∀ η : QuotChars H₀, (η.1 x : ℂ) = 1 := fun η => by rw [η.2 x hx]; simp
    simp [h1, card_quotChars_eq_index H₀]
  · simp only [hx, ↓reduceIte]
    have hne_q : (x : H ⧸ H₀) ≠ 1 := by
      intro h1; exact hx ((QuotientGroup.eq_one_iff x).mp h1)
    have _ : IsCyclic (H ⧸ H₀) := isCyclic_of_surjective (QuotientGroup.mk' H₀)
      (QuotientGroup.mk'_surjective H₀)
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H ⧸ H₀)
    have hord : orderOf g = Fintype.card (H ⧸ H₀) := by
      rw [← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
    have hpos : 0 < Fintype.card (H ⧸ H₀) := Fintype.card_pos_iff.mpr ⟨1⟩
    let m : ℕ+ := ⟨Fintype.card (H ⧸ H₀), hpos⟩
    let ζ0 : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
    have hprim : IsPrimitiveRoot ζ0 m := Complex.isPrimitiveRoot_exp m m.ne_zero
    let ζu : ℂˣ := Units.mk0 ζ0 (hprim.ne_zero m.ne_zero)
    have hζu_pow : ζu ^ (Fintype.card (H ⧸ H₀) : ℤ) = 1 := by
      apply Units.ext
      change ζ0 ^ (m : ℤ) = 1
      rw [zpow_natCast]
      exact hprim.pow_eq_one
    let ψ0 : (H ⧸ H₀) →* ℂˣ :=
      { toFun := fun q => ζu ^ (Classical.choose (Subgroup.mem_zpowers_iff.mp (hg q)))
        map_one' := by
          have h1 := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hg 1))
          obtain ⟨k, hk⟩ := orderOf_dvd_iff_zpow_eq_one.mpr h1
          rw [hk, zpow_mul, hord, hζu_pow, one_zpow]
        map_mul' := fun q₁ q₂ => by
          set a₁ := Classical.choose (Subgroup.mem_zpowers_iff.mp (hg q₁))
          set a₂ := Classical.choose (Subgroup.mem_zpowers_iff.mp (hg q₂))
          set a₁₂ := Classical.choose (Subgroup.mem_zpowers_iff.mp (hg (q₁ * q₂)))
          have h1 : g ^ a₁ = q₁ := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hg q₁))
          have h2 : g ^ a₂ = q₂ := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hg q₂))
          have h12 : g ^ a₁₂ = q₁ * q₂ :=
            Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hg (q₁ * q₂)))
          have heq : g ^ (a₁₂ - (a₁ + a₂)) = 1 := by
            rw [zpow_sub, zpow_add, h12, h1, h2, mul_inv_cancel]
          obtain ⟨k, hk⟩ := orderOf_dvd_iff_zpow_eq_one.mpr heq
          have hsub : a₁₂ = (a₁ + a₂) + (orderOf g : ℤ) * k := by omega
          rw [hsub, zpow_add, zpow_add, zpow_mul, hord, hζu_pow, one_zpow, mul_one] }
    have hψ0_ne : ψ0 (x : H ⧸ H₀) ≠ 1 := by
      intro h1
      set ax := Classical.choose (Subgroup.mem_zpowers_iff.mp (hg (x : H ⧸ H₀)))
      have hax : g ^ ax = (x : H ⧸ H₀) :=
        Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hg (x : H ⧸ H₀)))
      have hζ1 : ζ0 ^ ax = 1 := by
        simpa [ψ0, ax, ζu] using congrArg (fun u : ℂˣ => (u : ℂ)) h1
      have hdvd : (m : ℤ) ∣ ax := (hprim.zpow_eq_one_iff_dvd ax).mp hζ1
      obtain ⟨k, hk⟩ := hdvd
      apply hne_q
      rw [← hax, hk, zpow_mul]
      change (g ^ (Fintype.card (H ⧸ H₀) : ℤ)) ^ k = 1
      rw [← hord, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    let η0 : QuotChars H₀ := ⟨ψ0.comp (QuotientGroup.mk' H₀), fun h hh => by
      simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      rw [(QuotientGroup.eq_one_iff h).mpr hh, map_one]⟩
    have hη0_ne : (η0.1 x : ℂ) ≠ 1 := fun h => hψ0_ne (Units.ext h)
    let mulη0 : QuotChars H₀ ≃ QuotChars H₀ :=
      { toFun := fun η => ⟨η0.1 * η.1, fun h hh => by simp [η0.2 h hh, η.2 h hh]⟩
        invFun := fun η => ⟨η0.1⁻¹ * η.1, fun h hh => by simp [η0.2 h hh, η.2 h hh]⟩
        left_inv := fun η => Subtype.ext (by ext h; simp)
        right_inv := fun η => Subtype.ext (by ext h; simp) }
    have hshift : (η0.1 x : ℂ) * ∑ η : QuotChars H₀, (η.1 x : ℂ) =
        ∑ η : QuotChars H₀, (η.1 x : ℂ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv mulη0 _ _ fun η => by simp [mulη0]
    have hfac : ((η0.1 x : ℂ) - 1) * ∑ η : QuotChars H₀, (η.1 x : ℂ) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hη0_ne)

/-- Explicit `ℂ`-linear equivalence identifying the carrier of `oneDimFDRep χ` with `ℂ`. -/
noncomputable def oneDimToComplex {H : Type} [Group H] (χ : H →* ℂˣ) :
    (oneDimFDRep χ : Type) ≃ₗ[ℂ] ℂ :=
  LinearEquiv.refl ℂ ℂ

/-- Explicit `ℂ`-linear equivalence identifying the carrier of `trivialFDRep H` with `ℂ`. -/
noncomputable def trivialToComplex (H : Type) [Group H] :
    (trivialFDRep H : Type) ≃ₗ[ℂ] ℂ :=
  LinearEquiv.refl ℂ ℂ

/-- **Generalized Cyclic Induction Decomposition (pure Mathlib!):**
For ANY finite cyclic group `H`, ANY subgroup `H₀ ≤ H`, and ANY 1-dimensional character `χ : H →* ℂˣ`,
`Ind_{H₀}^H (χ|_{H₀}) ≅ ⨁_{η ∈ QuotChars H₀} (χ · η)`. -/
noncomputable def indSubOneDimIsoPiQuotChars {H : Type} [Group H] [Fintype H] [IsCyclic H]
    (H₀ : Subgroup H) (χ : H →* ℂˣ) :
    indSubgroupFDRep H₀ (oneDimFDRep (χ.comp H₀.subtype)) ≅
      piFDRep (fun η : QuotChars H₀ => oneDimFDRep (χ * η.1)) := by
  classical
  have hcardH_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlagrange : (H₀.index : ℂ) * (Fintype.card H₀ : ℂ) = (Fintype.card H : ℂ) := by
    have h := Subgroup.index_mul_card H₀
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  let e0 := oneDimToComplex (χ.comp H₀.subtype)
  let eη := fun η : QuotChars H₀ => oneDimToComplex (χ * η.1)
  let linEq : (indSubgroupFDRep H₀ (oneDimFDRep (χ.comp H₀.subtype)) : Type) ≃ₗ[ℂ]
      (piFDRep (fun η : QuotChars H₀ => oneDimFDRep (χ * η.1)) : Type) :=
    { toFun := fun f η => (eη η).symm ((Fintype.card H₀ : ℂ)⁻¹ *
        ∑ x : H, (((χ * η.1) x : ℂˣ) : ℂ)⁻¹ * e0 (f.1 x))
      invFun := fun c =>
        ⟨fun y => e0.symm ((H₀.index : ℂ)⁻¹ *
            ∑ η : QuotChars H₀, (((χ * η.1) y : ℂˣ) : ℂ) * eη η (c η)),
         fun h₀ y => by
          change (H₀.index : ℂ)⁻¹ *
              ∑ η : QuotChars H₀, (((χ * η.1) ((h₀ : H) * y) : ℂˣ) : ℂ) * eη η (c η) =
            (χ h₀ : ℂ) * ((H₀.index : ℂ)⁻¹ *
              ∑ η : QuotChars H₀, (((χ * η.1) y : ℂˣ) : ℂ) * eη η (c η))
          rw [mul_left_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun η _ => ?_
          simp only [MonoidHom.mul_apply, map_mul, Units.val_mul, η.2 h₀.1 h₀.2, mul_one]
          ring⟩
      map_add' := fun f₁ f₂ => funext fun η => by
        change (Fintype.card H₀ : ℂ)⁻¹ *
            ∑ x : H, (((χ * η.1) x : ℂˣ) : ℂ)⁻¹ * (e0 (f₁.1 x) + e0 (f₂.1 x)) =
          ((Fintype.card H₀ : ℂ)⁻¹ * ∑ x : H, (((χ * η.1) x : ℂˣ) : ℂ)⁻¹ * e0 (f₁.1 x)) +
          ((Fintype.card H₀ : ℂ)⁻¹ * ∑ x : H, (((χ * η.1) x : ℂˣ) : ℂ)⁻¹ * e0 (f₂.1 x))
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun a f => funext fun η => by
        change (Fintype.card H₀ : ℂ)⁻¹ *
            ∑ x : H, (((χ * η.1) x : ℂˣ) : ℂ)⁻¹ * (a * e0 (f.1 x)) =
          a * ((Fintype.card H₀ : ℂ)⁻¹ * ∑ x : H, (((χ * η.1) x : ℂˣ) : ℂ)⁻¹ * e0 (f.1 x))
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      left_inv := fun f => by
        apply Subtype.ext; funext y
        change (H₀.index : ℂ)⁻¹ * ∑ η : QuotChars H₀, (((χ * η.1) y : ℂˣ) : ℂ) *
          ((Fintype.card H₀ : ℂ)⁻¹ * ∑ x : H, (((χ * η.1) x : ℂˣ) : ℂ)⁻¹ * e0 (f.1 x)) =
          e0 (f.1 y)
        have hre : (H₀.index : ℂ)⁻¹ * ∑ η : QuotChars H₀, (((χ * η.1) y : ℂˣ) : ℂ) *
            ((Fintype.card H₀ : ℂ)⁻¹ * ∑ x : H, (((χ * η.1) x : ℂˣ) : ℂ)⁻¹ * e0 (f.1 x)) =
            (Fintype.card H : ℂ)⁻¹ * ∑ x : H,
              ((χ (y * x⁻¹) : ℂ) * (∑ η : QuotChars H₀, (η.1 (y * x⁻¹) : ℂ))) * e0 (f.1 x) := by
          have hinv : (H₀.index : ℂ)⁻¹ * (Fintype.card H₀ : ℂ)⁻¹ = (Fintype.card H : ℂ)⁻¹ := by
            rw [← mul_inv, hlagrange]
          have hstep1 : (H₀.index : ℂ)⁻¹ * ∑ η : QuotChars H₀, (((χ * η.1) y : ℂˣ) : ℂ) *
              ((Fintype.card H₀ : ℂ)⁻¹ * ∑ x : H, (((χ * η.1) x : ℂˣ) : ℂ)⁻¹ * e0 (f.1 x)) =
              ((H₀.index : ℂ)⁻¹ * (Fintype.card H₀ : ℂ)⁻¹) *
                ∑ η : QuotChars H₀, ∑ x : H,
                  (((χ * η.1) y : ℂˣ) : ℂ) * ((((χ * η.1) x : ℂˣ) : ℂ)⁻¹ * e0 (f.1 x)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun η _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hstep1, hinv, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun η _ => ?_
          simp only [MonoidHom.mul_apply, map_mul, map_inv, Units.val_mul,
            Units.val_inv_eq_inv_val]
          ring
        rw [hre]
        simp_rw [sum_quotChars_apply H₀]
        have hsum_coset : ∑ x : H,
            ((χ (y * x⁻¹) : ℂ) * (if y * x⁻¹ ∈ H₀ then (H₀.index : ℂ) else 0)) * e0 (f.1 x) =
            (Fintype.card H : ℂ) * e0 (f.1 y) := by
          let eqv : H ≃ H :=
            { toFun := fun x => y * x⁻¹
              invFun := fun z => z⁻¹ * y
              left_inv := fun x => by group
              right_inv := fun z => by group }
          have hbij : ∑ x : H,
              ((χ (y * x⁻¹) : ℂ) * (if y * x⁻¹ ∈ H₀ then (H₀.index : ℂ) else 0)) * e0 (f.1 x) =
              ∑ z : H, ((χ z : ℂ) * (if z ∈ H₀ then (H₀.index : ℂ) else 0)) * e0 (f.1 (z⁻¹ * y)) :=
            Fintype.sum_equiv eqv _ _ fun x => by
              have hx : (eqv x)⁻¹ * y = x := eqv.left_inv x
              simp only [eqv, Equiv.coe_fn_mk]
              congr 2; group
          rw [hbij]
          have honly : ∀ z : H,
              ((χ z : ℂ) * (if z ∈ H₀ then (H₀.index : ℂ) else 0)) * e0 (f.1 (z⁻¹ * y)) =
              if z ∈ H₀ then (H₀.index : ℂ) * e0 (f.1 y) else 0 := by
            intro z
            by_cases hz : z ∈ H₀
            · simp only [hz, ↓reduceIte]
              have hf : e0 (f.1 (z⁻¹ * y)) = (χ z⁻¹ : ℂ) * e0 (f.1 y) := f.2 ⟨z⁻¹, H₀.inv_mem hz⟩ y
              rw [hf]
              have hinvz : (χ z : ℂ) * (χ z⁻¹ : ℂ) = 1 := by
                rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
              calc (χ z : ℂ) * (H₀.index : ℂ) * ((χ z⁻¹ : ℂ) * e0 (f.1 y))
                  = ((χ z : ℂ) * (χ z⁻¹ : ℂ)) * ((H₀.index : ℂ) * e0 (f.1 y)) := by ring
                _ = (H₀.index : ℂ) * e0 (f.1 y) := by rw [hinvz, one_mul]
            · simp [hz]
          simp_rw [honly]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (· ∈ H₀)).card = Fintype.card H₀ := by
            rw [Fintype.card_subtype]
          rw [hcard, ← mul_assoc, mul_comm (Fintype.card H₀ : ℂ), hlagrange]
        rw [hsum_coset, ← mul_assoc, inv_mul_cancel₀ hcardH_ne, one_mul]
      right_inv := fun c => funext fun η₁ => by
        change (Fintype.card H₀ : ℂ)⁻¹ * ∑ x : H, (((χ * η₁.1) x : ℂˣ) : ℂ)⁻¹ *
          ((H₀.index : ℂ)⁻¹ * ∑ η₂ : QuotChars H₀, (((χ * η₂.1) x : ℂˣ) : ℂ) * eη η₂ (c η₂)) =
          eη η₁ (c η₁)
        have hinv : (Fintype.card H₀ : ℂ)⁻¹ * (H₀.index : ℂ)⁻¹ = (Fintype.card H : ℂ)⁻¹ := by
          rw [← mul_inv, mul_comm (Fintype.card H₀ : ℂ), hlagrange]
        have hre2 : (Fintype.card H₀ : ℂ)⁻¹ * ∑ x : H, (((χ * η₁.1) x : ℂˣ) : ℂ)⁻¹ *
            ((H₀.index : ℂ)⁻¹ * ∑ η₂ : QuotChars H₀, (((χ * η₂.1) x : ℂˣ) : ℂ) * eη η₂ (c η₂)) =
            (Fintype.card H : ℂ)⁻¹ * ∑ η₂ : QuotChars H₀,
              (∑ x : H, ((η₁.1⁻¹ * η₂.1) x : ℂ)) * eη η₂ (c η₂) := by
          have hstep1 : (Fintype.card H₀ : ℂ)⁻¹ * ∑ x : H, (((χ * η₁.1) x : ℂˣ) : ℂ)⁻¹ *
              ((H₀.index : ℂ)⁻¹ * ∑ η₂ : QuotChars H₀, (((χ * η₂.1) x : ℂˣ) : ℂ) * eη η₂ (c η₂)) =
              ((Fintype.card H₀ : ℂ)⁻¹ * (H₀.index : ℂ)⁻¹) *
                ∑ x : H, ∑ η₂ : QuotChars H₀,
                  (((χ * η₁.1) x : ℂˣ) : ℂ)⁻¹ * ((((χ * η₂.1) x : ℂˣ) : ℂ) * eη η₂ (c η₂)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun η₂ _ => by ring
          rw [hstep1, hinv, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun η₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul,
            Units.val_inv_eq_inv_val]
          have hχx : (χ x : ℂ)⁻¹ * (χ x : ℂ) = 1 := inv_mul_cancel₀ (χ x).ne_zero
          calc ((χ x : ℂ) * (η₁.1 x : ℂ))⁻¹ * ((χ x : ℂ) * (η₂.1 x : ℂ) * eη η₂ (c η₂))
              = ((χ x : ℂ)⁻¹ * (χ x : ℂ)) * ((η₁.1 x : ℂ)⁻¹ * (η₂.1 x : ℂ) * eη η₂ (c η₂)) := by
                rw [mul_inv]; ring
            _ = (η₁.1 x : ℂ)⁻¹ * (η₂.1 x : ℂ) * eη η₂ (c η₂) := by rw [hχx, one_mul]
        rw [hre2]
        have horth : ∀ η₂ : QuotChars H₀,
            ∑ x : H, ((η₁.1⁻¹ * η₂.1) x : ℂ) = if η₂ = η₁ then (Fintype.card H : ℂ) else 0 := by
          intro η₂
          by_cases heq : η₂ = η₁
          · subst heq; simp
          · simp only [heq, ↓reduceIte]
            have hne : η₁.1⁻¹ * η₂.1 ≠ 1 := by
              intro h1
              apply heq
              apply Subtype.ext
              ext x
              have hx := congrArg (fun f : H →* ℂˣ => f x) h1
              simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply] at hx
              exact congrArg Units.val (inv_mul_eq_one.mp hx).symm
            obtain ⟨x₀, hx₀⟩ : ∃ x₀ : H, ((η₁.1⁻¹ * η₂.1) x₀ : ℂ) ≠ 1 := by
              by_contra hall
              push Not at hall
              apply hne; ext x; exact congrArg Units.val (Units.ext (by simpa using hall x))
            have hshift : ((η₁.1⁻¹ * η₂.1) x₀ : ℂ) * ∑ x : H, ((η₁.1⁻¹ * η₂.1) x : ℂ) =
                ∑ x : H, ((η₁.1⁻¹ * η₂.1) x : ℂ) := by
              rw [Finset.mul_sum]
              exact Fintype.sum_equiv (Equiv.mulLeft x₀) _ _ fun x => by simp [map_mul]
            have hfac : (((η₁.1⁻¹ * η₂.1) x₀ : ℂ) - 1) *
                ∑ x : H, ((η₁.1⁻¹ * η₂.1) x : ℂ) = 0 := by linear_combination hshift
            exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hx₀)
        simp_rw [horth]
        simp [hcardH_ne] }
  refine mkFDRepIso linEq (fun h f => funext fun η => ?_)
  change (Fintype.card H₀ : ℂ)⁻¹ * ∑ x : H, (((χ * η.1) x : ℂˣ) : ℂ)⁻¹ * e0 (f.1 (x * h)) =
    (((χ * η.1) h : ℂˣ) : ℂ) * ((Fintype.card H₀ : ℂ)⁻¹ *
      ∑ x : H, (((χ * η.1) x : ℂˣ) : ℂ)⁻¹ * e0 (f.1 x))
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun x => by
    simp only [Equiv.coe_mulRight, MonoidHom.mul_apply, map_mul, Units.val_mul]
    have hhh : ((χ h : ℂ) * (η.1 h : ℂ)) * ((χ h : ℂ) * (η.1 h : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ (mul_ne_zero (χ h).ne_zero (η.1 h).ne_zero)
    have hinv_eq : (((χ x : ℂ) * (η.1 x : ℂ)) * ((χ h : ℂ) * (η.1 h : ℂ)))⁻¹ =
        ((χ h : ℂ) * (η.1 h : ℂ))⁻¹ * ((χ x : ℂ) * (η.1 x : ℂ))⁻¹ := by
      rw [mul_inv, mul_comm]
    set v : ℂ := e0 (f.1 (x * h))
    rw [hinv_eq]
    calc ((χ x : ℂ) * (η.1 x : ℂ))⁻¹ * v
        = (((χ h : ℂ) * (η.1 h : ℂ)) * ((χ h : ℂ) * (η.1 h : ℂ))⁻¹) *
            (((χ x : ℂ) * (η.1 x : ℂ))⁻¹ * v) := by rw [hhh, one_mul]
      _ = ((χ h : ℂ) * (η.1 h : ℂ)) *
            ((((χ h : ℂ) * (η.1 h : ℂ))⁻¹ * ((χ x : ℂ) * (η.1 x : ℂ))⁻¹) * v) := by
          ring

/-- Special case `H₀ = ⊥` and `χ = 1`: regular representation of a finite cyclic group `H`
decomposes as `Ind_⊥^H 1 ≅ ⨁_{χ ∈ Ĥ} χ` (Lemma 2.1(iii), Eq. (2.2)). -/
noncomputable def indBotIsoPiChars {H : Type} [Group H] [Fintype H] [IsCyclic H] :
    indSubgroupFDRep (⊥ : Subgroup H) (trivialFDRep _) ≅
      piFDRep (fun χ : H →* ℂˣ => oneDimFDRep χ) := by
  classical
  let eT := trivialToComplex (⊥ : Subgroup H)
  let e1 := oneDimToComplex ((1 : H →* ℂˣ).comp (⊥ : Subgroup H).subtype)
  have h1 : indSubgroupFDRep (⊥ : Subgroup H) (trivialFDRep _) ≅
      indSubgroupFDRep (⊥ : Subgroup H) (oneDimFDRep ((1 : H →* ℂˣ).comp (⊥ : Subgroup H).subtype)) :=
    indMapIso (⊥ : Subgroup H)
      (mkFDRepIso (eT.trans e1.symm) fun _ c => by
        change eT c = (1 : ℂ) * eT c
        rw [one_mul])
  have h2 := indSubOneDimIsoPiQuotChars (⊥ : Subgroup H) (1 : H →* ℂˣ)
  have h3 : piFDRep (fun η : QuotChars (⊥ : Subgroup H) => oneDimFDRep (1 * η.1)) ≅
      piFDRep (fun χ : H →* ℂˣ => oneDimFDRep χ) :=
    mkFDRepIso
      { toFun := fun v χ => (oneDimToComplex χ).symm
          (oneDimToComplex (1 * χ) (v ⟨χ, fun h hh => by rw [Subgroup.mem_bot.mp hh, map_one]⟩))
        invFun := fun w η => (oneDimToComplex (1 * η.1)).symm (oneDimToComplex η.1 (w η.1))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => funext fun ⟨_, _⟩ => rfl
        right_inv := fun _ => funext fun _ => rfl }
      (fun g v => funext fun χ => by
        change ((1 : ℂ) * (χ g : ℂ)) *
            oneDimToComplex (1 * χ) (v ⟨χ, fun h hh => by rw [Subgroup.mem_bot.mp hh, map_one]⟩) =
          (χ g : ℂ) *
            oneDimToComplex (1 * χ) (v ⟨χ, fun h hh => by rw [Subgroup.mem_bot.mp hh, map_one]⟩)
        rw [one_mul])
  exact h1 ≪≫ h2 ≪≫ h3

/-- **Proved Eq. (2.2) (Lemma 2.1(iii) cyclic factorization):**
From iso-invariance and direct-sum multiplicativity of `L : FDRep ℂ G → (ℂ → ℂ)` alone,
`L (Ind_⊥^G 1) s = ∏_{χ : H →* ℂˣ} L (Ind_H^G χ) s` for EVERY cyclic subgroup `H ≤ G`! -/
theorem lFun_cyclic_factor_proved {G : Type} [Group G] [Fintype G]
    (L : FDRep ℂ G → (ℂ → ℂ))
    (hL_ana : ∀ ρ, AnalyticOnNhd ℂ (L ρ) Set.univ ∧ analyticOrderAt (L ρ) 1 ≠ ⊤)
    (hL_iso : ∀ {ρ₁ ρ₂ : FDRep ℂ G}, Nonempty (ρ₁ ≅ ρ₂) → L ρ₁ = L ρ₂)
    (hL_prod : ∀ ρ₁ ρ₂ : FDRep ℂ G, L (prodFDRep ρ₁ ρ₂) = fun s => L ρ₁ s * L ρ₂ s)
    (H : Subgroup G) [IsCyclic H] (s : ℂ) :
    L (indSubgroupFDRep (⊥ : Subgroup G) (trivialFDRep _)) s =
      ∏ χ : H →* ℂˣ, L (indSubgroupFDRep H (oneDimFDRep χ)) s := by
  classical
  have hiso : indSubgroupFDRep (⊥ : Subgroup G) (trivialFDRep _) ≅
      piFDRep (fun χ : H →* ℂˣ => indSubgroupFDRep H (oneDimFDRep χ)) :=
    (indTransBotIso H).symm ≪≫ indMapIso H indBotIsoPiChars ≪≫ indPiIso H (fun χ => oneDimFDRep χ)
  rw [hL_iso ⟨hiso⟩]
  exact lFun_pi_eq_prod L hL_ana hL_iso hL_prod _ s

/-- A `ℂ`-linear `η`-twisted intertwiner `α : V ≃ₗ[ℂ] V` (`h · α v = η(h) · α(h · v)`)
induces a `ℂ`-linear isomorphism `Hom_H(χ, V) ≃ₗ[ℂ] Hom_H(χ * η, V)`, proving
`homMultiplicity (oneDimFDRep (χ * η)) V = homMultiplicity (oneDimFDRep χ) V`. -/
theorem homMultiplicity_mul_of_twistedAut {H : Type} [Group H]
    (V : FDRep ℂ H) (χ η : H →* ℂˣ) (htw : HasTwistedAut V η) :
    homMultiplicity (oneDimFDRep (χ * η)) V = homMultiplicity (oneDimFDRep χ) V := by
  obtain ⟨α, hα⟩ := htw
  let e1 := oneDimToComplex χ
  let e2 := oneDimToComplex (χ * η)
  let e12 : (oneDimFDRep (χ * η) : Type) ≃ₗ[ℂ] (oneDimFDRep χ : Type) := e2.trans e1.symm
  have heq : (oneDimFDRep χ ⟶ V) ≃ₗ[ℂ] (oneDimFDRep (χ * η) ⟶ V) :=
    { toFun := fun f => mkFDRepHom ((α.toLinearMap.comp (fdrepHomLinear f)).comp e12.toLinearMap)
        (fun h c => by
          have hc := fdrep_hom_comm f h (e12 c)
          have hsm : e12 (((oneDimFDRep (χ * η)).ρ h) c) = (η h : ℂ) • ((oneDimFDRep χ).ρ h (e12 c)) := by
            change ((χ h : ℂ) * (η h : ℂ)) * e2 c = (η h : ℂ) * ((χ h : ℂ) * e2 c)
            ring
          change α (fdrepHomLinear f (e12 (((oneDimFDRep (χ * η)).ρ h) c))) =
            V.ρ h (α (fdrepHomLinear f (e12 c)))
          rw [hsm, (fdrepHomLinear f).map_smul, α.map_smul, hc, hα h (fdrepHomLinear f (e12 c))])
      invFun := fun g => mkFDRepHom ((α.symm.toLinearMap.comp (fdrepHomLinear g)).comp e12.symm.toLinearMap)
        (fun h c => by
          apply α.injective
          change α (α.symm (fdrepHomLinear g (e12.symm ((oneDimFDRep χ).ρ h c)))) =
            α (V.ρ h (α.symm (fdrepHomLinear g (e12.symm c))))
          rw [α.apply_symm_apply]
          have hcomm := fdrep_hom_comm g h (e12.symm c)
          have hα' := hα h (α.symm (fdrepHomLinear g (e12.symm c)))
          rw [α.apply_symm_apply] at hα'
          have hsm : (oneDimFDRep (χ * η)).ρ h (e12.symm c) =
              (η h : ℂ) • e12.symm ((oneDimFDRep χ).ρ h c) := by
            change ((χ h : ℂ) * (η h : ℂ)) * e1 c = (η h : ℂ) * ((χ h : ℂ) * e1 c)
            ring
          have hscale : (η h : ℂ) • α (V.ρ h (α.symm (fdrepHomLinear g (e12.symm c)))) =
              (η h : ℂ) • fdrepHomLinear g (e12.symm ((oneDimFDRep χ).ρ h c)) := by
            rw [← hα', ← hcomm, hsm, (fdrepHomLinear g).map_smul]
          exact (smul_right_injective V (η h).ne_zero hscale).symm)
      map_add' := fun _ _ => fdrepHom_ext fun _ => map_add α _ _
      map_smul' := fun _ _ => fdrepHom_ext fun _ => map_smul α _ _
      left_inv := fun _ => fdrepHom_ext fun _ => α.symm_apply_apply _
      right_inv := fun _ => fdrepHom_ext fun _ => α.apply_symm_apply _ }
  exact (LinearEquiv.finrank_eq heq).symm

/-- **Proved Index-Scaling Law for Mordell–Weil Multiplicities (Theorem 2.4 Step 2 & Theorem 2.6(ii)):**
Given `HasTwistedAut V η.1` for every quotient character `η : QuotChars H₀`,
`H₀.index * homMultiplicity (oneDimFDRep χ) V = homMultiplicity (oneDimFDRep (χ|_{H₀})) (V|_{H₀})`! -/
theorem index_mul_homMultiplicity_of_twistedAut {H : Type} [Group H] [Fintype H] [IsCyclic H]
    (H₀ : Subgroup H) (V : FDRep ℂ H) (χ : H →* ℂˣ)
    (htw : ∀ η : QuotChars H₀, HasTwistedAut V η.1) :
    H₀.index * homMultiplicity (oneDimFDRep χ) V =
      homMultiplicity (oneDimFDRep (χ.comp H₀.subtype)) (resFDRep H₀.subtype V) := by
  classical
  have hsh := (cm_step1_isotypic_shapiro_proof H₀ V (oneDimFDRep (χ.comp H₀.subtype))).2
  rw [← hsh]
  have hiso := indSubOneDimIsoPiQuotChars H₀ χ
  rw [homMultiplicity_congr ⟨hiso⟩ ⟨Iso.refl V⟩,
    homMultiplicity_comm (piFDRep fun η : QuotChars H₀ => oneDimFDRep (χ * η.1)) V,
    homMultiplicity_pi_right]
  have hterm : ∀ η : QuotChars H₀,
      homMultiplicity V (oneDimFDRep (χ * η.1)) = homMultiplicity (oneDimFDRep χ) V := by
    intro η
    rw [homMultiplicity_comm, homMultiplicity_mul_of_twistedAut V χ η.1 (htw η)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_quotChars_eq_index H₀]

/-- **Proved Index-Scaling Law for Analytic Vanishing Orders (Theorem 2.4 Step 2 & Theorem 2.6(ii)):**
For any `L : FDRep ℂ H → (ℂ → ℂ)` analytic, iso-invariant, and multiplicative on `prodFDRep`, if
`L (oneDimFDRep (χ * η.1)) = L (oneDimFDRep χ)` for all `η : QuotChars H₀`, then
`H₀.index * analyticOrderNatAt (L (oneDimFDRep χ)) 1 = analyticOrderNatAt (L (Ind_{H₀}^H (χ|_{H₀}))) 1`! -/
theorem index_mul_order_of_twisted_lFun {H : Type} [Group H] [Fintype H] [IsCyclic H]
    (H₀ : Subgroup H) (L : FDRep ℂ H → (ℂ → ℂ))
    (hL_ana : ∀ ρ, AnalyticOnNhd ℂ (L ρ) Set.univ ∧ analyticOrderAt (L ρ) 1 ≠ ⊤)
    (hL_iso : ∀ {ρ₁ ρ₂ : FDRep ℂ H}, Nonempty (ρ₁ ≅ ρ₂) → L ρ₁ = L ρ₂)
    (hL_prod : ∀ ρ₁ ρ₂ : FDRep ℂ H, L (prodFDRep ρ₁ ρ₂) = fun s => L ρ₁ s * L ρ₂ s)
    (χ : H →* ℂˣ)
    (hshift : ∀ η : QuotChars H₀, L (oneDimFDRep (χ * η.1)) = L (oneDimFDRep χ)) :
    H₀.index * analyticOrderNatAt (L (oneDimFDRep χ)) 1 =
      analyticOrderNatAt (L (indSubgroupFDRep H₀ (oneDimFDRep (χ.comp H₀.subtype)))) 1 := by
  classical
  have hiso := indSubOneDimIsoPiQuotChars H₀ χ
  rw [hL_iso ⟨hiso⟩]
  have hfn : L (piFDRep (fun η : QuotChars H₀ => oneDimFDRep (χ * η.1))) =
      fun s => ∏ η : QuotChars H₀, L (oneDimFDRep (χ * η.1)) s :=
    funext (lFun_pi_eq_prod L hL_ana hL_iso hL_prod _)
  rw [hfn]
  have hord := (analyticOrderNatAt_finset_prod Finset.univ
    (fun η : QuotChars H₀ => L (oneDimFDRep (χ * η.1)))
    (fun η _ => hL_ana _)).2.2
  rw [hord]
  have hterm : ∀ η : QuotChars H₀,
      analyticOrderNatAt (L (oneDimFDRep (χ * η.1))) 1 =
        analyticOrderNatAt (L (oneDimFDRep χ)) 1 :=
    fun η => by rw [hshift η]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_quotChars_eq_index H₀]

/-- For a quadratic character `δ : H →* ℂˣ` (`∀ h, δ h ^ 2 = 1`), every character `η : QuotChars δ.ker`
equals either `1` or `δ`! -/
lemma quotChars_of_quad_eq_one_or_self {H : Type} [Group H] [Fintype H] [IsCyclic H]
    (δ : H →* ℂˣ) (hδ2 : ∀ h, δ h ^ 2 = 1) (η : QuotChars δ.ker) :
    η.1 = 1 ∨ η.1 = δ := by
  classical
  by_cases htriv : δ = 1
  · left
    ext h
    have hh : h ∈ δ.ker := by simp [htriv]
    exact congrArg Units.val (η.2 h hh)
  · obtain ⟨g₀, hg₀⟩ : ∃ g₀ : H, δ g₀ ≠ 1 := by
      by_contra hall; push Not at hall; exact htriv (MonoidHom.ext hall)
    have hδg0_neg : (δ g₀ : ℂ) = -1 := by
      have hsq : (δ g₀ : ℂ) ^ 2 = 1 := congrArg Units.val (hδ2 g₀)
      have hfac : ((δ g₀ : ℂ) - 1) * ((δ g₀ : ℂ) + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact absurd (Units.ext (sub_eq_zero.mp h1)) hg₀
      · linear_combination h2
    have hcoset : ∀ h : H, h ∈ δ.ker ∨ g₀⁻¹ * h ∈ δ.ker := by
      intro h
      have hsq : (δ h : ℂ) ^ 2 = 1 := congrArg Units.val (hδ2 h)
      have hfac : ((δ h : ℂ) - 1) * ((δ h : ℂ) + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact Units.ext (sub_eq_zero.mp h1)
      · right
        have hδh : (δ h : ℂ) = -1 := by linear_combination h2
        apply Units.ext
        rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one, hδg0_neg, hδh]
        norm_num
    have hg0_sq : g₀ * g₀ ∈ δ.ker := by
      simp [MonoidHom.mem_ker, ← sq, hδ2 g₀]
    have hηsq : (η.1 g₀ : ℂ) ^ 2 = 1 := by
      have h := congrArg Units.val (η.2 (g₀ * g₀) hg0_sq)
      simpa [map_mul, sq] using h
    have hηfac : ((η.1 g₀ : ℂ) - 1) * ((η.1 g₀ : ℂ) + 1) = 0 := by linear_combination hηsq
    rcases mul_eq_zero.mp hηfac with h1 | h2
    · left
      have hηg0 : η.1 g₀ = 1 := Units.ext (sub_eq_zero.mp h1)
      ext h
      rcases hcoset h with hh | hh
      · exact congrArg Units.val (η.2 h hh)
      · have h3 := η.2 (g₀⁻¹ * h) hh
        rw [map_mul, map_inv, hηg0, inv_one, one_mul] at h3
        exact congrArg Units.val h3
    · right
      have hηg0 : (η.1 g₀ : ℂ) = -1 := by linear_combination h2
      ext h
      rcases hcoset h with hh | hh
      · rw [η.2 h hh, hh]
      · have h3 := η.2 (g₀⁻¹ * h) hh
        have h4 : δ (g₀⁻¹ * h) = 1 := hh
        have hηh : (η.1 h : ℂ) = -1 := by
          have h3' := congrArg Units.val h3
          simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
            Units.val_one, hηg0] at h3'
          linear_combination -h3'
        have hδh : (δ h : ℂ) = -1 := by
          have h4' := congrArg Units.val h4
          simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
            Units.val_one, hδg0_neg] at h4'
          linear_combination -h4'
        rw [hηh, hδh]

/-- Trivial `1`-twisted automorphism always exists (`LinearEquiv.refl`). -/
lemma hasTwistedAut_one {H : Type} [Group H] (V : FDRep ℂ H) :
    HasTwistedAut V 1 :=
  ⟨LinearEquiv.refl ℂ V, fun _ _ => by simp⟩

/-- Restriction commutes with `baseChangeFDRep`: `res_φ (W ⊗_{E,σ} ℂ) ≅ (W|_φ) ⊗_{E,σ} ℂ`. -/
noncomputable def resBaseChangeIso {E G H W : Type} [Field E] [Group G] [Group H]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (φ : H →* G) (σ : E →+* ℂ) (ρE : Representation E G W) :
    resFDRep φ (baseChangeFDRep σ ρE) ≅ baseChangeFDRep σ (ρE.comp φ) :=
  mkFDRepIso (LinearEquiv.refl ℂ _) fun _ _ => rfl

/-- **Proposition 6.4 (`Prop64LowerBoundData` → `homMultiplicity`):**
Combines both the real-character `r`-mark descent branch (`prop_lower_bound_real_char_rmark`) and
the general/nonreal `r × H` equivariant Gram branch (`prop_lower_bound_ekernel_to_homMultiplicity`)
into a uniform `homMultiplicity` lower bound on the identical `E`-representation! -/
lemma homMultiplicity_ge_of_prop64LowerBoundData
    {E H W : Type} [Field E] [NumberField E] [Group H] [Finite H]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (ρE : Representation E H W) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ)
    (h : Prop64LowerBoundData ρE ν χ r) :
    r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) := by
  let : Fintype H := Fintype.ofFinite H
  rcases h with ⟨hreal, 𝒰, _, _, L_E, 𝒪, ζ, c, M, heigen, hclear, hgram, hc, hrel⟩ |
    ⟨𝒰, _, _, L_E, 𝒪, ζ, c, M, hequiv, hclear, hgram, hc, hrel⟩
  · exact Proofs.prop_lower_bound_real_char_rmark ρE ν χ hreal L_E heigen 𝒪 hclear ζ hgram c M hc hrel
  · exact Proofs.prop_lower_bound_ekernel_to_homMultiplicity ρE ν χ L_E hequiv 𝒪 hclear ζ hgram c M hc hrel

/-- **Theorem 2.4 (Cyclic Reduction to Split CM)** (`thm:cm-cyclic-red`):
Proves Step 1 (`projQ_*` from `mwDecomp`, `mwRep ≅ ⨁_i Ind_{H₁}^H (factorMW i)`, and
`lFun χ = ∏_i factorLFun i (χ|_{H₁})` from untwisted local orbit projectors), center degree
`[M : M₀] = [H₁ : H₀]` from `centerAct_fixedField`, factor `L`-function iso-invariance and
direct-sum multiplicativity (from dual local Euler products), Step 2 (`HasTwistedAut` on both
`factorMW i` and local Weil modules from `cm_step2_character_shift_unit`, global
`factorLFun i (ψ · η) = factorLFun i ψ`, and `[H₁ : H₀]` scaling), Step 3 (`step3_mw_iso` from
`splitProjQ` + totally-real complexification splitting, `step3_lFun_eq` from two-step subgroup
restriction + untwisted local `(j, σ)` direct-sum splitting, and `Prop64LowerBoundData` →
`homMultiplicity`), and non-zero germs at `s = 1` from `HasAbsConvEulerAt`! -/
theorem thm_cm_cyclic_reduction_proof
    {H mwSpaceQ : Type} [Group H] [Fintype H] [IsCyclic H]
    [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH)
    (hsplit : ∀ i j (σ : D.splitField i j →+* ℝ) (ψ : (D.centerFixInStab i) →* ℂˣ),
      Inputs.Prop64SeparatedInputs (D.splitRepE i j) σ ψ (analyticOrderNatAt (D.splitLFun i j σ ψ) 1)) :
    ∀ χ : H →* ℂˣ,
      analyticOrderNatAt (D.lFun χ) 1 ≤ homMultiplicity (oneDimFDRep χ) D.mwRep := by
  classical
  have : ∀ k, (D.stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (D.stabSub k)
  -- Step 1 (projQ_idem/orth/sum/equiv PROVED from single decomposition D.mwDecomp!)
  have hproj := Proofs.orth_idempotent_orbit_from_decomp mwRepQ D.stabSub D.factorSpaceQ
    D.mwDecomp D.mwDecomp_perm
  -- Step 1 (MW iso PROVED from derived orthogonal central idempotents on mwRepQ!)
  have hmw_step1_iso :
      Nonempty (D.mwRep ≅ piFDRep fun i : Fin D.numFactors => indSubgroupFDRep (D.stabSub i) (D.factorMW i)) :=
    ⟨cm_step1_idempotent_orbit_iso_rat mwRepQ D.numFactors D.stabSub D.projQ
      hproj.1 hproj.2.1
      (by
        rw [← hproj.2.2.1]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr (by ext q; simp) fun _ _ => rfl)
      hproj.2.2.2⟩
  -- Prove entireness and non-zero germ at s = 1 from CompletedLFunData!
  have hfac_ana : ∀ i (τ : FDRep ℂ (D.stabSub i)),
      AnalyticOnNhd ℂ (D.factorLFun i τ) Set.univ ∧ analyticOrderAt (D.factorLFun i τ) 1 ≠ ⊤ :=
    fun i τ => Proofs.completed_lFun_entire_and_nonzero_germ _ (D.factorLFun_completed i τ)
  have hsplit_ana : ∀ i j (σ : D.splitField i j →+* ℝ) (ψ : (D.centerFixInStab i) →* ℂˣ),
      AnalyticOnNhd ℂ (D.splitLFun i j σ ψ) Set.univ ∧ analyticOrderAt (D.splitLFun i j σ ψ) 1 ≠ ⊤ :=
    fun i j σ ψ => Proofs.completed_lFun_entire_and_nonzero_germ _ (D.splitLFun_completed i j σ ψ)
  intro χ
  -- Step 1 (L-function side): D.lFun χ is defined as ∏_i D.factorLFun i (χ|_{H₁})!
  have hord_step1 : analyticOrderNatAt (D.lFun χ) 1 =
      ∑ i : Fin D.numFactors,
        analyticOrderNatAt (D.factorLFun i (oneDimFDRep (χ.comp (D.stabSub i).subtype))) 1 :=
    (analyticOrderNatAt_finset_prod Finset.univ
      (fun i => D.factorLFun i (oneDimFDRep (χ.comp (D.stabSub i).subtype)))
      (fun i _ => hfac_ana i _)).2.2
  -- Step 1 (MW side): Shapiro / Frobenius reciprocity on proved `hmw_step1_iso`
  have hmw_step1 : homMultiplicity (oneDimFDRep χ) D.mwRep =
      ∑ i : Fin D.numFactors,
        homMultiplicity (oneDimFDRep (χ.comp (D.stabSub i).subtype)) (D.factorMW i) := by
    rw [homMultiplicity_congr ⟨Iso.refl _⟩ hmw_step1_iso, homMultiplicity_pi_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsh := (cm_step1_isotypic_shapiro_proof (D.stabSub i) (oneDimFDRep χ) (D.factorMW i)).1
    rw [hsh]
    have hres : resFDRep (D.stabSub i).subtype (oneDimFDRep χ) ≅
        oneDimFDRep (χ.comp (D.stabSub i).subtype) :=
      mkFDRepIso (LinearEquiv.refl ℂ ℂ) fun _ _ => rfl
    exact homMultiplicity_congr ⟨hres⟩ ⟨Iso.refl _⟩
  rw [hord_step1, hmw_step1]
  refine Finset.sum_le_sum fun i _ => ?_
  -- Prove factorLFun_iso & factorLFun_prod from dual local Euler products!
  have hf_iso : ∀ {τ₁ τ₂ : FDRep ℂ (D.stabSub i)},
      Nonempty (τ₁ ≅ τ₂) → D.factorLFun i τ₁ = D.factorLFun i τ₂ := fun h =>
    lFun_iso_of_eulerProduct (D.factorEuler i) (D.factorLFun i)
      (fun τ => (hfac_ana i τ).1) (D.factorLFun_euler i) h
  have hf_prod : ∀ τ₁ τ₂ : FDRep ℂ (D.stabSub i),
      D.factorLFun i (prodFDRep τ₁ τ₂) = fun s => D.factorLFun i τ₁ s * D.factorLFun i τ₂ s :=
    fun τ₁ τ₂ => lFun_prod_of_eulerProduct (D.factorEuler i) (D.factorLFun i)
      (fun τ => (hfac_ana i τ).1) (D.factorLFun_euler i) τ₁ τ₂
  -- Step 2: Prove centerFinrank from centerAct_fixedField!
  let ψ1 : (D.stabSub i) →* ℂˣ := χ.comp (D.stabSub i).subtype
  let H0 : Subgroup (D.stabSub i) := D.centerFixInStab i
  let ψ0 : H0 →* ℂˣ := ψ1.comp H0.subtype
  have hfin_center : Module.finrank (D.centerBase i) (D.centerField i) = H0.index := by
    change Module.finrank (D.centerBase i) (D.centerField i) = (D.centerFixInStab i).index
    rw [← D.centerAct_ker i]
    exact (Proofs.centerFinrank_eq_index_of_fixedField (D.centerAct i) (D.centerAct_fixedField i)).2
  have hstep2_mw : ∀ η : QuotChars H0, HasTwistedAut (D.factorMW i) η.1 := fun η => by
    let _ : Module (D.centerField i) (LinearMap.range (D.projQ i 1)) := D.instModuleFactorM i
    let _ : IsScalarTower ℚ (D.centerField i) (LinearMap.range (D.projQ i 1)) := D.instTowerFactorM i
    have htw := cm_step2_hasTwistedAut_of_semilinear H0 hfin_center (D.centerAct i)
      (D.centerAct_ker i) (MonoidHom.id (D.stabSub i)) (D.factorRepQ i)
      (fun h x w => Subtype.ext (D.factorRepQ_semilinear i h x w)) η
    have hcomp : η.1.comp (MonoidHom.id (D.stabSub i)) = η.1 := rfl
    rw [hcomp] at htw
    exact htw
  have hstep2_lFun : ∀ η : QuotChars H0,
      D.factorLFun i (oneDimFDRep (ψ1 * η.1)) = D.factorLFun i (oneDimFDRep ψ1) := fun η => by
    let ηInv : QuotChars H0 := ⟨η.1⁻¹, fun h hh => by simp [η.2 h hh]⟩
    have htw_loc : ∀ v : (D.factorEuler i).Place,
        HasTwistedAut ((D.factorEuler i).localV v) (η.1⁻¹.comp ((D.factorEuler i).toG v)) :=
      fun v => cm_step2_hasTwistedAut_of_complexTensorAction H0 hfin_center
        (D.centerAct i) (D.centerAct_ker i) ((D.factorEuler i).toG v)
        ((D.factorEuler i).localV v) (D.factorLocalAct i v) (D.factorLocalAct_smul i v)
        (D.factorLocalAct_equiv i v) ηInv
    exact lFun_oneDim_twist_eq_of_eulerProduct (D.factorEuler i) (D.factorLFun i)
      (fun τ => (hfac_ana i τ).1) (D.factorLFun_euler i) ψ1 η.1 htw_loc
  have hidx_pos : 0 < H0.index := by
    rw [Nat.pos_iff_ne_zero]
    exact Subgroup.index_ne_zero_of_finite
  have hscale_mw := index_mul_homMultiplicity_of_twistedAut H0 (D.factorMW i) ψ1 hstep2_mw
  have hscale_l := index_mul_order_of_twisted_lFun H0 (D.factorLFun i)
    (hfac_ana i) hf_iso hf_prod ψ1 hstep2_lFun
  -- Step 3: Decompose over H₀ via PROVED step3_mw_iso & PROVED two-step step3_lFun_eq!
  have hmw_step3 : homMultiplicity (oneDimFDRep ψ0) (resFDRep H0.subtype (D.factorMW i)) =
      ∑ j : Fin (D.numSplit i), ∑ σ : D.splitField i j →+* ℝ,
        homMultiplicity (oneDimFDRep ψ0) (D.splitMW i j σ) := by
    have hiso3 : Nonempty (resFDRep H0.subtype (D.factorMW i) ≅
        piFDRep fun j : Fin (D.numSplit i) =>
          piFDRep fun σ : D.splitField i j →+* ℝ => D.splitMW i j σ) :=
      ⟨Proofs.cyclicCMReductionData_step3_mw_iso_proved D i⟩
    rw [homMultiplicity_congr ⟨Iso.refl _⟩ hiso3, homMultiplicity_pi_right]
    refine Finset.sum_congr rfl fun j _ => homMultiplicity_pi_right _ _
  have hord_step3 : analyticOrderNatAt (D.factorLFun i (indSubgroupFDRep H0 (oneDimFDRep ψ0))) 1 =
      ∑ j : Fin (D.numSplit i), ∑ σ : D.splitField i j →+* ℝ,
        analyticOrderNatAt (D.splitLFun i j σ ψ0) 1 := by
    rw [Proofs.cyclicCMReductionData_step3_lFun_eq D i ψ0]
    have hinner : ∀ j : Fin (D.numSplit i),
        AnalyticOnNhd ℂ (fun s => ∏ σ : D.splitField i j →+* ℝ, D.splitLFun i j σ ψ0 s) Set.univ ∧
        analyticOrderAt (fun s => ∏ σ : D.splitField i j →+* ℝ, D.splitLFun i j σ ψ0 s) 1 ≠ ⊤ ∧
        analyticOrderNatAt (fun s => ∏ σ : D.splitField i j →+* ℝ, D.splitLFun i j σ ψ0 s) 1 =
          ∑ σ : D.splitField i j →+* ℝ, analyticOrderNatAt (D.splitLFun i j σ ψ0) 1 :=
      fun j => analyticOrderNatAt_finset_prod Finset.univ (fun σ => D.splitLFun i j σ ψ0)
        (fun σ _ => hsplit_ana i j σ ψ0)
    have houter := analyticOrderNatAt_finset_prod Finset.univ
      (fun j => fun s => ∏ σ : D.splitField i j →+* ℝ, D.splitLFun i j σ ψ0 s)
      (fun j _ => ⟨(hinner j).1, (hinner j).2.1⟩)
    rw [houter.2.2]
    exact Finset.sum_congr rfl fun j _ => (hinner j).2.2
  have hmul : H0.index * analyticOrderNatAt (D.factorLFun i (oneDimFDRep ψ1)) 1 ≤
      H0.index * homMultiplicity (oneDimFDRep ψ1) (D.factorMW i) := by
    rw [hscale_l, hscale_mw, hord_step3, hmw_step3]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ =>
      (Inputs.prop64_from_separated_inputs (D.splitRepE i j) σ ψ0
        (analyticOrderNatAt (D.splitLFun i j σ ψ0) 1) (hsplit i j σ ψ0)).2
  exact Nat.le_of_mul_le_mul_left hmul hidx_pos

end BSDArtinCMRM
