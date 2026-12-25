-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Proofs.AlgebraicReductionsA
public import BSDArtinCMRM.Proofs.AssemblyReductions
public import BSDArtinCMRM.Proofs.EulerProductAnalytic

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators TensorProduct
open CategoryTheory

/-! ### Wiring Proposition 2.3 (`prop_rm_dichotomy`) into Theorem 1.2 / Theorem 2.6(ii)

Eliminates the hand-supplied `C = E ∨ C = M` disjunction (`rm_dichotomy_branch`) from
`SelfAdjointRMSystem` by deriving BOTH branches directly from ONE unified centralizer `E`-algebra
`C` equipped with:
1. A faithful `ℝ`-algebra embedding `ι : ℝ ⊗_ℚ C →ₐ[ℝ] ((E →+* ℝ) → ℂ)` extending `E`
   (the exact hypothesis of `prop_rm_dichotomy`),
2. A global Galois action `centralizerAct : G →* (C ≃ₐ[E] C)` acting semilinearly on `mwSpaceK`
   and as pure-complex `C`-ring actions on each local Weil module `(eulerSigma σ).localV v`, and
3. ONE unified `Prop64LowerBoundData` witness on the actual kernel
   `H₀ = (centralizerAct.comp H.subtype).ker`.

Applying `prop_rm_dichotomy` yields either:
- `finrank E C = 1` (`C ≃ₐ[E] E`), forcing `centralizerAct = 1`, `H₀ = ⊤`, and (via
  `indSubgroupTopOneDimIso` + `lFun_iso_of_eulerProduct` + `prop64LowerBoundData_of_mulEquiv`) the
  direct `C = E` branch; or
- `finrank E C = 2`, `IsField C`, `IsEmpty (C →+* ℝ)`, automatically `IsGalois E M` (via
  `Algebra.IsQuadraticExtension.isGalois` in characteristic `0`), yielding the `C = M` witness
  branch (which in turn feeds `BrauerAssemblyMain` to deduce `δ`, `HasTwistedAut`, global
  `α^*`-twist `L`-equality, and `[H : H₀]` scaling). -/

/-- Transport `Prop64LowerBoundData` along a group isomorphism `e : H₁ ≃* H₂` intertwining the
`E`-representations and characters (used in the `C = E` branch where `H₀ = ⊤ ≃* H`). -/
theorem prop64LowerBoundData_of_mulEquiv
    {E H₁ H₂ W : Type} [Field E] [NumberField E]
    [Group H₁] [Finite H₁] [Group H₂] [Finite H₂]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (e : H₁ ≃* H₂)
    (ρ₁ : Representation E H₁ W) (ρ₂ : Representation E H₂ W)
    (hρ : ∀ h : H₁, ρ₂ (e h) = ρ₁ h)
    (ν : E →+* ℝ) (χ₁ : H₁ →* ℂˣ) (χ₂ : H₂ →* ℂˣ)
    (hχ : ∀ h : H₁, χ₂ (e h) = χ₁ h)
    (r : ℕ)
    (hdata : Prop64LowerBoundData ρ₁ ν χ₁ r) :
    Prop64LowerBoundData ρ₂ ν χ₂ r := by
  classical
  dsimp only [Prop64LowerBoundData] at hdata ⊢
  rcases hdata with ⟨hreal₁, 𝒰, instN, instI, L_E, 𝒪, ζ, c, M, heigen₁, h𝒪, hgram, hc, hrel⟩ |
                    ⟨𝒰, instN, instI, L_E, 𝒪, ζ, c, M, hequiv₁, h𝒪, hgram, hc, hrel⟩
  · left
    refine ⟨fun h => ?_, 𝒰, instN, instI, L_E, 𝒪, ζ, c, M, ?_, h𝒪, hgram, hc, hrel⟩
    · have h1 := hreal₁ (e.symm h)
      rwa [← hχ (e.symm h), e.apply_symm_apply] at h1
    · intro g w
      have hg := heigen₁ (e.symm g) w
      have hρg : ρ₁ (e.symm g) = ρ₂ g := by rw [← hρ (e.symm g), e.apply_symm_apply]
      have hχg : χ₁ (e.symm g) = χ₂ g := by rw [← hχ (e.symm g), e.apply_symm_apply]
      rwa [hρg, hχg] at hg
  · right
    let L₂ : (Fin r × H₂ → E) →ₗ[E] W :=
      { toFun := fun v => L_E (fun p => v (p.1, e p.2))
        map_add' := fun u v => L_E.map_add _ _
        map_smul' := fun s v => L_E.map_smul s _ }
    let ζ₂ : Fin r × H₂ → 𝒰 := fun p => ζ (p.1, e.symm p.2)
    refine ⟨𝒰, instN, instI, L₂, 𝒪, ζ₂, c, M, ?_, h𝒪, ?_, hc, ?_⟩
    · intro g v
      have h1 := hequiv₁ (e.symm g) (fun p => v (p.1, e p.2))
      have hρg : ρ₁ (e.symm g) = ρ₂ g := by rw [← hρ (e.symm g), e.apply_symm_apply]
      rw [hρg] at h1
      change ρ₂ g (L_E fun p => v (p.1, e p.2)) = L_E fun p => v (p.1, g⁻¹ * e p.2)
      rw [h1]
      congr 1
      ext ⟨i, a⟩
      simp [map_mul, map_inv]
    · intro i j a b
      have hg := hgram i j (e.symm a) (e.symm b)
      have hχab : χ₁ ((e.symm a)⁻¹ * e.symm b) = χ₂ (a⁻¹ * b) := by
        rw [← hχ, map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply]
      rwa [hχab] at hg
    · intro v hv
      let v₁ : Fin r × H₁ → 𝒪 := fun p => v (p.1, e p.2)
      have hv₁ : L_E (fun p => (v₁ p : E)) = 0 := hv
      have hb := hrel v₁ hv₁
      let _ : Fintype H₁ := Fintype.ofFinite H₁
      let _ : Fintype H₂ := Fintype.ofFinite H₂
      have hlhs :
          (∑ i : Fin r, ∑ a : H₂, (c i * ν (v (i, a) : E)) • ζ₂ (i, a)) =
          (∑ i : Fin r, ∑ a : H₁, (c i * ν (v₁ (i, a) : E)) • ζ (i, a)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine (Fintype.sum_equiv e.toEquiv _ _ fun a => ?_).symm
        simp [v₁, ζ₂]
      have hrhs :
          (∑ i : Fin r, ∑ a : H₂, ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2) =
          (∑ i : Fin r, ∑ a : H₁, ∑ τ : E →+* ℝ, |τ (v₁ (i, a) : E)| ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (Fintype.sum_equiv e.toEquiv _ _ fun a => rfl).symm
      rw [hlhs, hrhs]
      exact hb

/-- When `H₀ = ⊤` inside a finite group `H`, `Ind_{H₀}^H (χ|_{H₀}) ≅ oneDimFDRep χ` as `FDRep ℂ H`. -/
noncomputable def indSubgroupTopOneDimIso {H : Type} [Group H] [Fintype H]
    (H₀ : Subgroup H) (hTop : H₀ = ⊤) (χ : H →* ℂˣ) :
    indSubgroupFDRep H₀ (oneDimFDRep (χ.comp H₀.subtype)) ≅ oneDimFDRep χ := by
  have hmem : ∀ h : H, h ∈ H₀ := fun h => hTop ▸ Subgroup.mem_top h
  let eLin : (indSubgroupFDRep H₀ (oneDimFDRep (χ.comp H₀.subtype)) : Type) ≃ₗ[ℂ]
      (oneDimFDRep χ : Type) :=
    { toFun := fun f => f.1 1
      invFun := fun (z : ℂ) =>
        ⟨fun g => (χ g : ℂ) • z, fun h g => by
          change (χ ((h : H) * g) : ℂ) • z = (χ (h : H) : ℂ) • ((χ g : ℂ) • z)
          rw [map_mul, Units.val_mul, mul_smul]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => Subtype.ext (funext fun g => by
        have hfg : f.1 (g * 1) = (χ g : ℂ) • f.1 1 := f.2 ⟨g, hmem g⟩ 1
        rw [mul_one] at hfg
        exact hfg.symm)
      right_inv := fun (z : ℂ) => by
        change (χ 1 : ℂ) • z = z
        simp }
  refine mkFDRepIso eLin fun g f => ?_
  have hfg : f.1 (g * 1) = (χ g : ℂ) • f.1 1 := f.2 ⟨g, hmem g⟩ 1
  change f.1 (1 * g) = (χ g : ℂ) • f.1 1
  simpa using hfg

/-- Dedicated field carrier `DichotomyCMField C hfield` for the `finrank E C = 2` branch of
`prop_rm_dichotomy`, preventing any `Ring C` vs. `DivisionRing.toRatAlgebra` diamond while
preserving exact `E`-algebra and `C`-module identifications. -/
@[ext]
structure DichotomyCMField (C : Type) [Ring C] (hfield : IsField C) : Type where
  val : C

section DichotomyCMFieldInstances

variable {E C W : Type} [Field E] [Ring C] {hfield : IsField C}

/-- Bijection between `DichotomyCMField C hfield` and `C`. -/
def DichotomyCMField.equivBase : DichotomyCMField C hfield ≃ C where
  toFun x := x.val
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : CommRing (DichotomyCMField C hfield) :=
  let instRing : Ring (DichotomyCMField C hfield) := DichotomyCMField.equivBase.ring
  { instRing with
    mul_comm := fun a b => DichotomyCMField.ext (hfield.mul_comm a.val b.val) }

noncomputable instance : Field (DichotomyCMField C hfield) := by
  classical
  exact
    { (inferInstance : CommRing (DichotomyCMField C hfield)) with
      exists_pair_ne := by
        obtain ⟨x, y, hxy⟩ := hfield.exists_pair_ne
        exact ⟨⟨x⟩, ⟨y⟩, fun h => hxy (congrArg DichotomyCMField.val h)⟩
      inv := fun a => if h : a = 0 then 0 else
        ⟨(hfield.mul_inv_cancel (fun h0 => h (DichotomyCMField.ext h0))).choose⟩
      mul_inv_cancel := fun a ha => by
        change a * (if h : a = 0 then 0 else _) = 1
        simp only [ha, ↓reduceDIte]
        exact DichotomyCMField.ext
          (hfield.mul_inv_cancel (fun h0 => ha (DichotomyCMField.ext h0))).choose_spec
      inv_zero := by
        change (if h : (0 : DichotomyCMField C hfield) = 0 then 0 else _) = 0
        simp
      nnqsmul := _
      qsmul := _ }

noncomputable instance [Algebra E C] : Algebra E (DichotomyCMField C hfield) :=
  RingHom.toAlgebra
    { toFun := fun x => ⟨algebraMap E C x⟩
      map_one' := DichotomyCMField.ext (map_one _)
      map_mul' := fun a b => DichotomyCMField.ext (map_mul _ a b)
      map_zero' := DichotomyCMField.ext (map_zero _)
      map_add' := fun a b => DichotomyCMField.ext (map_add _ a b) }

instance [CharZero C] : CharZero (DichotomyCMField C hfield) where
  cast_injective m n h := by
    have hval : ∀ k : ℕ, (k : DichotomyCMField C hfield).val = (k : C) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.cast_succ, Nat.cast_succ]
        change (k : DichotomyCMField C hfield).val + 1 = (k : C) + 1
        rw [ih]
    have hC : (m : C) = (n : C) := by rw [← hval m, ← hval n, h]
    exact Nat.cast_injective hC

instance [CharZero E] [CharZero C] [Algebra E C] : IsScalarTower ℚ E (DichotomyCMField C hfield) :=
  IsScalarTower.of_algebraMap_eq fun q => by
    have h1 : algebraMap ℚ (DichotomyCMField C hfield) q = (q : DichotomyCMField C hfield) := rfl
    have h2 : algebraMap E (DichotomyCMField C hfield) (algebraMap ℚ E q) =
        (q : DichotomyCMField C hfield) := by
      rw [eq_ratCast, map_ratCast]
    exact h1.trans h2.symm

/-- Canonical `E`-algebra isomorphism `C ≃ₐ[E] DichotomyCMField C hfield`. -/
noncomputable def DichotomyCMField.algEquivBase [Algebra E C] :
    C ≃ₐ[E] DichotomyCMField C hfield where
  toFun c := ⟨c⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

noncomputable instance [AddCommGroup W] [Module C W] :
    Module (DichotomyCMField C hfield) W where
  smul x w := x.val • w
  one_smul w := one_smul C w
  mul_smul x y w := mul_smul x.val y.val w
  smul_zero x := smul_zero x.val
  smul_add x u v := smul_add x.val u v
  add_smul x y w := add_smul x.val y.val w
  zero_smul w := zero_smul C w

instance [Algebra E C] [AddCommGroup W] [Module E W] [Module C W] [IsScalarTower E C W] :
    IsScalarTower E (DichotomyCMField C hfield) W :=
  ⟨fun r x w => by
    change (algebraMap E C r * x.val) • w = r • (x.val • w)
    rw [← Algebra.smul_def, smul_assoc]⟩

end DichotomyCMFieldInstances

/-- **Proposition 2.3 Wired into Theorem 1.2 / Theorem 2.6(ii) (`rm_dichotomy_to_assembly_branch`):**
Given ONE unified centralizer `E`-algebra `C` satisfying the faithful `ℝ`-embedding hypothesis of
`prop_rm_dichotomy`, a global Galois action `centralizerAct : G →* (C ≃ₐ[E] C)` acting semilinearly
on `mwSpaceK` and as pure-complex `C`-ring actions on each `(eulerSigma σ).localV v`, and ONE
unified `Prop64LowerBoundData` on the actual kernel `H₀ = (centralizerAct.comp H.subtype).ker`,
**proves** the exact `SelfAdjointRMSystem.rm_dichotomy_branch` disjunction (`C = E` direct branch
OR `C = M` quadratic Galois CM-field branch) directly from `prop_rm_dichotomy`! -/
theorem rm_dichotomy_to_assembly_branch
    {E G W C : Type}
    [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    [Group G] [Fintype G]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    [Ring C] [Algebra ℚ C] [Algebra E C] [IsScalarTower ℚ E C] [FiniteDimensional ℚ C]
    [Module C W] [IsScalarTower E C W]
    (ρE : Representation E G W)
    (eulerSigma : (E →+* ℝ) → LocalEulerData G)
    (lFunSigma : (E →+* ℝ) → FDRep ℂ G → (ℂ → ℂ))
    (hL_ana : ∀ σ ρ, AnalyticOnNhd ℂ (lFunSigma σ ρ) Set.univ)
    (hL_euler : ∀ σ : E →+* ℝ, HasEulerProduct (eulerSigma σ) (lFunSigma σ))
    (ι : TensorProduct ℚ ℝ C →ₐ[ℝ] ((E →+* ℝ) → ℂ))
    (hι_inj : Function.Injective ι)
    (hι_E : ∀ (x : E) (σ : E →+* ℝ),
      ι (TensorProduct.tmul ℚ (1 : ℝ) (algebraMap E C x)) σ = (σ x : ℂ))
    (centralizerAct : G →* (C ≃ₐ[E] C))
    (hsemiW : ∀ (g : G) (x : C) (w : W), ρE g (x • w) = (centralizerAct g x) • (ρE g w))
    (hlocalAct : ∀ (σ : E →+* ℝ) (v : (eulerSigma σ).Place),
      ∃ actC : C →+* Module.End ℂ ((eulerSigma σ).localV v),
        ∀ (d : (eulerSigma σ).Decomp v) (x : C) (u : (eulerSigma σ).localV v),
          ((eulerSigma σ).localV v).ρ d (actC x u) =
            actC (centralizerAct ((eulerSigma σ).toG v d) x)
              (((eulerSigma σ).localV v).ρ d u))
    (hprop64 : ∀ (H : Subgroup G) [IsCyclic H] (σ : E →+* ℝ),
      let H₀ : Subgroup H := (centralizerAct.comp H.subtype).ker
      let _ : Fintype H := Fintype.ofFinite H
      ∀ (ψ : H₀ →* ℂˣ),
        Prop64LowerBoundData (ρE.comp (H.subtype.comp H₀.subtype)) σ ψ
          (analyticOrderNatAt
            (lFunSigma σ (indSubgroupFDRep H (indSubgroupFDRep H₀ (oneDimFDRep ψ)))) 1)) :
    (∀ (σ : E →+* ℝ) (H : Subgroup G) [IsCyclic H] (χ : H →* ℂˣ),
      Prop64LowerBoundData (ρE.comp H.subtype) σ χ
        (analyticOrderNatAt (lFunSigma σ (indSubgroupFDRep H (oneDimFDRep χ))) 1))
    ∨
    (∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra E M) (_ : IsGalois E M)
        (_ : Module M W) (_ : IsScalarTower E M W)
        (_ : Module.finrank E M = 2)
        (cmAct : G →* (M ≃ₐ[E] M)),
        IsEmpty (M →+* ℝ) ∧
        (∀ (g : G) (x : M) (w : W), ρE g (x • w) = (cmAct g x) • (ρE g w)) ∧
        (∀ (σ : E →+* ℝ) (v : (eulerSigma σ).Place),
          ∃ actM : M →+* Module.End ℂ ((eulerSigma σ).localV v),
            ∀ (d : (eulerSigma σ).Decomp v) (x : M) (u : (eulerSigma σ).localV v),
              ((eulerSigma σ).localV v).ρ d (actM x u) =
                actM (cmAct ((eulerSigma σ).toG v d) x) (((eulerSigma σ).localV v).ρ d u)) ∧
        (∀ (H : Subgroup G) [IsCyclic H] (σ : E →+* ℝ),
          let H₀ : Subgroup H := (cmAct.comp H.subtype).ker
          let _ : Fintype H := Fintype.ofFinite H
          ∀ (ψ : H₀ →* ℂˣ),
            Prop64LowerBoundData (ρE.comp (H.subtype.comp H₀.subtype)) σ ψ
              (analyticOrderNatAt
                (lFunSigma σ (indSubgroupFDRep H (indSubgroupFDRep H₀ (oneDimFDRep ψ)))) 1))) := by
  classical
  have hdich := prop_rm_dichotomy ι hι_inj hι_E
  rcases hdich.2.2 with ⟨_, hbij⟩ | ⟨hdeg2, hfield, _, hempty⟩
  · -- Case 1 (C = E): every E-automorphism of C is trivial, so H₀ = ⊤.
    left
    intro σ H _ χ
    let _ : Fintype H := Fintype.ofFinite H
    let H₀ : Subgroup H := (centralizerAct.comp H.subtype).ker
    have hact_triv : ∀ g : G, centralizerAct g = 1 := by
      intro g
      ext c
      obtain ⟨x, rfl⟩ := hbij.2 c
      exact (centralizerAct g).commutes x
    have hH0_top : H₀ = ⊤ := by
      rw [eq_top_iff]
      intro h _
      show centralizerAct (h : G) = 1
      exact hact_triv (h : G)
    let eTop : H₀ ≃* H :=
      { toFun := fun h => h.1
        invFun := fun h => ⟨h, hH0_top ▸ Subgroup.mem_top h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    let ψ : H₀ →* ℂˣ := χ.comp H₀.subtype
    have hL_eq :
        lFunSigma σ (indSubgroupFDRep H (indSubgroupFDRep H₀ (oneDimFDRep ψ))) =
        lFunSigma σ (indSubgroupFDRep H (oneDimFDRep χ)) := by
      refine lFun_iso_of_eulerProduct (eulerSigma σ) (lFunSigma σ) (hL_ana σ) (hL_euler σ) ?_
      exact ⟨indMapIsoLocal H (indSubgroupTopOneDimIso H₀ hH0_top χ)⟩
    have hdata0 := hprop64 H σ ψ
    rw [hL_eq] at hdata0
    exact prop64LowerBoundData_of_mulEquiv eTop
      (ρE.comp (H.subtype.comp H₀.subtype)) (ρE.comp H.subtype)
      (fun _ => rfl) σ ψ χ (fun _ => rfl) _ hdata0
  · -- Case 2 (C = M): C is a quadratic CM field over E, automatically Galois in char 0.
    right
    have : Nontrivial C := by
      obtain ⟨x, y, hxy⟩ := hfield.exists_pair_ne
      exact ⟨⟨x, y, hxy⟩⟩
    have hcharC : CharZero C :=
      charZero_of_injective_algebraMap (algebraMap ℚ C).injective
    let M := DichotomyCMField C hfield
    let eAlg : C ≃ₐ[E] M := DichotomyCMField.algEquivBase (E := E) (hfield := hfield)
    have hfin_EM : Module.finrank E M = 2 := by
      rw [← eAlg.toLinearEquiv.finrank_eq, hdeg2]
    have hfd_EM : FiniteDimensional E M := Module.finite_of_finrank_eq_succ hfin_EM
    have hfd_QM : FiniteDimensional ℚ M := FiniteDimensional.trans ℚ E M
    have hNF_M : NumberField M := ⟨⟩
    have hquad_EM : Algebra.IsQuadraticExtension E M := ⟨hfin_EM⟩
    have hsep_EM : Algebra.IsSeparable E M := inferInstance
    have hGal_EM : IsGalois E M := inferInstance
    let cmAct : G →* (M ≃ₐ[E] M) :=
      { toFun := fun g => eAlg.symm.trans ((centralizerAct g).trans eAlg)
        map_one' := by ext x; simp [eAlg]
        map_mul' := fun g₁ g₂ => by ext x; simp [map_mul, eAlg] }
    have hker_eq : ∀ H : Subgroup G, (cmAct.comp H.subtype).ker = (centralizerAct.comp H.subtype).ker := by
      intro H
      ext h
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, cmAct,
        MonoidHom.coe_mk, OneHom.coe_mk]
      constructor
      · intro heq
        ext c
        have h1 := congrArg (fun f : M ≃ₐ[E] M => f (eAlg c)) heq
        exact eAlg.injective h1
      · intro heq
        ext x
        change (eAlg (centralizerAct (h : G) (eAlg.symm x))).val = x.val
        rw [heq]
        exact congrArg DichotomyCMField.val (eAlg.apply_symm_apply x)
    have hemptyM : IsEmpty (M →+* ℝ) :=
      ⟨fun τ => hempty.false (τ.comp eAlg.toRingHom)⟩
    refine ⟨M, inferInstance, hNF_M, inferInstance, hGal_EM, inferInstance, inferInstance,
      hfin_EM, cmAct, hemptyM, ?_, ?_, ?_⟩
    · intro g x w
      exact hsemiW g x.val w
    · intro σ v
      obtain ⟨actC, hsemiC⟩ := hlocalAct σ v
      refine ⟨actC.comp eAlg.symm.toRingHom, fun d x u => ?_⟩
      exact hsemiC d x.val u
    · intro H _ σ H₀_M _ ψ
      let H₀_C : Subgroup H := (centralizerAct.comp H.subtype).ker
      have hH_eq : H₀_M = H₀_C := hker_eq H
      let eSub : H₀_C ≃* H₀_M := MulEquiv.subgroupCongr hH_eq.symm
      let ψC : H₀_C →* ℂˣ := ψ.comp eSub.toMonoidHom
      have hiso_ind : indSubgroupFDRep H₀_C (oneDimFDRep ψC) ≅ indSubgroupFDRep H₀_M (oneDimFDRep ψ) := by
        let eInd : (indSubgroupFDRep H₀_C (oneDimFDRep ψC) : Type) ≃ₗ[ℂ]
            (indSubgroupFDRep H₀_M (oneDimFDRep ψ) : Type) :=
          { toFun := fun f =>
              ⟨f.1, fun h g => by
                have h2 : f.1 ((h : H) * g) = (ψC (eSub.symm h) : ℂ) • f.1 g :=
                  f.2 (eSub.symm h) g
                change f.1 ((h : H) * g) = (ψ h : ℂ) • f.1 g
                rw [h2]
                simp [ψC]⟩
            invFun := fun f =>
              ⟨f.1, fun h g => by
                have h2 : f.1 ((h : H) * g) = (ψ (eSub h) : ℂ) • f.1 g :=
                  f.2 (eSub h) g
                change f.1 ((h : H) * g) = (ψC h : ℂ) • f.1 g
                exact h2⟩
            map_add' := fun _ _ => Subtype.ext rfl
            map_smul' := fun _ _ => Subtype.ext rfl
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
        exact mkFDRepIso eInd fun _ _ => Subtype.ext rfl
      have hL_eq :
          lFunSigma σ (indSubgroupFDRep H (indSubgroupFDRep H₀_C (oneDimFDRep ψC))) =
          lFunSigma σ (indSubgroupFDRep H (indSubgroupFDRep H₀_M (oneDimFDRep ψ))) :=
        lFun_iso_of_eulerProduct (eulerSigma σ) (lFunSigma σ) (hL_ana σ) (hL_euler σ)
          ⟨indMapIsoLocal H hiso_ind⟩
      have hdataC := hprop64 H σ ψC
      rw [hL_eq] at hdataC
      exact prop64LowerBoundData_of_mulEquiv eSub
        (ρE.comp (H.subtype.comp H₀_C.subtype)) (ρE.comp (H.subtype.comp H₀_M.subtype))
        (fun _ => rfl) σ ψC ψ (fun _ => rfl) _ hdataC

end BSDArtinCMRM.Proofs
