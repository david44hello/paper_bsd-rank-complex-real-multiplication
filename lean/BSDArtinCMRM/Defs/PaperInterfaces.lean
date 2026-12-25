-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.SubgroupEulerDefs
public import BSDArtinCMRM.Defs.Blocks345Defs
public import BSDArtinCMRM.Inputs.SeparatedBundleDefs
public import Mathlib.Analysis.InnerProductSpace.Defs

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators Classical
open CategoryTheory

/-! ### Conditional Assembly Interfaces (Sections 1, 2, and 7)

The structures below define the **conditional assembly interfaces** for Theorem 2.4, Theorem 2.6,
Theorem 1.1, and Theorem 1.2. All derivable algebraic, representation-theoretic, and analytic
compatibility laws are **proved** in Lean rather than assumed:
- **Block 1 (Representation & local-block identifications — PROVED):**
  - `PotentiallyCMSystem.cyclicRed` acts directly on `S.mwRepKQ.comp H.subtype` and
    `restrictEulerData S.eulerK H`, proving both `cyclicRed_mw` (`ratBaseChange_res_iso`) and
    global Artin induction `S.lFunK (Ind_H ψ) = (S.cyclicRed H).lFun ψ`
    (`global_lFun_indSubgroup_eq_single`, single-character friendly).
  - Step 1 local Euler factorization (`lFun χ = ∏_i factorLFun i (χ|_{H₁})`) is proved from
    untwisted `eulerH.Decomp v`-permuted orthogonal projectors `projLocal` BEFORE twisting via
    `orbitFactorEuler` and `localEulerFactor_idempotent_orbit_eq_prod`.
  - Step 3 Mordell–Weil splitting (`resFDRep H₀ (factorMW i) ≅ ⨁_{j, σ} splitMW i j σ`) is
    proved from `H₀`-equivariant orthogonal `ℚ`-idempotents `splitProjQ` and totally-real
    complexification splitting (`step3_mw_iso_of_orth_idempotents`).
  - Step 3 local Euler factorization (`factorLFun i (Ind_{H₀}^{H₁} ψ₀) = ∏_{j, σ} splitLFun i j σ ψ₀`)
    is proved in two steps: first subgroup restriction to `H₀` (`restrictEulerData`), then
    untwisted `(j, σ)` direct-sum splitting `splitLocalIso` BEFORE twisting
    (`localEulerFactor_indSubgroup_eq_prod` + `localEulerFactor_piLocalV_eq_prod`).
  - `IsogenousProductSystem` derives complex Mordell–Weil splitting from a single `ℚ`-linear
    `Gal(P/F)`-equivariant rational isogeny passed through complexification, finite products,
    `Gal(K/P)`-descent, and `rm_ratMW_iso_mwRep`, and proves `HasEulerProduct Q.eulerProd Q.lFun`
    from an untwisted same-place direct-sum Weil-module splitting BEFORE twisting
    (`localEulerFactor_samePlace_inflate_eq_prod`).
- **Block 2 (Global & local endomorphism / splitting actions — PROVED):**
  - Step 1 orthogonal idempotents (`projQ_idem`, `projQ_orth`, `projQ_sum`, `projQ_equiv`) are
    derived from ONE `H`-equivariant decomposition `mwDecomp` (allowing arbitrary internal
    stabilizer actions via `orth_idempotent_orbit_from_decomp`).
  - Center extension degree `[M : M₀] = [H₁ : H₀]` is proved from `centerAct_fixedField` via
    Galois correspondence (`centerFinrank_eq_index_of_fixedField`).
  - `SelfAdjointRMSystem` derives `centralizerEmbed : ℝ ⊗_ℚ C →ₐ[ℝ] ((E →+* ℝ) → ℂ)` and its
    injectivity from a faithful real Hodge action (`centralizerEmbed_of_realHodgeAction_C`),
    enforces `actC (algebraMap E centralizer e) = (σ e : ℂ) • id` in `localCentralizerAct`, and
    proves the `C = E ∨ C = M` dichotomy and CM-twist descent via `prop_rm_dichotomy`.
  - Step 3 totally-real/CM field (`splitField i j := fixedSubfieldOfInvolution (splitRosati i j)`)
    is proved on `fixedSubalgebra (splitMatAut i j)` via `Step3CMField.lean`.
- **Block 3 (Analytic continuation, global order `≤ 1`, & non-zero germs — PROVED):**
  - `CyclicCMReductionData.lFun` and `IsogenousProductSystem.lFun` are **defined** as finite
    products of factor `L`-functions (proving entireness, finite order, and Euler product on
    `Re s > 3/2`).
  - `SelfAdjointRMSystem.lFunSigmaK` entireness, global `HasOrderAtMostOneOn` via Mathlib's
    `PhragmenLindelof.vertical_strip` with cosine-power multiplier, removable critical-line
    filling (`prop_rm_completion_removable_extension`), and non-zero germ at `s = 1` via
    Mathlib's Deligne factor `Complex.Gammaℂ` are ALL **proved** from `lFunSigmaK_prop31`
    (`Prop31CompletedLFunData`, NO raw `lFunSigmaK_analytic` or `lFunSigmaK_absConv`!).
  - `PotentiallyCMSystem.lFunK` and `CyclicCMReductionData.{factorLFun, splitLFun}` entireness and
    non-zero germs at `s = 1` are **proved** from `CompletedLFunData` via
    `lFun_entire_and_nonzero_germ_of_completed` (NO raw `*_analytic` or `*_absConv`!).
- **Block 4 (Section 3 Proposition 3.6 upper bounds — PROVED):**
  - `SelfAdjointRMSystem` derives `finrank E mwSpaceK ≤ ord_{s=1} L(A/K, σ, 1)` directly from
    `upper_bound_sigmaK_samples` (`RMUpperBoundClosureData` at actual degree `g = [E : ℚ]`) via
    converse-proof `E_hi_s = o(1)`, load-bearing Section 3.4–3.5 local nefness, midpoint, and
    `f_w`-cycle stability bounds, 4-interval-pair summation, fair shift-bit odd-lag cancellation,
    Frobenius angle irrationality, and coupled limit squeeze (`rm_upper_bound_of_closure_data`).
  - `PotentiallyCMSystem` derives `finrank ℂ mwRepK ≤ ord_{s=1} L(A/K, 1)` directly from
    trivial-subgroup (`H = ⊥`) per-split `split_cm_upper_samples` (`RMUpperBoundClosureData` at
    actual degree `g = [splitField i j : ℚ]`) via `rm_upper_bound_of_closure_data` and
    `cm_upper_bound_K_of_split_bounds` (NO raw `upper_bound_K` or `upper_bound_sigmaK`!).
- **Block 5 (Section 6 Proposition 6.4 lower bounds — PROVED from separated outside inputs):**
  - `PotentiallyCMSystem.split_cm_prop64`, `SelfAdjointRMSystem.prop64_on_centralizer_ker`, and
    `thm_cm_cyclic_reduction` take `Inputs.Prop64SeparatedInputs` (separating the six cited
    outside-input blocks `OutsideSec4LiftData`, `OutsideSec4BlockData`, `OutsideSec5CalibData`,
    `OutsideDescentData`, unconditional `OutsidePairEquivData`, and `OutsideSlopeData` with
    kernel-checked consistency witnesses and zero `hblock_realization` black boxes), proving
    connected circle section + 2-object CM period lift + finite subgroup reduction (`Step4eA`),
    Grönwall volume integrality + `Q = I` collapse + joint radical quotient + central-idempotent
    direction extraction Eq. (4.6) (`Step4eB`), Moret–Bailly nontorsion + masked calibration +
    `g`-stage telescoping (`Step4eC`), explicit `phiQ` field descent (`Step2c2`), unconditional
    Chebotarev thick-point equivariance (`Step1c3`), Kronecker-Gram Harder–Narasimhan slope
    comparison Eq. (6.6) (`Step3b1`), and `r ≤ homMultiplicity` via weak approximation and flat
    base change!
- Inflation compatibility, embedding independence of `baseEDim` and `interEDim` (via flat base
  change), global `L`-function iso-invariance and direct-sum multiplicativity, and Eq. (2.2)
  cyclic factorization are all **proved** in Lean.

Constructing concrete abelian varieties `A/F`, polarizations, Mordell–Weil representations,
`ℓ`-adic `H¹_ét` / Weil–Deligne Euler data, analytic/arithmetic-intersection inputs packaged in
`CompletedLFunData`, `Prop31CompletedLFunData`, `RMUpperBoundClosureData`, and
`Inputs.Prop64SeparatedInputs`, and the 15 cited papers remains outside pinned Mathlib `v4.35.0`
(`56a00585`).
-/

/-- **Proposition 6.4 `E`-Kernel Lower-Bound Witness (`Prop64LowerBoundData`):**
Given a totally real number field `E`, finite group `H`, finite-dimensional `E`-representation
`ρE : Representation E H W`, real embedding `ν : E →+* ℝ`, character `χ : H →* ℂˣ`, and target
dimension `r : ℕ`, packages either:
1. **Real-character `r`-mark descent branch:** `∀ h, (χ h : ℂ) = 1 ∨ (χ h : ℂ) = -1` together with
   an `E`-linear map `L_E : (Fin r → E) →ₗ[E] W` landing in the `E`-rational `χ`-eigenspace, an
   order `𝒪 ≤ E` with `HasIntDenominators 𝒪`, orthonormal vectors `ζ : Fin r → 𝒰`, and the
   field-case Eq. (6.6) relation bound on `ker L_E ∩ 𝒪^{Fin r}` with `∀ i, M < (c i)²`; or
2. **General / nonreal `r × H` equivariant branch:** an `H`-equivariant `E`-linear map
   `L_E : (Fin r × H → E) →ₗ[E] W`, an order `𝒪 ≤ E` with `HasIntDenominators 𝒪`, vectors
   `ζ : Fin r × H → 𝒰` satisfying the Gram law Eq. (4.6), and the Eq. (6.6) relation bound on
   `ker L_E ∩ 𝒪^{Fin r × H}` with `∀ i, M < (c i)²`.

In BOTH branches, `Prop64EKernel.lean` **proves**
`r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE)`. -/
def Prop64LowerBoundData {E H W : Type} [Field E] [NumberField E] [Group H] [Finite H]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (ρE : Representation E H W) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ) : Prop :=
  let _ : Fintype H := Fintype.ofFinite H
  ((∀ h : H, (χ h : ℂ) = 1 ∨ (χ h : ℂ) = -1) ∧
    ∃ (𝒰 : Type) (_ : NormedAddCommGroup 𝒰) (_ : InnerProductSpace ℝ 𝒰)
      (L_E : (Fin r → E) →ₗ[E] W) (𝒪 : Subring E) (ζ : Fin r → 𝒰) (c : Fin r → ℝ) (M : ℝ),
      (∀ (g : H) (w : Fin r → E),
        ((χ g : ℂ) = 1 → ρE g (L_E w) = L_E w) ∧
        ((χ g : ℂ) = -1 → ρE g (L_E w) = -L_E w)) ∧
      HasIntDenominators 𝒪 ∧
      (∀ i j : Fin r, inner ℝ (ζ i) (ζ j) = if i = j then 1 else 0) ∧
      (∀ i, M < (c i) ^ 2) ∧
      (∀ v : Fin r → 𝒪, L_E (fun i => (v i : E)) = 0 →
        ‖∑ i : Fin r, (c i * ν (v i : E)) • ζ i‖ ^ 2 ≤
          M * ∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i : E)| ^ 2))
  ∨
  (∃ (𝒰 : Type) (_ : NormedAddCommGroup 𝒰) (_ : InnerProductSpace ℝ 𝒰)
      (L_E : (Fin r × H → E) →ₗ[E] W) (𝒪 : Subring E) (ζ : Fin r × H → 𝒰) (c : Fin r → ℝ) (M : ℝ),
      (∀ (g : H) (v : Fin r × H → E), ρE g (L_E v) = L_E (fun p => v (p.1, g⁻¹ * p.2))) ∧
      HasIntDenominators 𝒪 ∧
      (∀ (i j : Fin r) (a b : H),
        inner ℝ (ζ (i, a)) (ζ (j, b)) = if i = j then ((χ (a⁻¹ * b) : ℂ)).re else 0) ∧
      (∀ i, M < (c i) ^ 2) ∧
      (∀ v : Fin r × H → 𝒪, L_E (fun p => (v p : E)) = 0 →
        ‖∑ i : Fin r, ∑ a : H, (c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2 ≤
          M * ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2))

/-- Conditional reduction data for a single cyclic potentially CM problem `(A/B, K/B)` as in
Theorem 2.4 (`thm:cm-cyclic-red`), parameterized directly over the given rational Mordell–Weil
representation `mwRepQ` and dual local Euler data `eulerH`.

Step 1 (`projQ_*`, `mwRep ≅ ⨁_i Ind_{H₁}^H (factorMW i)`, and `lFun χ = ∏_i factorLFun i (χ|_{H₁})`
from untwisted local orbit projectors `projLocal`), center degree `[M : M₀] = [H₁ : H₀]` from
`centerAct_fixedField`, Step 2 (`HasTwistedAut` & twist `L`-invariance), Step 3 (`step3_mw_iso`
from `splitProjQ` + totally-real complexification splitting, and `step3_lFun_eq` from two-step
subgroup restriction + untwisted local `(j, σ)` direct-sum splitting), and non-zero germs at `s = 1`
(from `CompletedLFunData`) are ALL **proved** in Lean! -/
structure CyclicCMReductionData (H : Type) [Group H] [Fintype H] [IsCyclic H]
    (mwSpaceQ : Type) [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    (mwRepQ : Representation ℚ H mwSpaceQ) (eulerH : LocalEulerData H) where
  /-- Index set of `B`-simple isogeny factors of `A`. -/
  numFactors : ℕ
  /-- Stabilizer subgroup `H₁ ≤ H` (Step 1) and center-fixing subgroup `H₀ ≤ H₁` (Step 2). -/
  stabSub : Fin numFactors → Subgroup H
  centerFixInStab : (i : Fin numFactors) → Subgroup (stabSub i)
  /-- Step 1 single `ℚ`-linear orbit decomposition of `mwSpaceQ` (allowing arbitrary internal
  `stabSub i`-actions; proves `projQ_idem`, `projQ_orth`, `projQ_sum`, `projQ_equiv` via
  `orth_idempotent_orbit_from_decomp`!). -/
  factorSpaceQ : Fin numFactors → Type
  [instAddCommGroupFacQ : ∀ i, AddCommGroup (factorSpaceQ i)]
  [instModuleFacQ : ∀ i, Module ℚ (factorSpaceQ i)]
  mwDecomp :
    letI : ∀ i, (stabSub i).Normal := fun i => Subgroup.normal_of_isMulCommutative (stabSub i)
    mwSpaceQ ≃ₗ[ℚ] (∀ i : Fin numFactors, (H ⧸ stabSub i) → factorSpaceQ i)
  mwDecomp_perm :
    letI : ∀ i, (stabSub i).Normal := fun i => Subgroup.normal_of_isMulCommutative (stabSub i)
    ∀ (h : H) (i : Fin numFactors) (q : H ⧸ stabSub i) (u : factorSpaceQ i),
      ∃ u' : factorSpaceQ i,
        mwDecomp (mwRepQ h (mwDecomp.symm (Pi.single i (Pi.single q u)))) =
          Pi.single i (Pi.single ((h : H ⧸ stabSub i) * q) u')
  /-- Step 1 untwisted local `eulerH.Decomp v`-permuted orthogonal projectors on `eulerH.localV v`
  BEFORE twisting (defines `factorEuler i := orbitFactorEuler ...` and proves the Step 1 global
  `L`-factorization via `localEulerFactor_idempotent_orbit_eq_prod`!). -/
  projLocal :
    letI : ∀ i, (stabSub i).Normal := fun i => Subgroup.normal_of_isMulCommutative (stabSub i)
    ∀ (v : eulerH.Place) (i : Fin numFactors), (H ⧸ stabSub i) → Module.End ℂ (eulerH.localV v)
  projLocal_idem :
    letI : ∀ i, (stabSub i).Normal := fun i => Subgroup.normal_of_isMulCommutative (stabSub i)
    ∀ v i q, projLocal v i q ∘ₗ projLocal v i q = projLocal v i q
  projLocal_orth :
    letI : ∀ i, (stabSub i).Normal := fun i => Subgroup.normal_of_isMulCommutative (stabSub i)
    ∀ v i q j r, (i ≠ j ∨ ¬ HEq q r) → projLocal v i q ∘ₗ projLocal v j r = 0
  projLocal_sum :
    letI : ∀ i, (stabSub i).Normal := fun i => Subgroup.normal_of_isMulCommutative (stabSub i)
    ∀ v, (∑ i : Fin numFactors, ∑ q : H ⧸ stabSub i, projLocal v i q) = LinearMap.id
  projLocal_equiv :
    letI : ∀ i, (stabSub i).Normal := fun i => Subgroup.normal_of_isMulCommutative (stabSub i)
    ∀ (v : eulerH.Place) (d : eulerH.Decomp v) (i : Fin numFactors)
      (q : H ⧸ stabSub i) (u : eulerH.localV v),
      (eulerH.localV v).ρ d (projLocal v i q u) =
        projLocal v i (((eulerH.toG v d : H) : H ⧸ stabSub i) * q) ((eulerH.localV v).ρ d u)
  /-- Step 2 center field extension `M i / M₀ i` with Galois action `centerAct i : H₁ →* Gal(M/M₀)`
  whose kernel is `H₀ = centerFixInStab i` and whose range has fixed field `⊥ = M₀ i`
  (PROVES `[M : M₀] = [H₁ : H₀]` via `centerFinrank_eq_index_of_fixedField`!). -/
  centerBase : Fin numFactors → Type
  [instFieldM0 : ∀ i, Field (centerBase i)]
  [instNFM0 : ∀ i, NumberField (centerBase i)]
  centerField : Fin numFactors → Type
  [instFieldM : ∀ i, Field (centerField i)]
  [instNFM : ∀ i, NumberField (centerField i)]
  [instAlgM : ∀ i, Algebra (centerBase i) (centerField i)]
  [instGaloisM : ∀ i, IsGalois (centerBase i) (centerField i)]
  centerAct : ∀ i, stabSub i →* (centerField i ≃ₐ[centerBase i] centerField i)
  centerAct_ker : ∀ i, (centerAct i).ker = centerFixInStab i
  centerAct_fixedField : ∀ i, IntermediateField.fixedField (MonoidHom.range (centerAct i)) = ⊥
  /-- Step 2 semilinear `M i`-module structure on the `i`-th isotypic rational summand
  `LinearMap.range (decompOrbitProjQ stabSub factorSpaceQ mwDecomp i 1)`. -/
  [instModuleFactorM : ∀ i,
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    Module (centerField i) (LinearMap.range (decompOrbitProjQ stabSub factorSpaceQ mwDecomp i 1))]
  [instTowerFactorM : ∀ i,
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    IsScalarTower ℚ (centerField i)
      (LinearMap.range (decompOrbitProjQ stabSub factorSpaceQ mwDecomp i 1))]
  factorRepQ_semilinear :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ (i : Fin numFactors) (h : stabSub i) (x : centerField i)
      (w : LinearMap.range (decompOrbitProjQ stabSub factorSpaceQ mwDecomp i 1)),
      mwRepQ (h : H) ((x • w).1) = (centerAct i h x • (⟨mwRepQ (h : H) w.1, by
        rcases w.2 with ⟨u, hu⟩
        have hperm := mwDecomp_perm (h : H) i 1 (mwDecomp u i 1)
        rcases hperm with ⟨u', hu'⟩
        have h1 : ((h : H) : H ⧸ stabSub i) = 1 := (QuotientGroup.eq_one_iff (h : H)).mpr h.2
        rw [h1, one_mul] at hu'
        refine ⟨mwDecomp.symm (Pi.single i (Pi.single 1 u')), ?_⟩
        change decompOrbitProjQ stabSub factorSpaceQ mwDecomp i 1
          (mwDecomp.symm (Pi.single i (Pi.single 1 u'))) = mwRepQ (h : H) w.1
        rw [← hu]
        have hwu : mwRepQ (h : H) (decompOrbitProjQ stabSub factorSpaceQ mwDecomp i 1 u) =
            mwDecomp.symm (Pi.single i (Pi.single 1 u')) := by
          apply mwDecomp.injective
          rw [LinearEquiv.apply_symm_apply]
          exact hu'
        rw [hwu]
        simp [decompOrbitProjQ]⟩ :
        LinearMap.range (decompOrbitProjQ stabSub factorSpaceQ mwDecomp i 1))).1
  /-- Factor `H₁`-level analytic `L`-function `L(A₁/B₁, -, s)` attached to the defined orbit Euler
  data `orbitFactorEuler`. Entireness and non-zero germ at `s = 1` are **proved** from
  `factorLFun_completed` via `lFun_entire_and_nonzero_germ_of_completed`! -/
  factorLFun : (i : Fin numFactors) → FDRep ℂ (stabSub i) → (ℂ → ℂ)
  factorLFun_completed : ∀ i (τ : FDRep ℂ (stabSub i)), CompletedLFunData (factorLFun i τ)
  factorLFun_euler :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ i, HasEulerProduct
      (orbitFactorEuler eulerH (stabSub i) (fun v => projLocal v i)
        (fun v d q u => projLocal_equiv v d i q u))
      (factorLFun i)
  /-- Pure-complex `ℂ ⊗_ℚ M i` ring action on each local Weil module of `orbitFactorEuler`
  (proves global `factorLFun i (ψ · η) = factorLFun i ψ` via `cm_step2_character_shift_unit`!). -/
  factorLocalAct :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ (i : Fin numFactors)
      (v : (orbitFactorEuler eulerH (stabSub i) (fun v' => projLocal v' i)
        (fun v' d q u => projLocal_equiv v' d i q u)).Place),
      TensorProduct ℚ ℂ (centerField i) →+*
        Module.End ℂ ((orbitFactorEuler eulerH (stabSub i) (fun v' => projLocal v' i)
          (fun v' d q u => projLocal_equiv v' d i q u)).localV v)
  factorLocalAct_smul :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ (i : Fin numFactors) v (a : ℂ) (t : TensorProduct ℚ ℂ (centerField i)) u,
      factorLocalAct i v (a • t) u = a • factorLocalAct i v t u
  factorLocalAct_equiv :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ (i : Fin numFactors) v d (t : TensorProduct ℚ ℂ (centerField i)) u,
      ((orbitFactorEuler eulerH (stabSub i) (fun v' => projLocal v' i)
        (fun v' d' q u' => projLocal_equiv v' d' i q u')).localV v).ρ d (factorLocalAct i v t u) =
      factorLocalAct i v
        (Algebra.TensorProduct.map (AlgHom.id ℚ ℂ)
          ((centerAct i ((orbitFactorEuler eulerH (stabSub i) (fun v' => projLocal v' i)
            (fun v' d' q u' => projLocal_equiv v' d' i q u')).toG v d)).toAlgHom.restrictScalars ℚ) t)
        (((orbitFactorEuler eulerH (stabSub i) (fun v' => projLocal v' i)
          (fun v' d' q u' => projLocal_equiv v' d' i q u')).localV v).ρ d u)
  /-- Number of `K₀`-simple split-CM factors `A₀/K₀` of the `i`-th isotypic component (Step 3). -/
  numSplit : Fin numFactors → ℕ
  /-- Step 3 matrix algebra degree `e₀ ≥ 1`, automorphism `φ_mat` of `M_{e₀}(M_i)`, CM field `M'`
  identified with `fixedSubalgebra (splitMatAut i j)`, Rosati involution `splitRosati i j`, and
  supplied real splitting with positive-trace involution. -/
  splitMatDeg : (i : Fin numFactors) → Fin (numSplit i) → ℕ
  [instNeZeroSplitDeg : ∀ i j, NeZero (splitMatDeg i j)]
  splitMatAut : ∀ (i : Fin numFactors) (j : Fin (numSplit i)),
    Matrix (Fin (splitMatDeg i j)) (Fin (splitMatDeg i j)) (centerField i) ≃ₐ[centerField i]
      Matrix (Fin (splitMatDeg i j)) (Fin (splitMatDeg i j)) (centerField i)
  splitCMField : (i : Fin numFactors) → Fin (numSplit i) → Type
  [instFieldSplitCM : ∀ i j, Field (splitCMField i j)]
  [instNFSplitCM : ∀ i j, NumberField (splitCMField i j)]
  [instAlgSplitCM : ∀ i j, Algebra (centerField i) (splitCMField i j)]
  [instTowerSplitCM : ∀ i j, IsScalarTower ℚ (centerField i) (splitCMField i j)]
  splitMatIso : ∀ (i : Fin numFactors) (j : Fin (numSplit i)),
    fixedSubalgebra (splitMatAut i j) ≃ₐ[centerField i] splitCMField i j
  splitRosati : ∀ (i : Fin numFactors) (j : Fin (numSplit i)),
    splitCMField i j ≃ₐ[ℚ] splitCMField i j
  splitRosati_inv : ∀ (i : Fin numFactors) (j : Fin (numSplit i)) (x : splitCMField i j),
    splitRosati i j (splitRosati i j x) = x
  splitRealDim : (i : Fin numFactors) → Fin (numSplit i) → ℕ
  splitRealIso : ∀ (i : Fin numFactors) (j : Fin (numSplit i)),
    TensorProduct ℚ ℝ (splitCMField i j) ≃ₐ[ℝ] (Fin (splitRealDim i j) → ℂ)
  splitRosati_pos : ∀ (i : Fin numFactors) (j : Fin (numSplit i)),
    HasPositiveTraceInvolution
      (transportedRealInvolution (splitRosati i j) (splitRosati_inv i j) (splitRealIso i j))
  /-- Step 3 pairwise-orthogonal `H₀`-equivariant `ℚ`-idempotents on `LinearMap.range (projQ i 1)`
  summing to `1` whose ranges carry `E' = fixedSubfieldOfInvolution (splitRosati i j)` actions
  (PROVES `step3_mw_iso` via `step3_mw_iso_of_orth_idempotents`!). -/
  splitProjQ :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    (i : Fin numFactors) → Fin (numSplit i) →
      Module.End ℚ (LinearMap.range (decompOrbitProjQ stabSub factorSpaceQ mwDecomp i 1))
  splitProjQ_idem :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ i j, splitProjQ i j * splitProjQ i j = splitProjQ i j
  splitProjQ_orth :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ i j₁ j₂, j₁ ≠ j₂ → splitProjQ i j₁ * splitProjQ i j₂ = 0
  splitProjQ_sum :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ i, ∑ j : Fin (numSplit i), splitProjQ i j = 1
  splitProjQ_comm :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ (i : Fin numFactors) (h : centerFixInStab i) (j : Fin (numSplit i))
      (w : LinearMap.range (decompOrbitProjQ stabSub factorSpaceQ mwDecomp i 1)),
      mwRepQ ((h : stabSub i) : H) (splitProjQ i j w).1 =
        (splitProjQ i j ⟨mwRepQ ((h : stabSub i) : H) w.1, by
          rcases w.2 with ⟨u, hu⟩
          rcases mwDecomp_perm ((h : stabSub i) : H) i 1 (mwDecomp u i 1) with ⟨u', hu'⟩
          have h1 : (((h : stabSub i) : H) : H ⧸ stabSub i) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (h : stabSub i).2
          rw [h1, one_mul] at hu'
          refine ⟨mwDecomp.symm (Pi.single i (Pi.single 1 u')), ?_⟩
          rw [← hu]
          have hwu : mwRepQ ((h : stabSub i) : H)
              (decompOrbitProjQ stabSub factorSpaceQ mwDecomp i 1 u) =
              mwDecomp.symm (Pi.single i (Pi.single 1 u')) := by
            apply mwDecomp.injective; rw [LinearEquiv.apply_symm_apply]; exact hu'
          rw [hwu]; simp [decompOrbitProjQ]⟩).1
  [instModuleSplit : ∀ i j,
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    Module (fixedSubfieldOfInvolution (splitRosati i j)) (LinearMap.range (splitProjQ i j))]
  [instTowerSplit : ∀ i j,
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    IsScalarTower ℚ (fixedSubfieldOfInvolution (splitRosati i j)) (LinearMap.range (splitProjQ i j))]
  [instFinDimSplit : ∀ i j,
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    FiniteDimensional (fixedSubfieldOfInvolution (splitRosati i j)) (LinearMap.range (splitProjQ i j))]
  splitRepE :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ (i : Fin numFactors) (j : Fin (numSplit i)),
      Representation (fixedSubfieldOfInvolution (splitRosati i j)) (centerFixInStab i)
        (LinearMap.range (splitProjQ i j))
  splitRepE_compat :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ (i : Fin numFactors) (j : Fin (numSplit i)) (h : centerFixInStab i)
      (x : LinearMap.range (splitProjQ i j)),
      ((splitRepE i j h x).1).1 = mwRepQ ((h : stabSub i) : H) (x.1).1
  /-- Step 3 untwisted `(j, σ)` direct-sum splitting of the restricted local Weil module
  `(restrictEulerData (factorEuler i) (centerFixInStab i)).localV w` BEFORE twisting
  (PROVES `step3_local_blocks` & `factorLFun i (Ind_{H₀}^{H₁} ψ₀) = ∏_{j, σ} splitLFun i j σ ψ₀`
  via `localEulerFactor_indSubgroup_eq_prod` + `localEulerFactor_piLocalV_eq_prod`!). -/
  splitLocalV :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ (i : Fin numFactors) (j : Fin (numSplit i))
      (_σ : fixedSubfieldOfInvolution (splitRosati i j) →+* ℝ)
      (w : (restrictEulerData
        (orbitFactorEuler eulerH (stabSub i) (fun v => projLocal v i)
          (fun v d q u => projLocal_equiv v d i q u))
        (centerFixInStab i)).Place),
      FDRep ℂ ((restrictEulerData
        (orbitFactorEuler eulerH (stabSub i) (fun v => projLocal v i)
          (fun v d q u => projLocal_equiv v d i q u))
        (centerFixInStab i)).Decomp w)
  splitLocalIso :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ (i : Fin numFactors)
      (w : (restrictEulerData
        (orbitFactorEuler eulerH (stabSub i) (fun v => projLocal v i)
          (fun v d q u => projLocal_equiv v d i q u))
        (centerFixInStab i)).Place),
      Nonempty ((restrictEulerData
        (orbitFactorEuler eulerH (stabSub i) (fun v => projLocal v i)
          (fun v d q u => projLocal_equiv v d i q u))
        (centerFixInStab i)).localV w ≅
        piFDRep fun p : (Σ j : Fin (numSplit i), fixedSubfieldOfInvolution (splitRosati i j) →+* ℝ) =>
          splitLocalV i p.1 p.2 w)
  /-- Split-CM individual `L`-functions `L(A₀/K₀, σ, ψ, s)` attached to `splitEuler i j σ`.
  Entireness and non-zero germ at `s = 1` are **proved** from `splitLFun_completed` via
  `lFun_entire_and_nonzero_germ_of_completed`! -/
  splitLFun : (i : Fin numFactors) → (j : Fin (numSplit i)) →
    (fixedSubfieldOfInvolution (splitRosati i j) →+* ℝ) →
    ((centerFixInStab i) →* ℂˣ) → (ℂ → ℂ)
  splitLFun_completed : ∀ i j σ ψ, CompletedLFunData (splitLFun i j σ ψ)
  splitLFun_euler :
    letI : ∀ k, (stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (stabSub k)
    ∀ i j σ ψ (s : ℂ), (3 / 2 : ℝ) < s.re →
      let D_H0 := restrictEulerData
        (orbitFactorEuler eulerH (stabSub i) (fun v => projLocal v i)
          (fun v d q u => projLocal_equiv v d i q u))
        (centerFixInStab i)
      let D_split : LocalEulerData (centerFixInStab i) :=
        { Place := D_H0.Place, q := D_H0.q, hq := D_H0.hq, Decomp := D_H0.Decomp,
          inertia := D_H0.inertia, frob := D_H0.frob, toG := D_H0.toG,
          localV := fun w => splitLocalV i j σ w }
      HasProd (fun w : D_split.Place => localEulerFactor D_split w (oneDimFDRep ψ) s)
        (splitLFun i j σ ψ s)

attribute [instance] CyclicCMReductionData.instAddCommGroupFacQ CyclicCMReductionData.instModuleFacQ
  CyclicCMReductionData.instFieldM0 CyclicCMReductionData.instNFM0
  CyclicCMReductionData.instFieldM CyclicCMReductionData.instNFM CyclicCMReductionData.instAlgM
  CyclicCMReductionData.instGaloisM CyclicCMReductionData.instModuleFactorM
  CyclicCMReductionData.instTowerFactorM CyclicCMReductionData.instNeZeroSplitDeg
  CyclicCMReductionData.instFieldSplitCM CyclicCMReductionData.instNFSplitCM
  CyclicCMReductionData.instAlgSplitCM CyclicCMReductionData.instTowerSplitCM
  CyclicCMReductionData.instModuleSplit CyclicCMReductionData.instTowerSplit
  CyclicCMReductionData.instFinDimSplit

/-- Defined Step 1 orbit projectors `D.projQ i q` on `CyclicCMReductionData`. -/
noncomputable def CyclicCMReductionData.projQ {H mwSpaceQ : Type} [Group H] [Fintype H] [IsCyclic H]
    [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH) (i : Fin D.numFactors) :
    letI : (D.stabSub i).Normal := Subgroup.normal_of_isMulCommutative (D.stabSub i)
    (H ⧸ D.stabSub i) → Module.End ℚ mwSpaceQ :=
  letI : ∀ k, (D.stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (D.stabSub k)
  decompOrbitProjQ D.stabSub D.factorSpaceQ D.mwDecomp i

/-- Defined Step 1 orbit Euler data `D.factorEuler i := orbitFactorEuler ...`. -/
noncomputable def CyclicCMReductionData.factorEuler {H mwSpaceQ : Type} [Group H] [Fintype H]
    [IsCyclic H] [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH) (i : Fin D.numFactors) :
    LocalEulerData (D.stabSub i) :=
  letI : ∀ k, (D.stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (D.stabSub k)
  orbitFactorEuler eulerH (D.stabSub i) (fun v => D.projLocal v i)
    (fun v d q u => D.projLocal_equiv v d i q u)

/-- Defined Step 3 split Euler data `D.splitEuler i j σ` on the untwisted summand `splitLocalV`. -/
noncomputable def CyclicCMReductionData.splitEuler {H mwSpaceQ : Type} [Group H] [Fintype H]
    [IsCyclic H] [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH)
    (i : Fin D.numFactors) (j : Fin (D.numSplit i))
    (σ : fixedSubfieldOfInvolution (D.splitRosati i j) →+* ℝ) :
    LocalEulerData (D.centerFixInStab i) :=
  let D_H0 := restrictEulerData (D.factorEuler i) (D.centerFixInStab i)
  { Place := D_H0.Place, q := D_H0.q, hq := D_H0.hq, Decomp := D_H0.Decomp,
    inertia := D_H0.inertia, frob := D_H0.frob, toG := D_H0.toG,
    localV := fun w => D.splitLocalV i j σ w }

/-- Defined total character `L`-function `D.lFun χ s := ∏_i D.factorLFun i (χ|_{H₁}) s`
(entireness, finite order, and Euler product over `eulerH` are ALL **proved**!). -/
noncomputable def CyclicCMReductionData.lFun {H mwSpaceQ : Type} [Group H] [Fintype H] [IsCyclic H]
    [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH) (χ : H →* ℂˣ) (s : ℂ) : ℂ :=
  ∏ i : Fin D.numFactors, D.factorLFun i (oneDimFDRep (χ.comp (D.stabSub i).subtype)) s

/-- Defined totally real fixed subfield `E' = fixedSubfieldOfInvolution (D.splitRosati i j)`. -/
abbrev CyclicCMReductionData.splitField {H mwSpaceQ : Type} [Group H] [Fintype H] [IsCyclic H]
    [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH)
    (i : Fin D.numFactors) (j : Fin (D.numSplit i)) : Type :=
  fixedSubfieldOfInvolution (D.splitRosati i j)

/-- Defined complex Mordell–Weil representation `ℂ ⊗_ℚ mwSpaceQ` on `CyclicCMReductionData`. -/
noncomputable def CyclicCMReductionData.mwRep {H mwSpaceQ : Type} [Group H] [Fintype H] [IsCyclic H]
    [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (_D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH) : FDRep ℂ H :=
  ratBaseChangeFDRep mwRepQ

/-- Defined `ℚ`-representation on the `i`-th Step 1 isotypic summand `LinearMap.range (D.projQ i 1)`. -/
noncomputable def CyclicCMReductionData.factorRepQ {H mwSpaceQ : Type} [Group H] [Fintype H]
    [IsCyclic H] [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH) (i : Fin D.numFactors) :
    letI : (D.stabSub i).Normal := Subgroup.normal_of_isMulCommutative (D.stabSub i)
    Representation ℚ (D.stabSub i) (LinearMap.range (D.projQ i 1)) :=
  letI : ∀ k, (D.stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (D.stabSub k)
  idempotentRangeRepQ mwRepQ (D.stabSub i) (D.projQ i 1) (fun h w => by
    have h1 : ((h : H) : H ⧸ D.stabSub i) = 1 := (QuotientGroup.eq_one_iff (h : H)).mpr h.2
    rcases D.mwDecomp_perm (h : H) i 1 (D.mwDecomp w i 1) with ⟨u', hu'⟩
    rw [h1, one_mul] at hu'
    have hwu : mwRepQ (h : H) (D.projQ i 1 w) =
        D.mwDecomp.symm (Pi.single i (Pi.single 1 u')) := by
      apply D.mwDecomp.injective; rw [LinearEquiv.apply_symm_apply]; exact hu'
    have hrhs : D.projQ i 1 (mwRepQ (h : H) w) =
        D.mwDecomp.symm (Pi.single i (Pi.single 1 u')) := by
      -- Only `(i, 1)` contributes to `(i, 1)` under `h ∈ stabSub i`:
      have hdecomp : w = ∑ k : Fin D.numFactors,
          ∑ q : H ⧸ D.stabSub k, D.mwDecomp.symm (Pi.single k (Pi.single q (D.mwDecomp w k q))) := by
        apply D.mwDecomp.injective
        rw [map_sum]
        ext k q
        simp only [Finset.sum_apply, map_sum, LinearEquiv.apply_symm_apply]
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single q]
          · simp
          · intro q' _ hq'; simp [hq']
          · intro hmem; exact absurd (Finset.mem_univ q) hmem
        · intro k' _ hk'; simp [hk']
        · intro hmem; exact absurd (Finset.mem_univ k) hmem
      have hact : D.mwDecomp (mwRepQ (h : H) w) i 1 = u' := by
        conv_lhs => rw [hdecomp]
        rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
        rw [Finset.sum_eq_single i]
        · rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
          rw [Finset.sum_eq_single (1 : H ⧸ D.stabSub i)]
          · rw [hu']; simp
          · intro q' _ hq'
            rcases D.mwDecomp_perm (h : H) i q' (D.mwDecomp w i q') with ⟨v', hv'⟩
            rw [h1, one_mul] at hv'
            rw [hv']; simp [hq']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro k' _ hk'
          rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
          exact Finset.sum_eq_zero fun q' _ => by
            rcases D.mwDecomp_perm (h : H) k' q' (D.mwDecomp w k' q') with ⟨v', hv'⟩
            rw [hv']; simp [hk']
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      change D.mwDecomp.symm (Pi.single i (Pi.single 1 (D.mwDecomp (mwRepQ (h : H) w) i 1))) = _
      rw [hact]
    rw [hwu, hrhs])

/-- Defined complex representation `factorMW i = ℂ ⊗_ℚ factorRepQ i` on `CyclicCMReductionData`. -/
noncomputable def CyclicCMReductionData.factorMW {H mwSpaceQ : Type} [Group H] [Fintype H]
    [IsCyclic H] [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH) (i : Fin D.numFactors) :
    FDRep ℂ (D.stabSub i) :=
  letI : (D.stabSub i).Normal := Subgroup.normal_of_isMulCommutative (D.stabSub i)
  ratBaseChangeFDRep (D.factorRepQ i)

/-- Defined split-CM complex representation `V_{K,σ}(A₀) = splitSpaceE i j ⊗_{E',σ} ℂ`. -/
noncomputable def CyclicCMReductionData.splitMW {H mwSpaceQ : Type} [Group H] [Fintype H]
    [IsCyclic H] [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH)
    (i : Fin D.numFactors) (j : Fin (D.numSplit i))
    (σ : D.splitField i j →+* ℝ) : FDRep ℂ (D.centerFixInStab i) :=
  baseChangeFDRep (Complex.ofRealHom.comp σ) (D.splitRepE i j)

/-- Conditional assembly system for **Theorem 1.1** (`thm:main-cm`): potentially CM abelian
variety data over an arbitrary number field `F` and arbitrary finite Galois extension `P/F`.

`cyclicRed` acts directly on `mwRepKQ.comp H.subtype` and `restrictEulerData eulerK H`
(eliminating `cyclicRed_mw` and `cyclicRed_local_blocks`!), and non-zero germs at `s = 1` are
**proved** from `lFunK_completed` (`CompletedLFunData`). -/
structure PotentiallyCMSystem (F P : Type)
    [Field F] [NumberField F] [Field P] [NumberField P] [Algebra F P] [IsGalois F P] where
  K : Type
  [instFieldK : Field K]
  [instNFK : NumberField K]
  [instAlgFK : Algebra F K]
  [instAlgPK : Algebra P K]
  [instScalar : IsScalarTower F P K]
  [instGaloisFK : IsGalois F K]
  mwSpaceKQ : Type
  [instAddCommGroupKQ : AddCommGroup mwSpaceKQ]
  [instModuleKQ : Module ℚ mwSpaceKQ]
  [instFinDimKQ : FiniteDimensional ℚ mwSpaceKQ]
  mwRepKQ : Representation ℚ (K ≃ₐ[F] K) mwSpaceKQ
  eulerK : LocalEulerData (K ≃ₐ[F] K)
  lFunK : FDRep ℂ (K ≃ₐ[F] K) → (ℂ → ℂ)
  /-- **Section 3 / Cited Completed-to-Uncompleted `L`-function (Block 3 PROVED):**
  PROVES entireness (`AnalyticOnNhd ℂ (lFunK ρ) Set.univ`) and non-zero germ (`analyticOrderAt ≠ ⊤`)
  via `lFun_entire_and_nonzero_germ_of_completed` without assuming raw `*_analytic` or `*_absConv`! -/
  lFunK_completed : ∀ ρ, CompletedLFunData (lFunK ρ)
  lFunK_euler : HasEulerProduct eulerK lFunK
  /-- **Theorem 2.4 cyclic reduction data** directly on `mwRepKQ.comp H.subtype` and
  `restrictEulerData eulerK H` (NO `cyclicRed_mw`, NO `cyclicRed_local_blocks`!). -/
  cyclicRed : (H : Subgroup (K ≃ₐ[F] K)) → [Fintype H] → [IsCyclic H] →
    CyclicCMReductionData H mwSpaceKQ (mwRepKQ.comp H.subtype) (restrictEulerData eulerK H)
  /-- **Section 3 input (Proposition 3.6, Case B — Block 4 100% PROVED from converse-proof closure):**
  Supplies the trivial-subgroup (`H = ⊥`) per-split-factor `RMUpperBoundClosureData` at the actual
  marking-field degree `g = Module.finrank ℚ (splitField i j)` (PROVES `upper_bound_K` in Lean via
  `rm_upper_bound_of_closure_data` + `cm_upper_bound_K_of_split_bounds`!). -/
  split_cm_upper_samples :
    ∀ (i : Fin (cyclicRed (⊥ : Subgroup (K ≃ₐ[F] K))).numFactors)
      (j : Fin ((cyclicRed (⊥ : Subgroup (K ≃ₐ[F] K))).numSplit i))
      (σ : (cyclicRed (⊥ : Subgroup (K ≃ₐ[F] K))).splitField i j →+* ℝ),
      let _ : ∀ k, ((cyclicRed (⊥ : Subgroup (K ≃ₐ[F] K))).stabSub k).Normal :=
        fun _ => Subgroup.normal_of_isMulCommutative _
      RMUpperBoundClosureData σ
        (Module.finrank ℚ ((cyclicRed (⊥ : Subgroup (K ≃ₐ[F] K))).splitField i j))
        (Module.finrank ((cyclicRed (⊥ : Subgroup (K ≃ₐ[F] K))).splitField i j)
          (LinearMap.range ((cyclicRed (⊥ : Subgroup (K ≃ₐ[F] K))).splitProjQ i j)))
        (analyticOrderNatAt ((cyclicRed (⊥ : Subgroup (K ≃ₐ[F] K))).splitLFun i j σ 1) 1)
  /-- **Section 6 input (Proposition 6.4, Case B — PROVED from separated outside inputs):**
  Supplies `Inputs.Prop64SeparatedInputs` (chaining `Step4eA`, `Step4eB`, `Step4eC`, `Step2c2`,
  `Step1c3`, and `Step3b1` directly into `Prop64LowerBoundData` and `r ≤ homMultiplicity` in Lean!). -/
  split_cm_prop64 : ∀ (H : Subgroup (K ≃ₐ[F] K)) [Fintype H] [IsCyclic H]
    (i : Fin (cyclicRed H).numFactors) (j : Fin ((cyclicRed H).numSplit i))
    (σ : (cyclicRed H).splitField i j →+* ℝ)
    (ψ : ((cyclicRed H).centerFixInStab i) →* ℂˣ),
    Inputs.Prop64SeparatedInputs ((cyclicRed H).splitRepE i j) σ ψ
      (analyticOrderNatAt ((cyclicRed H).splitLFun i j σ ψ) 1)

attribute [instance] PotentiallyCMSystem.instFieldK PotentiallyCMSystem.instNFK
  PotentiallyCMSystem.instAlgFK PotentiallyCMSystem.instAlgPK
  PotentiallyCMSystem.instScalar PotentiallyCMSystem.instGaloisFK
  PotentiallyCMSystem.instAddCommGroupKQ PotentiallyCMSystem.instModuleKQ
  PotentiallyCMSystem.instFinDimKQ

/-- Defined enlarged complex Mordell–Weil representation `A(K) ⊗_ℤ ℂ = ℂ ⊗_ℚ mwSpaceKQ`. -/
noncomputable def PotentiallyCMSystem.mwRepK {F P : Type}
    [Field F] [NumberField F] [Field P] [NumberField P] [Algebra F P] [IsGalois F P]
    (S : PotentiallyCMSystem F P) : FDRep ℂ (S.K ≃ₐ[F] S.K) :=
  ratBaseChangeFDRep S.mwRepKQ

/-- Defined `Gal(P/F)`-representation `A(P) ⊗ ℂ = (A(K) ⊗ ℂ)^{Gal(K/P)}` on `PotentiallyCMSystem`. -/
noncomputable def PotentiallyCMSystem.mwRep {F P : Type}
    [Field F] [NumberField F] [Field P] [NumberField P] [Algebra F P] [IsGalois F P]
    (S : PotentiallyCMSystem F P) : FDRep ℂ (P ≃ₐ[F] P) :=
  invariantsFDRep (AlgEquiv.restrictNormalHom P) (AlgEquiv.restrictNormalHom_surjective S.K) S.mwRepK

/-- Defined twisted `L`-function `L(A/F, ρ, s) = L(A/F, inf ρ, s)` on `PotentiallyCMSystem`. -/
noncomputable def PotentiallyCMSystem.lFun {F P : Type}
    [Field F] [NumberField F] [Field P] [NumberField P] [Algebra F P] [IsGalois F P]
    (S : PotentiallyCMSystem F P) (ρ : FDRep ℂ (P ≃ₐ[F] P)) : ℂ → ℂ :=
  S.lFunK (resFDRep (AlgEquiv.restrictNormalHom P) ρ)

/-- Defined base `L`-function `L(A/K, s) = L(A/F, Ind_⊥^{G_K} 1, s)`. -/
noncomputable def PotentiallyCMSystem.lFunBaseK {F P : Type}
    [Field F] [NumberField F] [Field P] [NumberField P] [Algebra F P] [IsGalois F P]
    (S : PotentiallyCMSystem F P) : ℂ → ℂ :=
  S.lFunK (indSubgroupFDRep (⊥ : Subgroup (S.K ≃ₐ[F] S.K)) (trivialFDRep _))

/-- Conditional assembly system for **Theorem 1.2** (`thm:main-rm`): abelian variety data over a
totally real or CM number field `F` with `F`-rational self-adjoint real multiplication by a totally
real field `E` of degree `g = dim A`, over a finite Galois extension `P/F` abelian over an
intermediate totally real or CM field `R/F` Galois over `F`.

Takes ONE finite-dimensional `E`-vector space `mwSpaceK` with an `E`-linear `Gal(K/F)`-action
`mwRepE`, defining `V_{K,σ} = mwSpaceK ⊗_{E,σ} ℂ`, `V_{P,σ} = V_{K,σ}^{Gal(K/P)}`,
`V_P = ⨁_σ V_{P,σ}`, `baseEDim = dim_E W^{Gal(K/F)}`, and `interEDim Y = dim_E W^{Gal(K/Y)}`.
Embedding independence of `baseEDim` and `interEDim`, `centralizerEmbed` (derived from
`centralizerHodgeAct`), `localCentralizerAct` `σ`-eigencharacter compatibility, non-zero germs at
`s = 1` (from `lFunSigmaK_prop31`), global iso-invariance and direct-sum multiplicativity,
cyclic factorization Eq. (2.2), the entire `C = E ∨ C = M` dichotomy and CM-twist descent, and
Proposition 6.4 `homMultiplicity` lower bounds are ALL **proved** in Lean! -/
structure SelfAdjointRMSystem (F R P E : Type)
    [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P]
    [NumberField.IsTotallyReal E] where
  base_tr_or_cm : IsTotallyRealOrCM F
  inter_tr_or_cm : IsTotallyRealOrCM R
  top_abelian : IsMulCommutative (P ≃ₐ[R] P)
  K : Type
  [instFieldK : Field K]
  [instNFK : NumberField K]
  [instAlgFK : Algebra F K]
  [instAlgPK : Algebra P K]
  [instScalar : IsScalarTower F P K]
  [instGaloisFK : IsGalois F K]
  mwSpaceK : Type
  [instAddCommGroupMW : AddCommGroup mwSpaceK]
  [instModuleQMW : Module ℚ mwSpaceK]
  [instModuleEMW : Module E mwSpaceK]
  [instTowerQEMW : IsScalarTower ℚ E mwSpaceK]
  [instFinDimEMW : FiniteDimensional E mwSpaceK]
  mwRepE : Representation E (K ≃ₐ[F] K) mwSpaceK
  eulerSigmaK : (E →+* ℝ) → LocalEulerData (K ≃ₐ[F] K)
  lFunSigmaK : (E →+* ℝ) → FDRep ℂ (K ≃ₐ[F] K) → (ℂ → ℂ)
  /-- **Section 3 input (Proposition 3.1 & Lemma 3.2(i) — Block 3 100% PROVED):**
  PROVES the Galois compositum tower (`prop_rm_completion_galois_tower`), explicit `ℤ`-exponent
  virtual-product assembly (`Λ_M = ∏_α Λ_α^{n_α}`), entireness (`AnalyticOnNhd ℂ (lFunSigmaK σ ρ) Set.univ`),
  global order `≤ 1` via Mathlib's `PhragmenLindelof.vertical_strip`, and non-zero germ
  (`analyticOrderAt ≠ ⊤`) via `Complex.Gammaℂ` without assuming analyticity or non-zero germ! -/
  lFunSigmaK_prop31 : ∀ σ ρ, Prop31CompletedLFunData F R (lFunSigmaK σ ρ)
  lFunSigmaK_euler : ∀ σ : E →+* ℝ, HasEulerProduct (eulerSigmaK σ) (lFunSigmaK σ)
  /-- **Section 3 input (Proposition 3.6 — Block 4 100% PROVED from converse-proof closure):**
  Replaces raw `upper_bound_sigmaK` with `RMUpperBoundClosureData` at actual degree
  `g = Module.finrank ℚ E` (`E_hi_s = o(1)` + load-bearing Section 3.4–3.5 local nefness, midpoint,
  and `f_w`-cycle stability bounds + explicit `g = 1` branch; PROVES
  `finrank E mwSpaceK ≤ analyticOrderNatAt ... 1` via `rm_upper_bound_of_closure_data`!). -/
  upper_bound_sigmaK_samples : ∀ σ : E →+* ℝ,
    RMUpperBoundClosureData σ (Module.finrank ℚ E) (Module.finrank E mwSpaceK)
      (analyticOrderNatAt
        (lFunSigmaK σ (indSubgroupFDRep (⊥ : Subgroup (K ≃ₐ[F] K)) (trivialFDRep _))) 1)
  /-- **Unified Geometric Centralizer `E`-Algebra `C` with Faithful Real Hodge Action**
  (PROVES `centralizerEmbed`, injectivity, and `E`-compatibility via
  `centralizerEmbed_of_realHodgeAction_C`, and enforces `σ`-eigencharacter on `E` in
  `localCentralizerAct`!). -/
  centralizer : Type
  [instRingC : Ring centralizer]
  [instAlgQC : Algebra ℚ centralizer]
  [instAlgEC : Algebra E centralizer]
  [instTowerQEC : IsScalarTower ℚ E centralizer]
  [instFinDimQC : FiniteDimensional ℚ centralizer]
  [instModuleCMW : Module centralizer mwSpaceK]
  [instTowerECMW : IsScalarTower E centralizer mwSpaceK]
  centralizerHodgeAct : TensorProduct ℚ ℝ centralizer →ₐ[ℝ] Module.End ℝ ((E →+* ℝ) → ℂ)
  centralizerHodgeAct_inj : Function.Injective centralizerHodgeAct
  centralizerHodgeAct_C : ∀ (z : TensorProduct ℚ ℝ centralizer) (c : ℂ) (v : (E →+* ℝ) → ℂ)
    (σ : E →+* ℝ), centralizerHodgeAct z (fun τ => c * v τ) σ = c * centralizerHodgeAct z v σ
  centralizerHodgeAct_E : ∀ (e : E) (v : (E →+* ℝ) → ℂ) (σ : E →+* ℝ),
    centralizerHodgeAct (1 ⊗ₜ[ℚ] algebraMap E centralizer e) v σ = (σ e : ℂ) * v σ
  centralizerAct : (K ≃ₐ[F] K) →* (centralizer ≃ₐ[E] centralizer)
  mwRepE_centralizer_semilinear : ∀ (g : K ≃ₐ[F] K) (x : centralizer) (w : mwSpaceK),
    mwRepE g (x • w) = (centralizerAct g x) • (mwRepE g w)
  localCentralizerAct : ∀ (σ : E →+* ℝ) (v : (eulerSigmaK σ).Place),
    ∃ actC : centralizer →+* Module.End ℂ ((eulerSigmaK σ).localV v),
      (∀ (e : E), actC (algebraMap E centralizer e) = (σ e : ℂ) • LinearMap.id) ∧
      (∀ (d : (eulerSigmaK σ).Decomp v) (x : centralizer) (u : (eulerSigmaK σ).localV v),
        ((eulerSigmaK σ).localV v).ρ d (actC x u) =
          actC (centralizerAct ((eulerSigmaK σ).toG v d) x) (((eulerSigmaK σ).localV v).ρ d u))
  /-- **Section 6 input (Proposition 6.4 — PROVED from separated outside inputs):**
  Supplies `Inputs.Prop64SeparatedInputs` (chaining `Step4eA`, `Step4eB`, `Step4eC`, `Step2c2`,
  `Step1c3`, and `Step3b1` directly into `Prop64LowerBoundData` and `r ≤ homMultiplicity`!). -/
  prop64_on_centralizer_ker : ∀ (H : Subgroup (K ≃ₐ[F] K)) [IsCyclic H] (σ : E →+* ℝ),
    let H₀ : Subgroup H := (centralizerAct.comp H.subtype).ker
    let _ : Fintype H := Fintype.ofFinite H
    ∀ (ψ : H₀ →* ℂˣ),
      Inputs.Prop64SeparatedInputs (mwRepE.comp (H.subtype.comp H₀.subtype)) σ ψ
        (analyticOrderNatAt
          (lFunSigmaK σ (indSubgroupFDRep H (indSubgroupFDRep H₀ (oneDimFDRep ψ)))) 1)

attribute [instance] SelfAdjointRMSystem.instFieldK SelfAdjointRMSystem.instNFK
  SelfAdjointRMSystem.instAlgFK SelfAdjointRMSystem.instAlgPK
  SelfAdjointRMSystem.instScalar SelfAdjointRMSystem.instGaloisFK
  SelfAdjointRMSystem.instAddCommGroupMW SelfAdjointRMSystem.instModuleQMW
  SelfAdjointRMSystem.instModuleEMW SelfAdjointRMSystem.instTowerQEMW
  SelfAdjointRMSystem.instFinDimEMW SelfAdjointRMSystem.instRingC
  SelfAdjointRMSystem.instAlgQC SelfAdjointRMSystem.instAlgEC
  SelfAdjointRMSystem.instTowerQEC SelfAdjointRMSystem.instFinDimQC
  SelfAdjointRMSystem.instModuleCMW SelfAdjointRMSystem.instTowerECMW

/-- Defined enlarged `σ`-isotypic Mordell–Weil representation `V_{K,σ} = mwSpaceK ⊗_{E,σ} ℂ`. -/
noncomputable def SelfAdjointRMSystem.mwRepSigmaK {F R P E : Type}
    [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (σ : E →+* ℝ) : FDRep ℂ (S.K ≃ₐ[F] S.K) :=
  baseChangeFDRep (Complex.ofRealHom.comp σ) S.mwRepE

/-- Defined `σ`-isotypic Mordell–Weil representation `V_{P,σ} = V_{K,σ}^{Gal(K/P)}`. -/
noncomputable def SelfAdjointRMSystem.mwRepSigma {F R P E : Type}
    [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (σ : E →+* ℝ) : FDRep ℂ (P ≃ₐ[F] P) :=
  invariantsFDRep (AlgEquiv.restrictNormalHom P) (AlgEquiv.restrictNormalHom_surjective S.K)
    (S.mwRepSigmaK σ)

/-- Defined total Mordell–Weil representation `V_P = ⨁_{σ : E ↪ ℝ} V_{P,σ}`. -/
noncomputable def SelfAdjointRMSystem.mwRep {F R P E : Type}
    [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) : FDRep ℂ (P ≃ₐ[F] P) :=
  piFDRep S.mwRepSigma

/-- Defined common `E`-dimension `dim_E (A(F) ⊗_ℤ ℚ)` = `dim_E mwSpaceK^{Gal(K/F)}`. -/
noncomputable def SelfAdjointRMSystem.baseEDim {F R P E : Type}
    [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) : ℕ :=
  Module.finrank E (Representation.invariants S.mwRepE)

/-- Defined common `E`-dimension `dim_E (A(Y) ⊗_ℤ ℚ)` over every intermediate field `Y` of `P/F`. -/
noncomputable def SelfAdjointRMSystem.interEDim {F R P E : Type}
    [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (Y : IntermediateField F P) : ℕ :=
  Module.finrank E
    (Representation.invariants
      (S.mwRepE.comp (Y.fixingSubgroup.comap (AlgEquiv.restrictNormalHom P)).subtype))

/-- Defined individual `σ`-factor twisted `L`-function `L(A/F, σ, ρ, s)` over `Gal(P/F)`. -/
noncomputable def SelfAdjointRMSystem.lFunSigma {F R P E : Type}
    [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (σ : E →+* ℝ) (ρ : FDRep ℂ (P ≃ₐ[F] P)) : ℂ → ℂ :=
  S.lFunSigmaK σ (resFDRep (AlgEquiv.restrictNormalHom P) ρ)

/-- Total twisted `L`-function `L(A/F, ρ, s) = ∏_{σ : E ↪ ℝ} L(A/F, σ, ρ, s)` in Theorem 1.2. -/
noncomputable def SelfAdjointRMSystem.lFun {F R P E : Type}
    [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (ρ : FDRep ℂ (P ≃ₐ[F] P)) (s : ℂ) : ℂ :=
  ∏ σ : E →+* ℝ, S.lFunSigma σ ρ s

/-- Individual `σ`-factor twisted `L`-function over an arbitrary intermediate field `Y` of `P/F`. -/
noncomputable def SelfAdjointRMSystem.lFunSigmaY {F R P E : Type}
    [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (Y : IntermediateField F P)
    (σ : E →+* ℝ) (τ : FDRep ℂ Y.fixingSubgroup) : ℂ → ℂ :=
  S.lFunSigma σ (indSubgroupFDRep Y.fixingSubgroup τ)

/-- Total twisted `L`-function over an arbitrary intermediate field `Y` of `P/F`. -/
noncomputable def SelfAdjointRMSystem.lFunY {F R P E : Type}
    [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (Y : IntermediateField F P)
    (τ : FDRep ℂ Y.fixingSubgroup) (s : ℂ) : ℂ :=
  ∏ σ : E →+* ℝ, S.lFunSigmaY Y σ τ s

/-- An abelian variety `F`-isogenous to a finite product of potentially CM abelian varieties and
self-adjoint RM abelian varieties over `F` (final assertion of Theorem 1.2 / Theorem 2.6(ii)).

Takes a `ℚ`-linear `Gal(P/F)`-equivariant rational isogeny on points (`ratIsogeny`, passed through
complexification, finite products, `Gal(K/P)`-descent, and `rm_ratMW_iso_mwRep`) and an untwisted
same-place direct-sum Weil-module splitting BEFORE twisting (`localSamePlaceIso`), defining
`Q.lFun` directly as the factor product and PROVING `AnalyticOnNhd`, finite order, and
`HasEulerProduct Q.eulerProd Q.lFun`! -/
structure IsogenousProductSystem (F R P : Type)
    [Field F] [NumberField F] [Field R] [NumberField R] [Field P] [NumberField P]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] where
  numCM : ℕ
  cmFactors : Fin numCM → PotentiallyCMSystem F P
  numRM : ℕ
  rmField : Fin numRM → Type
  [instFieldRM : ∀ j, Field (rmField j)]
  [instNFRM : ∀ j, NumberField (rmField j)]
  [instTRRM : ∀ j, NumberField.IsTotallyReal (rmField j)]
  rmFactors : ∀ j : Fin numRM, SelfAdjointRMSystem F R P (rmField j)
  /-- Rational Mordell–Weil representation `A(P) ⊗_ℤ ℚ` and `Gal(P/F)`-equivariant `ℚ`-linear
  rational isogeny to the product of factor `Gal(K/P)`-invariants! -/
  mwSpaceQ : Type
  [instAddCommGroupProdQ : AddCommGroup mwSpaceQ]
  [instModuleProdQ : Module ℚ mwSpaceQ]
  [instFinDimProdQ : FiniteDimensional ℚ mwSpaceQ]
  mwRepQ : Representation ℚ (P ≃ₐ[F] P) mwSpaceQ
  ratIsogeny :
    mwSpaceQ ≃ₗ[ℚ]
      ((∀ i : Fin numCM, Representation.invariants
          ((cmFactors i).mwRepKQ.comp
            (AlgEquiv.restrictNormalHom (F := F) (K₁ := (cmFactors i).K) P).ker.subtype)) ×
       (∀ j : Fin numRM, Representation.invariants
          ((restrictScalarsRepQ (rmFactors j).mwRepE).comp
            (AlgEquiv.restrictNormalHom (F := F) (K₁ := (rmFactors j).K) P).ker.subtype)))
  ratIsogeny_equiv : ∀ (g : P ≃ₐ[F] P) (w : mwSpaceQ),
    ratIsogeny (mwRepQ g w) =
      (fun i => ratInvariantsRep (AlgEquiv.restrictNormalHom (F := F) (K₁ := (cmFactors i).K) P)
          (AlgEquiv.restrictNormalHom_surjective (cmFactors i).K) (cmFactors i).mwRepKQ g
          ((ratIsogeny w).1 i),
       fun j => ratInvariantsRep (AlgEquiv.restrictNormalHom (F := F) (K₁ := (rmFactors j).K) P)
          (AlgEquiv.restrictNormalHom_surjective (rmFactors j).K)
          (restrictScalarsRepQ (rmFactors j).mwRepE) g ((ratIsogeny w).2 j))
  /-- Dual local Euler-product data of the product, with untwisted same-place direct-sum
  Weil-module splitting BEFORE twisting (proves `HasEulerProduct eulerProd lFun` via
  `localEulerFactor_samePlace_inflate_eq_prod`!). -/
  eulerProd : LocalEulerData (P ≃ₐ[F] P)
  placeEquivCM : ∀ i : Fin numCM, eulerProd.Place ≃ (cmFactors i).eulerK.Place
  placeEquivRM : ∀ (j : Fin numRM) (σ : rmField j →+* ℝ),
    eulerProd.Place ≃ ((rmFactors j).eulerSigmaK σ).Place
  localQ_cm : ∀ i v, (cmFactors i).eulerK.q (placeEquivCM i v) = eulerProd.q v
  localQ_rm : ∀ j σ v, ((rmFactors j).eulerSigmaK σ).q (placeEquivRM j σ v) = eulerProd.q v
  localDecomp_cm : ∀ i v, eulerProd.Decomp v ≃* (cmFactors i).eulerK.Decomp (placeEquivCM i v)
  localDecomp_rm : ∀ j σ v,
    eulerProd.Decomp v ≃* ((rmFactors j).eulerSigmaK σ).Decomp (placeEquivRM j σ v)
  localInertia_cm : ∀ i v d,
    localDecomp_cm i v d ∈ (cmFactors i).eulerK.inertia (placeEquivCM i v) ↔ d ∈ eulerProd.inertia v
  localInertia_rm : ∀ j σ v d,
    localDecomp_rm j σ v d ∈ ((rmFactors j).eulerSigmaK σ).inertia (placeEquivRM j σ v) ↔
      d ∈ eulerProd.inertia v
  localFrob_cm : ∀ i v,
    localDecomp_cm i v (eulerProd.frob v) = (cmFactors i).eulerK.frob (placeEquivCM i v)
  localFrob_rm : ∀ j σ v,
    localDecomp_rm j σ v (eulerProd.frob v) = ((rmFactors j).eulerSigmaK σ).frob (placeEquivRM j σ v)
  localToG_cm : ∀ i v d,
    AlgEquiv.restrictNormalHom P ((cmFactors i).eulerK.toG (placeEquivCM i v) (localDecomp_cm i v d)) =
      eulerProd.toG v d
  localToG_rm : ∀ j σ v d,
    AlgEquiv.restrictNormalHom P
      (((rmFactors j).eulerSigmaK σ).toG (placeEquivRM j σ v) (localDecomp_rm j σ v d)) =
      eulerProd.toG v d
  localSamePlaceIso : ∀ v : eulerProd.Place,
    Nonempty (eulerProd.localV v ≅
      piFDRep fun x : Fin numCM ⊕ (Σ j : Fin numRM, rmField j →+* ℝ) =>
        match x with
        | Sum.inl i =>
            resFDRep (localDecomp_cm i v).toMonoidHom ((cmFactors i).eulerK.localV (placeEquivCM i v))
        | Sum.inr p =>
            resFDRep (localDecomp_rm p.1 p.2 v).toMonoidHom
              (((rmFactors p.1).eulerSigmaK p.2).localV (placeEquivRM p.1 p.2 v)))

attribute [instance] IsogenousProductSystem.instFieldRM IsogenousProductSystem.instNFRM
  IsogenousProductSystem.instTRRM IsogenousProductSystem.instAddCommGroupProdQ
  IsogenousProductSystem.instModuleProdQ IsogenousProductSystem.instFinDimProdQ

/-- Defined complex Mordell–Weil representation `ℂ ⊗_ℚ mwSpaceQ` of `IsogenousProductSystem`. -/
noncomputable def IsogenousProductSystem.mwRep {F R P : Type}
    [Field F] [NumberField F] [Field R] [NumberField R] [Field P] [NumberField P]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P]
    (Q : IsogenousProductSystem F R P) : FDRep ℂ (P ≃ₐ[F] P) :=
  ratBaseChangeFDRep Q.mwRepQ

/-- Defined product twisted `L`-function `Q.lFun ρ s := (∏_i cm.lFun ρ s) * (∏_j rm.lFun ρ s)`
(entireness, finite order, and `HasEulerProduct Q.eulerProd Q.lFun` are ALL **proved**!). -/
noncomputable def IsogenousProductSystem.lFun {F R P : Type}
    [Field F] [NumberField F] [Field R] [NumberField R] [Field P] [NumberField P]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P]
    (Q : IsogenousProductSystem F R P) (ρ : FDRep ℂ (P ≃ₐ[F] P)) (s : ℂ) : ℂ :=
  (∏ i : Fin Q.numCM, (Q.cmFactors i).lFun ρ s) *
  (∏ j : Fin Q.numRM, (Q.rmFactors j).lFun ρ s)

end BSDArtinCMRM
