-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.PaperInterfaces
public import BSDArtinCMRM.Defs.BlockEnergyDefs
public import BSDArtinCMRM.Defs.CalibrationDefs
public import BSDArtinCMRM.Defs.SubgroupEulerDefs
public import BSDArtinCMRM.Defs.Blocks345Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Quaternion
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import BSDArtinCMRM.Proofs.AlgebraicReductionsA
import BSDArtinCMRM.Proofs.AlgebraicReductionsB
import BSDArtinCMRM.Proofs.AnalyticCore
import BSDArtinCMRM.Proofs.DirectionsDescent
import BSDArtinCMRM.Proofs.RepTheoryCore
import BSDArtinCMRM.Proofs.BaseChangeInvariants
import BSDArtinCMRM.Proofs.CyclicDescentScaling
import BSDArtinCMRM.Proofs.EulerProductAnalytic
import BSDArtinCMRM.Proofs.AssemblyReductions
import BSDArtinCMRM.Proofs.Prop64EKernel
import BSDArtinCMRM.Proofs.AnalyticBridge
import BSDArtinCMRM.Proofs.AnalyticBridgeExtra
import BSDArtinCMRM.Proofs.Step3CMField
import BSDArtinCMRM.Proofs.LocalArtinInduction
import BSDArtinCMRM.Proofs.MackeyInertiaBlocks
import BSDArtinCMRM.Proofs.RMDichotomyWiring
import BSDArtinCMRM.Proofs.PlacewiseBracket
import BSDArtinCMRM.Proofs.RealBlockEnergyA
import BSDArtinCMRM.Proofs.RealBlockEnergyB
import BSDArtinCMRM.Proofs.RealBlockEnergyC
import BSDArtinCMRM.Proofs.SectionSubstepWrappers
import BSDArtinCMRM.Proofs.Block1InterfaceWiring
import BSDArtinCMRM.Proofs.VirtualQuotientAndStrip
import BSDArtinCMRM.Proofs.UpperBoundWiring
import BSDArtinCMRM.Proofs.FourIntervalGainAverage
import BSDArtinCMRM.Proofs.Block4FullClosure
import BSDArtinCMRM.Proofs.EquivarianceAndIntegratedProp64
import BSDArtinCMRM.Proofs.Block5Sec45AlgebraSteps
import BSDArtinCMRM.Proofs.Block5List2FinalSteps
import BSDArtinCMRM.Proofs.Block5List2AlgebraExtras
import BSDArtinCMRM.Proofs.Block5Sec45DeepDeductions
import BSDArtinCMRM.Proofs.Block5FullClosure
import BSDArtinCMRM.Proofs.BrauerAssembly
import BSDArtinCMRM.Proofs.BrauerAssemblyMain
import BSDArtinCMRM.Proofs.MainTheorems
import BSDArtinCMRM.Inputs.Assembly

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators ComplexConjugate Matrix Classical

/-! ### Section 1 — Headline Main Theorems (Theorem 1.1(a)–(b) and Theorem 1.2(a)–(e))

Conditional on the structured assembly interfaces `PotentiallyCMSystem`, `SelfAdjointRMSystem`,
and `IsogenousProductSystem` (which make explicit the Section 3/6 analytic-geometric inputs and
Lemma 2.1/2.2 properties absent from pinned Mathlib `56a00585`). Zero custom axioms. -/

/-- **Theorem 1.1(a)** (`thm:main-cm`, equivariant Artin rank formula for potentially CM abelian
varieties over arbitrary number fields): Given `S : PotentiallyCMSystem F P` over an arbitrary
number field `F` and arbitrary finite Galois extension `P/F`, for every finite-dimensional complex
representation `ρ` of `G = Gal(P/F)` (including reducibles), `S.lFun ρ` continues analytically to
all of `ℂ` with finite vanishing order equal to `dim_ℂ Hom_G(ρ, S.mwRep)`. -/
theorem main_cm_equivariant_artin_rank
    {F P : Type} [Field F] [NumberField F] [Field P] [NumberField P]
    [Algebra F P] [IsGalois F P]
    (S : PotentiallyCMSystem F P) (ρ : FDRep ℂ (P ≃ₐ[F] P)) :
    AnalyticVanishingOrder (S.lFun ρ) (homMultiplicity ρ S.mwRep) :=
  main_cm_equivariant_artin_rank_proof S ρ

/-- **Theorem 1.1(b)** (`thm:main-cm`, BSD rank specialization): For the same `S.lFun` and
`S.mwRep` as Theorem 1.1(a), the trivial representation gives analytic continuation on `ℂ` and
vanishing order equal to `dim_ℂ (S.mwRep)^G`. -/
theorem main_cm_bsd_rank
    {F P : Type} [Field F] [NumberField F] [Field P] [NumberField P]
    [Algebra F P] [IsGalois F P]
    (S : PotentiallyCMSystem F P) :
    AnalyticVanishingOrder (S.lFun (trivialFDRep (P ≃ₐ[F] P)))
      (Module.finrank ℂ (Representation.invariants S.mwRep.ρ)) :=
  main_cm_bsd_rank_proof S

/-- **Theorem 1.2(a)** (`thm:main-rm`, individual real-embedding equivariant Artin rank formula):
Given `S : SelfAdjointRMSystem F R P E` (covering both `C = E` and `C = M` centralizer branches),
for every real embedding `σ : E →+* ℝ` and every complex representation `ρ` of `G = Gal(P/F)`
(including reducibles), `S.lFunSigma σ ρ` continues analytically to `ℂ` with finite vanishing
order equal to `dim_ℂ Hom_G(ρ, S.mwRepSigma σ)`. -/
theorem main_rm_embedding_equivariant_rank
    {F R P E : Type} [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (σ : E →+* ℝ) (ρ : FDRep ℂ (P ≃ₐ[F] P)) :
    AnalyticVanishingOrder (S.lFunSigma σ ρ) (homMultiplicity ρ (S.mwRepSigma σ)) :=
  main_rm_embedding_equivariant_rank_proof S σ ρ

/-- **Theorem 1.2(b)** (`thm:main-rm`, total equivariant Artin rank formula): For the same
`S : SelfAdjointRMSystem F R P E`, `S.lFun ρ = ∏_σ S.lFunSigma σ ρ` continues analytically to `ℂ`
with finite vanishing order equal to `dim_ℂ Hom_G(ρ, S.mwRep)`. -/
theorem main_rm_total_equivariant_rank
    {F R P E : Type} [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (ρ : FDRep ℂ (P ≃ₐ[F] P)) :
    AnalyticVanishingOrder (S.lFun ρ) (homMultiplicity ρ S.mwRep) :=
  main_rm_total_equivariant_rank_proof S ρ

/-- **Theorem 1.2(c)** (`thm:main-rm`, embedding independence of `dim_E` and BSD rank equality):
For the same `S : SelfAdjointRMSystem F R P E`, every real embedding `σ : E →+* ℝ` has the common
vanishing order `S.baseEDim` at the trivial representation, and the total untwisted function has
vanishing order `dim_ℂ (S.mwRep)^G`. -/
theorem main_rm_bsd_rank_and_embedding_independence
    {F R P E : Type} [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) :
    (∀ σ : E →+* ℝ,
      AnalyticVanishingOrder (S.lFunSigma σ (trivialFDRep (P ≃ₐ[F] P))) S.baseEDim) ∧
    (∀ σ₁ σ₂ : E →+* ℝ,
      analyticOrderAt (S.lFunSigma σ₁ (trivialFDRep (P ≃ₐ[F] P))) 1 =
        analyticOrderAt (S.lFunSigma σ₂ (trivialFDRep (P ≃ₐ[F] P))) 1) ∧
    AnalyticVanishingOrder (S.lFun (trivialFDRep (P ≃ₐ[F] P)))
      (Module.finrank ℂ (Representation.invariants S.mwRep.ρ)) :=
  main_rm_bsd_rank_and_embedding_independence_proof S

/-- **Theorem 1.2(d)** (`thm:main-rm`, arbitrary intermediate fields `Y` of `P/F`): For every
intermediate field `Y` of `P/F` (no normality or signature restriction on `Y`), every complex
representation `τ` of `Y.fixingSubgroup`, and every `σ : E →+* ℝ`, the individual `σ`-factor,
total equivariant, common `E`-dimension, and BSD rank equalities hold over `Y`. -/
theorem main_rm_intermediate_field_equivariant_rank
    {F R P E : Type} [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (Y : IntermediateField F P)
    (τ : FDRep ℂ Y.fixingSubgroup) :
    (∀ σ : E →+* ℝ,
      AnalyticVanishingOrder (S.lFunSigmaY Y σ τ)
        (homMultiplicity τ (resFDRep Y.fixingSubgroup.subtype (S.mwRepSigma σ)))) ∧
    AnalyticVanishingOrder (S.lFunY Y τ)
      (homMultiplicity τ (resFDRep Y.fixingSubgroup.subtype S.mwRep)) ∧
    (∀ σ : E →+* ℝ,
      AnalyticVanishingOrder (S.lFunSigmaY Y σ (trivialFDRep Y.fixingSubgroup))
        (S.interEDim Y)) ∧
    AnalyticVanishingOrder (S.lFunY Y (trivialFDRep Y.fixingSubgroup))
      (Module.finrank ℂ (Representation.invariants
        (resFDRep Y.fixingSubgroup.subtype S.mwRep).ρ)) :=
  main_rm_intermediate_field_equivariant_rank_proof S Y τ

/-- **Theorem 1.2(e)** (`thm:main-rm`, `F`-isogenous finite products): For any
`Q : IsogenousProductSystem F R P` combining finite families of potentially CM and self-adjoint RM
factors (with arbitrary distinct totally real marking fields `E_j`), the total equivariant Artin
and BSD rank equalities hold, and the individual real-embedding equalities hold factorwise on
each self-adjoint RM factor. -/
theorem main_isogenous_product_equivariant_rank
    {F R P : Type} [Field F] [NumberField F] [Field R] [NumberField R] [Field P] [NumberField P]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P]
    (Q : IsogenousProductSystem F R P) (ρ : FDRep ℂ (P ≃ₐ[F] P)) :
    AnalyticVanishingOrder (Q.lFun ρ) (homMultiplicity ρ Q.mwRep) ∧
    AnalyticVanishingOrder (Q.lFun (trivialFDRep (P ≃ₐ[F] P)))
      (Module.finrank ℂ (Representation.invariants Q.mwRep.ρ)) ∧
    (∀ (j : Fin Q.numRM) (σ : Q.rmField j →+* ℝ),
      AnalyticVanishingOrder ((Q.rmFactors j).lFunSigma σ ρ)
        (homMultiplicity ρ ((Q.rmFactors j).mwRepSigma σ))) :=
  main_isogenous_product_equivariant_rank_proof Q ρ

/-! ### Section 2 — Pure-Mathlib Algebraic Reductions & Conditional Assembly -/

/-- **Proposition 2.3 (Algebraic Dichotomy)** (`prop:rm-dichotomy`): Let `E` be a totally real
number field of degree `g` and let `C` be a finite-dimensional `ℚ`-algebra extending `E` with an
injective `ℝ`-algebra homomorphism `ι : ℝ ⊗_ℚ C →ₐ[ℝ] ((E →+* ℝ) → ℂ)` extending the canonical
real embeddings of `E`. Then `C` is commutative, `finrank E C ∈ {1, 2}`, and either:
- (i) `finrank E C = 1` (`algebraMap E C` is bijective), or
- (ii) `finrank E C = 2`, `C` is a field of degree `2 * finrank ℚ E` over `ℚ`, and `C` admits no
  real embedding (`IsEmpty (C →+* ℝ)`, i.e. a totally imaginary quadratic extension of `E`). -/
theorem prop_rm_dichotomy
    {E C : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    [Ring C] [Algebra ℚ C] [Algebra E C] [IsScalarTower ℚ E C] [FiniteDimensional ℚ C]
    (ι : TensorProduct ℚ ℝ C →ₐ[ℝ] ((E →+* ℝ) → ℂ))
    (hι_inj : Function.Injective ι)
    (hι_E : ∀ (x : E) (σ : E →+* ℝ),
      ι (TensorProduct.tmul ℚ (1 : ℝ) (algebraMap E C x)) σ = (σ x : ℂ)) :
    (∀ a b : C, a * b = b * a) ∧
    (Module.finrank E C = 1 ∨ Module.finrank E C = 2) ∧
    ((Module.finrank E C = 1 ∧ Function.Bijective (algebraMap E C)) ∨
     (Module.finrank E C = 2 ∧ IsField C ∧
      Module.finrank ℚ C = 2 * Module.finrank ℚ E ∧
      IsEmpty (C →+* ℝ))) :=
  Proofs.prop_rm_dichotomy ι hι_inj hι_E

/-- **Theorem 2.4 (Step 1 — Frobenius Reciprocity)** (`thm:cm-cyclic-red`): For any finite group
`H`, subgroup `H₁ ≤ H`, `χ : FDRep ℂ H`, and `τ : FDRep ℂ H₁`,
`dim_ℂ Hom_H(χ, Ind_{H₁}^H τ) = dim_ℂ Hom_{H₁}(res_{H₁} χ, τ)` and symmetrically
`dim_ℂ Hom_H(Ind_{H₁}^H τ, χ) = dim_ℂ Hom_{H₁}(τ, res_{H₁} χ)`. -/
theorem cm_step1_isotypic_shapiro
    {H : Type} [Group H] [Fintype H] (H₁ : Subgroup H)
    (χ : FDRep ℂ H) (τ : FDRep ℂ H₁) :
    homMultiplicity χ (indSubgroupFDRep H₁ τ) = homMultiplicity (resFDRep H₁.subtype χ) τ ∧
    homMultiplicity (indSubgroupFDRep H₁ τ) χ = homMultiplicity τ (resFDRep H₁.subtype χ) :=
  cm_step1_isotypic_shapiro_proof H₁ χ τ

/-- **Theorem 2.4 (Step 2 — Character-Shift Unit)** (`thm:cm-cyclic-red`): Let `M / M₀` be a
finite Galois extension of number fields with cyclic automorphism `α : M ≃ₐ[M₀] M` of exact order
`m = finrank M₀ M > 0`. For every `m`-th root of unity `ζ : ℂˣ` (`ζ ^ m = 1`), there exists an
invertible unit `z ∈ (ℂ ⊗_ℚ M)ˣ` satisfying `(id_ℂ ⊗ α) z = ζ • z`. -/
theorem cm_step2_character_shift_unit
    {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] [IsGalois M₀ M]
    (m : ℕ) (hm : 0 < m) (α : M ≃ₐ[M₀] M)
    (hα_order : orderOf α = m) (hfin : Module.finrank M₀ M = m)
    (ζ : ℂˣ) (hζ : ζ ^ m = 1) :
    ∃ z : (TensorProduct ℚ ℂ M)ˣ,
      Algebra.TensorProduct.map (AlgHom.id ℚ ℂ) (α.toAlgHom.restrictScalars ℚ) (z : TensorProduct ℚ ℂ M) =
        (ζ : ℂ) • (z : TensorProduct ℚ ℂ M) :=
  Proofs.cm_step2_character_shift_unit m hm α hα_order hfin ζ hζ

/-- **Theorem 2.4 (Step 3a — Skolem–Noether for `M_n(M)`)** (`thm:cm-cyclic-red`): Every
`M`-algebra automorphism `φ` of `Matrix (Fin n) (Fin n) M` over a field `M` (`n ≥ 1`) is inner. -/
theorem cm_step3_skolem_noether_matrix
    {M : Type} [Field M] {n : ℕ} [NeZero n]
    (φ : Matrix (Fin n) (Fin n) M ≃ₐ[M] Matrix (Fin n) (Fin n) M) :
    ∃ T : (Matrix (Fin n) (Fin n) M)ˣ,
      ∀ X : Matrix (Fin n) (Fin n) M,
        φ X = (T : Matrix (Fin n) (Fin n) M) * X *
          ((T⁻¹ : (Matrix (Fin n) (Fin n) M)ˣ) : Matrix (Fin n) (Fin n) M) :=
  Proofs.cm_step3_skolem_noether_matrix φ

/-- **Theorem 2.4 (Step 3b — Fixed Division Subalgebra)** (`thm:cm-cyclic-red`): If the fixed
subalgebra `D₀ = {X | φ X = X}` of an `M`-algebra automorphism `φ` of `M_{e₀}(M)` (`e₀ ≥ 1`) is
a division ring, then `D₀` is commutative and equals `Algebra.adjoin M {T}` of `M`-dimension `e₀`
for an inner witness `T ∈ GL_{e₀}(M)`. -/
theorem cm_step3_double_centralizer_division
    {M : Type} [Field M] {e₀ : ℕ} [NeZero e₀]
    (φ : Matrix (Fin e₀) (Fin e₀) M ≃ₐ[M] Matrix (Fin e₀) (Fin e₀) M)
    (hdiv : ∀ X : Matrix (Fin e₀) (Fin e₀) M, φ X = X → X ≠ 0 →
      ∃ Y : Matrix (Fin e₀) (Fin e₀) M, φ Y = Y ∧ X * Y = 1 ∧ Y * X = 1) :
    (∀ X Y : Matrix (Fin e₀) (Fin e₀) M, φ X = X → φ Y = Y → X * Y = Y * X) ∧
    (∃ T : (Matrix (Fin e₀) (Fin e₀) M)ˣ,
      (∀ X, φ X = (T : Matrix (Fin e₀) (Fin e₀) M) * X *
        ((T⁻¹ : (Matrix (Fin e₀) (Fin e₀) M)ˣ) : Matrix (Fin e₀) (Fin e₀) M)) ∧
      (∀ X, φ X = X ↔ X ∈ Algebra.adjoin M {(T : Matrix (Fin e₀) (Fin e₀) M)}) ∧
      Module.finrank M (Algebra.adjoin M {(T : Matrix (Fin e₀) (Fin e₀) M)}) = e₀) :=
  Proofs.cm_step3_double_centralizer_division φ hdiv

/-- **Theorem 2.4 (Step 3c — Rosati Positivity)** (`thm:cm-cyclic-red`): Any `ℝ`-algebra
involution `dag` on `Fin g → ℂ` with `HasPositiveTraceInvolution dag` acts as componentwise
complex conjugation `star`. -/
theorem cm_step3_rosati_positivity_cm
    {g : ℕ} (dag : (Fin g → ℂ) ≃ₐ[ℝ] (Fin g → ℂ))
    (hpos : HasPositiveTraceInvolution dag) :
    ∀ (x : Fin g → ℂ) (i : Fin g), dag x i = star (x i) :=
  Proofs.cm_step3_rosati_positivity_cm dag hpos

/-- **Theorem 2.4 (Conditional Cyclic Reduction)** (`thm:cm-cyclic-red`): Given
`D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH`, proves Step 1 (`projQ_*` from `mwDecomp`,
`mwRep ≅ ⨁_i Ind_{H₁}^H (factorMW i)`, and `lFun χ = ∏_i factorLFun i (χ|_{H₁})` from untwisted
local orbit projectors), center degree `[M : M₀] = [H₁ : H₀]` from `centerAct_fixedField`, factor
`L`-function iso-invariance and direct-sum multiplicativity (from dual local Euler products),
Step 2 (`[H₁ : H₀]` scaling from `cm_step2_character_shift_unit` on both `factorMW i` and local
Weil modules), Step 3 (`step3_mw_iso` from `splitProjQ`, `step3_lFun_eq` from two-step subgroup
restriction + untwisted local `(j, σ)` splitting, and `Prop64LowerBoundData` → `homMultiplicity`),
and non-zero germs at `s = 1` from `HasAbsConvEulerAt` to deduce
`ord_{s=1} D.lFun χ ≤ dim_ℂ Hom_H(χ, D.mwRep)` for every `χ : H →* ℂˣ`. -/
theorem thm_cm_cyclic_reduction
    {H mwSpaceQ : Type} [Group H] [Fintype H] [IsCyclic H]
    [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
    {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
    (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH)
    (hsplit : ∀ i j (σ : D.splitField i j →+* ℝ) (ψ : (D.centerFixInStab i) →* ℂˣ),
      Inputs.Prop64SeparatedInputs (D.splitRepE i j) σ ψ (analyticOrderNatAt (D.splitLFun i j σ ψ) 1)) :
    ∀ χ : H →* ℂˣ,
      analyticOrderNatAt (D.lFun χ) 1 ≤ homMultiplicity (oneDimFDRep χ) D.mwRep :=
  thm_cm_cyclic_reduction_proof D hsplit

/-- **Remark 2.5(a) (Exact Trace-Gram Polarization)** (`rem:split-cm-cent`): For a totally real
number field `E` with `ℚ`-basis `b : Basis (Fin g) ℚ E`, the trace Gram matrix
`G_{ij} = Tr_{E/ℚ}(b_i b_j)` is symmetric, strictly positive definite, and invertible over `ℚ`;
and the EXPLICIT inverse-Gram averaged form `B' := traceGramPolarization b B` is symmetric,
strictly positive definite, and `E`-self-adjoint (`B'(y • u, v) = B'(u, y • v)`). -/
theorem rem_trace_gram_polarization
    {E V : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    {g : ℕ} (b : Module.Basis (Fin g) ℚ E)
    [AddCommGroup V] [Module ℚ V] [Module E V] [IsScalarTower ℚ E V]
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (hB_symm : ∀ u v, B u v = B v u)
    (hB_pos : ∀ v : V, v ≠ 0 → 0 < B v v) :
    (traceGramMatrix b).IsSymm ∧
    (∀ c : Fin g → ℚ, c ≠ 0 → 0 < ∑ i : Fin g, ∑ j : Fin g, c i * traceGramMatrix b i j * c j) ∧
    IsUnit (traceGramMatrix b).det ∧
    (∀ u v, traceGramPolarization b B u v = traceGramPolarization b B v u) ∧
    (∀ v : V, v ≠ 0 → 0 < traceGramPolarization b B v v) ∧
    (∀ (y : E) (u v : V),
      traceGramPolarization b B (y • u) v = traceGramPolarization b B u (y • v)) :=
  Proofs.rem_trace_gram_polarization b B hB_symm hB_pos

/-- **Remark 2.5(b) (Exact Geometric Centralizer in `M_{e₀}(M)`)** (`rem:split-cm-cent`): Let `M`
be a field, `M' : Subalgebra M (Matrix (Fin e₀) (Fin e₀) M)` a self-centralizing subalgebra, and
`E' : Subring (Matrix (Fin e₀) (Fin e₀) M)` a subring (NOT required to contain the scalar center
`M`, e.g. `E' = (M')⁺`) contained in `M'` such that `E'` together with the center `M` generates
`M'` (`Algebra.adjoin M (E' : Set _) = M'`). Then the centralizer of `E'` in `M_{e₀}(M)` equals
`M'`. -/
theorem rem_split_cm_centralizer
    {M : Type} [Field M] {e₀ : ℕ}
    (M' : Subalgebra M (Matrix (Fin e₀) (Fin e₀) M))
    (E' : Subring (Matrix (Fin e₀) (Fin e₀) M))
    (hEM' : ∀ y ∈ E', y ∈ M')
    (hself : ∀ x : Matrix (Fin e₀) (Fin e₀) M,
      (∀ y ∈ M', x * y = y * x) ↔ x ∈ M')
    (hgen : Algebra.adjoin M (E' : Set (Matrix (Fin e₀) (Fin e₀) M)) = M') :
    ∀ x : Matrix (Fin e₀) (Fin e₀) M,
      (∀ y ∈ E', x * y = y * x) ↔ x ∈ M' :=
  Proofs.rem_split_cm_centralizer M' E' hEM' hself hgen

/-- **Theorem 2.6 (Cyclic Class-Function Spanning)** (`thm:brauer-assembly`): On any finite group
`G`, any `ℂ`-linear functional `Δ : ClassFunction G →ₗ[ℂ] ℂ` vanishing on `Ind_H^G χ` for every
cyclic subgroup `H ≤ G` and every `χ : H →* ℂˣ` vanishes identically. -/
theorem cyclic_class_function_spanning
    {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (Δ : ClassFunction G →ₗ[ℂ] ℂ)
    (hcyc : ∀ (H : Subgroup G) [IsCyclic H] [DecidablePred (· ∈ H)] (χ : H →* ℂˣ),
      Δ (inducedClassFunCF H χ) = 0) :
    Δ = 0 :=
  cyclic_class_function_spanning_proof Δ hcyc

/-- **Theorem 2.6(i)** (`thm:brauer-assembly`, Potentially CM assembly over `Gal(K/F)`): Given
`S : PotentiallyCMSystem F P`, for every complex representation `ρ` of `Gal(K/F)`,
`AnalyticVanishingOrder (S.lFunK ρ) (homMultiplicity ρ S.mwRepK)`. -/
theorem thm_brauer_assembly_cm
    {F P : Type} [Field F] [NumberField F] [Field P] [NumberField P]
    [Algebra F P] [IsGalois F P]
    (S : PotentiallyCMSystem F P) (ρ : FDRep ℂ (S.K ≃ₐ[F] S.K)) :
    AnalyticVanishingOrder (S.lFunK ρ) (homMultiplicity ρ S.mwRepK) :=
  thm_brauer_assembly_cm_proof S ρ

/-- **Theorem 2.6(ii)** (`thm:brauer-assembly`, Self-adjoint RM assembly over `Gal(K/F)`): Given
`S : SelfAdjointRMSystem F R P E` (covering both `C = E` and `C = M` branches), for every
`σ : E →+* ℝ` and every `ρ : FDRep ℂ (S.K ≃ₐ[F] S.K)`,
`AnalyticVanishingOrder (S.lFunSigmaK σ ρ) (homMultiplicity ρ (S.mwRepSigmaK σ))`. -/
theorem thm_brauer_assembly_rm
    {F R P E : Type} [Field F] [NumberField F] [Field R] [NumberField R]
    [Field P] [NumberField P] [Field E] [NumberField E]
    [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
    [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
    (S : SelfAdjointRMSystem F R P E) (σ : E →+* ℝ) (ρ : FDRep ℂ (S.K ≃ₐ[F] S.K)) :
    AnalyticVanishingOrder (S.lFunSigmaK σ ρ) (homMultiplicity ρ (S.mwRepSigmaK σ)) :=
  thm_brauer_assembly_rm_proof S σ ρ

/-! ### Sections 3–6 — Unconditional Pure-Mathlib Algebraic, Analytic & Combinatorial Substeps -/

/-- **Proposition 3.1 (Galois Compositum Tower)** (`prop:rm-completion`, TeX L945–954): Let
`F ⊆ R ⊆ H' ⊆ L` and `F ⊆ R ⊆ P₀ ⊆ L` be finite field extensions with `H'/F`, `P₀/F`, and `L/F`
Galois, `L = H' P₀` generated as the compositum of `H'` and `P₀`, and ONLY `P₀/R` abelian
(`IsMulCommutative (P₀ ≃ₐ[R] P₀)`; `H'/R` may be nonabelian). Then for the restriction map
`π : Gal(L/F) →* Gal(H'/F)`:
1. `N = π.ker = Gal(L/H')` is normal and abelian (via injective restriction to `Gal(P₀/R)`), and
2. for every subgroup `H_α ≤ Gal(H'/F)`, the fixed field of `H_α.comap π` in `L` equals the image
   of `(H')^{H_α}` (covering every `y ∈ L`, not only elements of `H'`). -/
theorem prop_rm_completion_galois_tower
    {F R H' P₀ L : Type} [Field F] [Field R] [Field H'] [Field P₀] [Field L]
    [Algebra F R] [Algebra R H'] [Algebra R P₀] [Algebra H' L] [Algebra P₀ L]
    [Algebra F H'] [Algebra F P₀] [Algebra F L] [Algebra R L]
    [IsScalarTower F R H'] [IsScalarTower F R P₀] [IsScalarTower R H' L]
    [IsScalarTower R P₀ L] [IsScalarTower F H' L] [IsScalarTower F P₀ L] [IsScalarTower F R L]
    [FiniteDimensional F L] [IsGalois F H'] [IsGalois F P₀] [IsGalois F L]
    (hcomp : Algebra.adjoin H' (Set.range (algebraMap P₀ L)) = ⊤)
    (habP0 : IsMulCommutative (P₀ ≃ₐ[R] P₀)) :
    let π : (L ≃ₐ[F] L) →* (H' ≃ₐ[F] H') := AlgEquiv.restrictNormalHom H'
    (π.ker).Normal ∧ IsMulCommutative π.ker ∧
      ∀ (Hα : Subgroup (H' ≃ₐ[F] H')) (y : L),
        y ∈ IntermediateField.fixedField (Hα.comap π) ↔
          ∃ x : H', x ∈ IntermediateField.fixedField Hα ∧ algebraMap H' L x = y :=
  Proofs.prop_rm_completion_galois_tower hcomp habP0

/-- **Lemma 3.4 (Step 2 — Scalar Weighted Quadratic Identity)** (`lem:mixed-local-test`,
Eq. (3.7)): Exact real-valued quadratic-form identity and resulting inequality for positive
weights `ω : Fin d → ℝ` summing to `1` and nonnegative `Q : QuadraticForm ℝ V`. -/
theorem lem_mixed_local_weighted_nef
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {d : ℕ} (ω : Fin d → ℝ) (f : Fin d → V)
    (hω_pos : ∀ i, 0 < ω i) (hω_sum : ∑ i, ω i = 1) :
    (∑ i, (ω i)⁻¹ * Q (f i)) - Q (∑ i, f i) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
        (ω i * ω j) * Q ((ω i)⁻¹ • f i - (ω j)⁻¹ • f j) ∧
    ((∀ v, 0 ≤ Q v) → Q (∑ i, f i) ≤ ∑ i, (ω i)⁻¹ * Q (f i)) :=
  Proofs.lem_mixed_local_weighted_nef Q ω f hω_pos hω_sum

/-- **Proposition 3.5 (Scalar 2×2 Exchange & Shear Matrix Identity)** (`prop:mixed-exchange`):
Exact `2 × 2` transvection product `exchangeMatrixR0 d = !![1 - d^2, -2*d + d^3; d, 1 - d^2]`,
determinant `1`, exact inverse, and algebraic shear relation `H * G * T' = (k * N₀) • G'`. -/
theorem prop_mixed_exchange_matrix
    {R : Type*} [CommRing R] (d : R) :
    exchangeMatrixR0 d = !![1 - d ^ 2, -2 * d + d ^ 3; d, 1 - d ^ 2] ∧
    (exchangeMatrixR0 d).det = 1 ∧
    exchangeMatrixR0 d * exchangeMatrixR0 (-d) = 1 ∧
    ∀ {m : ℕ} (H Hinv G G' : Matrix (Fin m) (Fin m) R) (N₀ k : R),
      H * Hinv = N₀ • 1 →
      IsUnit G.det →
      H * G * (G⁻¹ * ((k • Hinv) * G')) = (k * N₀) • G' :=
  Proofs.prop_mixed_exchange_matrix d

/-- **Proposition 3.6 (Step 4a — Integer-`λ` Terminal Limit Squeeze)** (`prop:upper-rm`,
TeX L1708): If `m ≥ 0` and `r` satisfy
`2 * m * exp (-m / lam) ≤ m * ((lam / 2) * (exp (2 / lam) - 1)) + r` for all sufficiently large
integers `lam : ℕ` (`lam ≥ 1`), then `m ≤ r`. -/
theorem prop_upper_rm_limit_squeeze (m r : ℝ) (hm : 0 ≤ m)
    (hbound : ∃ N : ℕ, ∀ lam : ℕ, N ≤ lam → 1 ≤ lam →
      2 * m * Real.exp (-m / (lam : ℝ)) ≤
        m * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) + r) :
    m ≤ r :=
  Proofs.prop_upper_rm_limit_squeeze m r hm hbound

/-- **Proposition 3.6 (Step 4b — Nondivisibility Substep)** (`prop:upper-rm`, frozen TeX L1708 /
public `v1` L1730): For totally real `E`, `p ≥ 5`, and nonzero `a ∈ 𝒪_E` with `|σ(a)| ≤ 2 √p` for
every `σ : E →+* ℝ`, if `(p : 𝒪_E) ∣ a^2 → (p : 𝒪_E) ∣ a` (as when `p` is unramified in `E`),
then `¬ ((p : 𝒪_E) ∣ a^2)`. -/
theorem prop_upper_rm_frobenius_irrational
    {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    (p : ℕ) (hp : 5 ≤ p) (a : NumberField.RingOfIntegers E) (ha : a ≠ 0)
    (hweil : ∀ σ : E →+* ℝ, |σ (a : E)| ≤ 2 * Real.sqrt (p : ℝ))
    (hunram : ((p : NumberField.RingOfIntegers E) ∣ a ^ 2) →
      ((p : NumberField.RingOfIntegers E) ∣ a)) :
    ¬ ((p : NumberField.RingOfIntegers E) ∣ a ^ 2) :=
  Proofs.prop_upper_rm_frobenius_irrational p hp a ha hweil hunram

/-- **Section 4.3 (Unital Quaternion `⋆`-Homomorphism)** (`sc:energy`): In any `ℝ`-`⋆`-algebra
`S`, two anticommuting skew-adjoint units `I, J ∈ S` (`I^2 = J^2 = -1`, `I J = -J I`, `star I = -I`,
`star J = -J`) induce a unital `ℝ`-algebra homomorphism `ι : Quaternion ℝ →ₐ[ℝ] S` preserving
`star` (`∀ q, ι (star q) = star (ι q)`). -/
theorem sec4_quaternion_star_inclusion
    {S : Type*} [Ring S] [StarRing S] [Algebra ℝ S] [StarModule ℝ S] (I J : S)
    (hI : I * I = -1) (hJ : J * J = -1) (hIJ : I * J = -(J * I))
    (hI_star : star I = -I) (hJ_star : star J = -J) :
    ∃ ι : Quaternion ℝ →ₐ[ℝ] S,
      ι ⟨0, 1, 0, 0⟩ = I ∧ ι ⟨0, 0, 1, 0⟩ = J ∧ ι ⟨0, 0, 0, 1⟩ = I * J ∧
      (∀ q : Quaternion ℝ, ι (star q) = star (ι q)) :=
  Proofs.sec4_quaternion_star_inclusion I J hI hJ hIJ hI_star hJ_star

/-- **Lemma 4.3 (Falling-Factorial Integrality Substep)** (`sc:volume`): If `x > 0` satisfies
`fallingFact x m ≥ 0` for all `m : ℕ`, then `x` is a positive integer. -/
theorem lem_block_volume_integrality (x : ℝ) (hx : 0 < x)
    (hnonneg : ∀ m : ℕ, 0 ≤ fallingFact x m) :
    ∃ k : ℕ, 0 < k ∧ x = (k : ℝ) :=
  Proofs.lem_block_volume_integrality x hx hnonneg

/-- **Lemma 4.5 (Averaged Unitary Covariance Identity)** (`sc:probe-lemma`): In any `ℝ`-`⋆`-algebra
`S`, if `u : ι → S` is a nonempty finite family with `u i * star (u i) = 1` and average `α • 1`
(`α^2 ≤ 1`), then `|ι|⁻¹ • ∑ i, (x₁ + x₂ u_i)(x₁ + x₂ u_i)* = [x₁ + α x₂] + [√(1 - α²) x₂]`. -/
theorem lem_probe_averaged_expectation
    {S ι : Type*} [Ring S] [StarRing S] [Algebra ℝ S] [StarModule ℝ S]
    [Fintype ι] [Nonempty ι] (u : ι → S) (α : ℝ) (hα : α ^ 2 ≤ 1)
    (hunit : ∀ i, u i * star (u i) = 1)
    (havg : ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, u i = α • (1 : S))
    (x₁ x₂ : S) :
    ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, (x₁ + x₂ * u i) * star (x₁ + x₂ * u i) =
      (x₁ + α • x₂) * star (x₁ + α • x₂) +
      (Real.sqrt (1 - α ^ 2) • x₂) * star (Real.sqrt (1 - α ^ 2) • x₂) :=
  lem_probe_averaged_expectation_proof u α hα hunit havg x₁ x₂

/-- **Section 4.5 (Compressed-Trace Sum, Eigenspace Split, & Hermitian Gram Scalar Identity)**
(`sc:count`, Eq. (4.6)):
(i) `∀ s, 4 b_s ≤ dimW_s` with `τe_s ≥ 0` and `∑ b_s τe_s = (d/2) r` implies `2 d r ≤ ∑ dimW_s τe_s`.
(ii) Commuting `L_i, I_op` (`L_i^2 = I_op^2 = -1`) and `L_j` anticommuting with `L_i` (`L_j^2 = -1`,
commuting with `I_op`) split `W` into equal-dimension `±1` eigenspaces of `-(L_i ∘ I_op)`.
(iii) For any unitary character `χ : H →* ℂˣ` (`‖χ a‖ = 1`), the Hermitian Gram pairing
`((if i = j then 1 else 0) * ((χ a)⁻¹ * star ((χ b)⁻¹))).re` equals `δ_{ij} Re (χ (a⁻¹ * b))`. -/
theorem sec4_direction_count_and_gram
    {ι : Type*} [Fintype ι] (dimW b τe : ι → ℝ) (d r : ℝ)
    (hdim : ∀ s, 4 * b s ≤ dimW s) (hτ : ∀ s, 0 ≤ τe s)
    (hsum : ∑ s, b s * τe s = (d / 2) * r)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (L_i L_j I_op : W →ₗ[ℝ] W)
    (hLi : L_i ∘ₗ L_i = -LinearMap.id) (hLj : L_j ∘ₗ L_j = -LinearMap.id)
    (hI : I_op ∘ₗ I_op = -LinearMap.id)
    (hLiI : L_i ∘ₗ I_op = I_op ∘ₗ L_i)
    (hLjI : L_j ∘ₗ I_op = I_op ∘ₗ L_j)
    (hLjLi : L_j ∘ₗ L_i = -(L_i ∘ₗ L_j))
    {H : Type*} [Group H] (χ : H →* ℂˣ) (hunit : ∀ a, ‖(χ a : ℂ)‖ = 1)
    {m : ℕ} (a b_elem : H) (i j : Fin m) :
    2 * d * r ≤ ∑ s, dimW s * τe s ∧
    2 * Module.finrank ℝ (LinearMap.ker (-(L_i ∘ₗ I_op) - LinearMap.id)) =
      Module.finrank ℝ W ∧
    (((if i = j then (1 : ℂ) else 0) *
        ((χ a : ℂ)⁻¹ * star ((χ b_elem : ℂ)⁻¹))).re =
      if i = j then (χ (a⁻¹ * b_elem) : ℂ).re else 0) :=
  sec4_direction_count_and_gram_proof dimW b τe d r hdim hτ hsum L_i L_j I_op hLi hLj hI hLiI
    hLjI hLjLi χ hunit a b_elem i j

/-- **Proposition 5.4 (Stage-Multiplier Exponential Bound)** (`sc:width`, Eq. (5.2)): For
`1 ≤ g ≤ d` and `0 ≤ A'_i ≤ (1 + 1/(2d))^d`, `0 ≤ B'_i ≤ (1 + 2/d)^(2gd)`, the product bound
`∏ i, A'_i B'_i ≤ exp (g/2 + 4 g^2)` holds independently, and for any nonnegative raw coset costs
`C₀(t) ≥ 0` and final cost `C_final ≤ (∏ i, A'_i B'_i) * ∑ t, C₀ t + η_ret * ρ_plus`,
`C_final ≤ exp (g/2 + 4 g^2) * ∑ t, C₀ t + η_ret * ρ_plus`. -/
theorem prop_width_cost_telescoping
    (g d : ℕ) (hg : 1 ≤ g) (hd : g ≤ d)
    (A' B' : Fin g → ℝ)
    (hA0 : ∀ i, 0 ≤ A' i) (hB0 : ∀ i, 0 ≤ B' i)
    (hA : ∀ i, A' i ≤ (1 + 1 / (2 * (d : ℝ))) ^ d)
    (hB : ∀ i, B' i ≤ (1 + 2 / (d : ℝ)) ^ (2 * g * d))
    {T : Type*} [Fintype T] (C₀ : T → ℝ) (hC₀ : ∀ t, 0 ≤ C₀ t)
    (C_final η_ret ρ_plus : ℝ)
    (hC_final : C_final ≤ (∏ i : Fin g, A' i * B' i) * (∑ t : T, C₀ t) + η_ret * ρ_plus) :
    (∏ i : Fin g, A' i * B' i) ≤ Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) ∧
    C_final ≤ Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T, C₀ t) + η_ret * ρ_plus :=
  prop_width_cost_telescoping_proof g d hg hd A' B' hA0 hB0 hA hB C₀ hC₀ C_final η_ret ρ_plus
    hC_final

/-- **Proposition 6.4 (Asymptotic Degree-One Substep & Weighted Kernel Triviality)**
(`prop:rm-lower-bound`, TeX L3832 & Eq. (6.6)):
(i) Asymptotic degree-one test: if `d ≥ 1`, `π_P(x) → +∞`, `π_Pa(x) / π_P(x) → 1` as `x → +∞`,
and `(98 / 100) * d * π_P(x) ≤ π_Pa(x) + C` eventually, then `d = 1`.
(ii) Weighted vector triviality for (6.6): if `∀ i, M < c_i^2` and
`∑ i, c_i^2 w_i^2 ≤ M ∑ i, w_i^2`, then `w = 0`. -/
theorem prop_lower_bound_field_and_relation
    (d : ℕ) (hd1 : 1 ≤ d)
    (π_P π_Pa : ℝ → ℝ) (C : ℝ)
    (hπ_top : Filter.Tendsto π_P Filter.atTop Filter.atTop)
    (hratio : Filter.Tendsto (fun x => π_Pa x / π_P x) Filter.atTop (nhds 1))
    (hineq : ∀ᶠ x : ℝ in Filter.atTop, (98 / 100 : ℝ) * (d : ℝ) * π_P x ≤ π_Pa x + C)
    {r : ℕ} (c : Fin r → ℝ) (M : ℝ) (hc : ∀ i, M < (c i) ^ 2)
    (w : Fin r → ℝ)
    (hrel : ∑ i : Fin r, (c i) ^ 2 * (w i) ^ 2 ≤ M * ∑ i : Fin r, (w i) ^ 2) :
    d = 1 ∧ w = 0 :=
  prop_lower_bound_field_and_relation_proof d hd1 π_P π_Pa C hπ_top hratio hineq c M hc w hrel

/-! ### Additional Pure-Mathlib Analytic, Local-Factor, & Limit Bridge Theorems (Sections 2, 3, 5, 6) -/

/-- **Lemma 2.1(i) (Local Euler Factor Nonvanishing at `s = 1`)** (`lem:local-ind`): For a complex
matrix `M` and `q > 1` with all characteristic-polynomial roots satisfying `‖α‖ ≤ √q`, the local
Euler factor `s ↦ ((1 - q^{-s} M).det)⁻¹` is analytic and nonzero on `Re s > 1/2`, in particular
at `s = 1`. -/
theorem lem_local_euler_nonzero_at_one
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (q : ℝ) (hq : 1 < q)
    (hweil : ∀ α : ℂ, Polynomial.aeval α M.charpoly = 0 → ‖α‖ ≤ Real.sqrt q) :
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re →
      AnalyticAt ℂ (fun z : ℂ => ((1 - (q : ℂ) ^ (-z) • M).det)⁻¹) s ∧
      ((1 - (q : ℂ) ^ (-s) • M).det)⁻¹ ≠ 0) ∧
    AnalyticAt ℂ (fun z : ℂ => ((1 - (q : ℂ) ^ (-z) • M).det)⁻¹) 1 ∧
    ((1 - (q : ℂ) ^ (-1 : ℂ) • M).det)⁻¹ ≠ 0 :=
  Proofs.lem_local_euler_nonzero_at_one M q hq hweil

/-- **Lemma 2.1(ii) (Archimedean Gamma Factor)** (`lem:local-ind`): `Γ_ℂ(s) = 2 (2π)^{-s} Γ(s)` is
analytic and nonvanishing on `Re s > 0`, and multiplying real and complex archimedean contributions
over any number field `F` gives `Γ_ℂ(s)^{g [F : ℚ] d}` via `r₁ + 2 r₂ = [F : ℚ]`. -/
theorem lem_archimedean_gamma_factor :
    (∀ s : ℂ, 0 < s.re → AnalyticAt ℂ gammaC s ∧ gammaC s ≠ 0) ∧
    (∀ (F : Type) [Field F] [NumberField F] (g d : ℕ) (s : ℂ),
      (∏ _ : {v : NumberField.InfinitePlace F // v.IsReal}, gammaC s ^ (g * d)) *
      (∏ _ : {v : NumberField.InfinitePlace F // v.IsComplex}, gammaC s ^ (2 * g * d)) =
        gammaC s ^ (g * Module.finrank ℚ F * d)) :=
  Proofs.lem_archimedean_gamma_factor

/-- **Lemma 2.1(iii) (Local Artin Induction Cyclic Block Determinant)** (`lem:local-ind`):
For `f ≥ 1` and any `n × n` complex matrix `A`, the row-defined cyclic shift matrix
`cyclicBlockMatrix f A` satisfies `(1 - T • cyclicBlockMatrix f A).det = (1 - T ^ f • A).det`. -/
theorem lem_local_artin_cyclic_det
    (f : ℕ) [NeZero f] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (T : ℂ) :
    (1 - T • cyclicBlockMatrix f A).det = (1 - T ^ f • A).det :=
  Proofs.lem_local_artin_cyclic_det f A T

/-- **Lemma 2.2 (Functional Equation Order Symmetry)** (`lem:cm-weil`): From the completed
functional equation `A^{s/2} Γ_ℂ(s)^N L(s) = ε A^{(2-s)/2} Γ_ℂ(2-s)^N Ldual(2-s)` near `s = 1`,
deduces `analyticOrderAt L 1 = analyticOrderAt Ldual 1` (in `ENat`) and finite-order equality
`analyticOrderNatAt L 1 = analyticOrderNatAt Ldual 1` when `analyticOrderAt L 1 ≠ ⊤`. -/
theorem lem_cm_functional_eq_order_symm
    (L Ldual : ℂ → ℂ) (A : ℝ) (hA : 0 < A) (N : ℕ) (ε : ℂ) (hε : ε ≠ 0)
    (hL : AnalyticAt ℂ L 1) (hLdual : AnalyticAt ℂ Ldual 1)
    (hfe : ∀ᶠ s : ℂ in nhds (1 : ℂ),
      (A : ℂ) ^ (s / 2) * gammaC s ^ N * L s =
        ε * ((A : ℂ) ^ ((2 - s) / 2) * gammaC (2 - s) ^ N * Ldual (2 - s))) :
    analyticOrderAt L 1 = analyticOrderAt Ldual 1 ∧
    (analyticOrderAt L 1 ≠ ⊤ →
      analyticOrderAt Ldual 1 ≠ ⊤ ∧ analyticOrderNatAt L 1 = analyticOrderNatAt Ldual 1) :=
  Proofs.lem_cm_functional_eq_order_symm L Ldual A hA N ε hε hL hLdual hfe

/-- **Proposition 3.1 (Analytic Gluing Off the Critical Line)** (`prop:rm-completion`):
Glues analyticity and nonvanishing off `Re u = 1/2` from right-half-plane factorization `C = U * B`,
nonvanishing of `B` on `Re u > 1/2`, functional equation `C u = ε u * Cdual (1 - u)`, and given
critical-line analyticity `hcrit`. -/
theorem prop_rm_completion_analytic_quotient
    (B C Cdual ε : ℂ → ℂ)
    (hCB : ∃ U : ℂ → ℂ, ∀ u : ℂ, 0 < u.re → AnalyticAt ℂ U u ∧ U u ≠ 0 ∧ C u = U u * B u)
    (hB : ∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ B u ∧ B u ≠ 0)
    (hfe : ∀ u : ℂ, C u = ε u * Cdual (1 - u))
    (hε : ∀ u : ℂ, AnalyticAt ℂ ε u ∧ ε u ≠ 0)
    (hCdual : ∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ Cdual u ∧ Cdual u ≠ 0)
    (hcrit : ∀ u : ℂ, u.re = (1 / 2 : ℝ) → AnalyticAt ℂ C u) :
    AnalyticOnNhd ℂ C Set.univ ∧ ∀ u : ℂ, u.re ≠ (1 / 2 : ℝ) → C u ≠ 0 :=
  Proofs.prop_rm_completion_analytic_quotient B C Cdual ε hCB hB hfe hε hCdual hcrit

/-- **Proposition 3.6 (Step 4 Coupled-Sequence Gain Squeeze)** (`prop:upper-rm`):
Exact gain sum `2 ∑_{j : Fin N} (j + 3) / N = N + 5`, `A_λ = (λ/2)(e^{2/λ} - 1) → 1`, and coupled
joint sequence squeeze `(N_n, p_n, err1_n, err2_n)` per integer `λ ≥ 1` yielding `m ≤ r`. -/
theorem prop_upper_rm_gain_squeeze :
    (∀ N : ℕ, 0 < N →
      2 * ∑ j : Fin N, (((j : ℕ) : ℝ) + 3) / (N : ℝ) = (N : ℝ) + 5) ∧
    Filter.Tendsto (fun lam : ℕ => ((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1))
      Filter.atTop (nhds 1) ∧
    (∀ (m r : ℝ), 0 ≤ m →
      (∀ lam : ℕ, 1 ≤ lam →
        ∃ (N_seq : ℕ → ℕ) (p_seq err1 err2 : ℕ → ℝ),
          Filter.Tendsto (fun n => (N_seq n : ℝ)) Filter.atTop Filter.atTop ∧
          Filter.Tendsto p_seq Filter.atTop Filter.atTop ∧
          Filter.Tendsto err1 Filter.atTop (nhds 0) ∧
          Filter.Tendsto err2 Filter.atTop (nhds 0) ∧
          ∀ᶠ n : ℕ in Filter.atTop,
            2 * m * Real.exp (-m / (lam : ℝ)) * (1 + (p_seq n)⁻¹) - err1 n ≤
              (1 + 5 / (N_seq n : ℝ)) *
                (m * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) +
                  r * (1 + (p_seq n)⁻¹) ^ 2 + err2 n)) →
      m ≤ r) :=
  Proofs.prop_upper_rm_gain_squeeze

/-- **Proposition 3.6 (Step 4b Full Frobenius Angle Irrationality)** (`prop:upper-rm`):
For totally real `E`, `p ≥ 5`, nonzero `a ∈ 𝒪_E` with all-embedding Weil bound `|τ(a)| ≤ 2 √p` and
square-divisibility implication `p ∣ a^2 → p ∣ a`, if `2 cos θ = ν(a) / √p`, then `θ / π ∉ ℚ`. -/
theorem prop_upper_rm_angle_irrational
    {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    (p : ℕ) (hp : 5 ≤ p) (a : NumberField.RingOfIntegers E) (ha : a ≠ 0)
    (hweil : ∀ τ : E →+* ℝ, |τ (a : E)| ≤ 2 * Real.sqrt (p : ℝ))
    (hunram : ((p : NumberField.RingOfIntegers E) ∣ a ^ 2) →
      ((p : NumberField.RingOfIntegers E) ∣ a))
    (ν : E →+* ℝ) (θ : ℝ)
    (hcos : 2 * Real.cos θ = ν (a : E) / Real.sqrt (p : ℝ)) :
    ∀ q : ℚ, θ ≠ (q : ℝ) * Real.pi :=
  Proofs.prop_upper_rm_angle_irrational p hp a ha hweil hunram ν θ hcos

/-- **Proposition 5.4 (Full `g`-Stage Telescoping Induction)** (`sc:width`, Eq. (5.2)):
Inductively telescopes the `g` bridge and calibration stage inequalities (`g ≥ 1`, incl. `g = 1`)
plus final coset join and alignment cost to yield `C_final ≤ exp(g/2 + 4g²) ∑ C₀ + η_ret ρ_plus`. -/
theorem prop_width_cost_telescoping_full
    (g d : ℕ) (hg : 1 ≤ g) (hd : g ≤ d)
    (A' B' : Fin g → ℝ)
    (hA0 : ∀ i, 0 ≤ A' i) (hB0 : ∀ i, 0 ≤ B' i)
    (hA : ∀ i, A' i ≤ (1 + 1 / (2 * (d : ℝ))) ^ d)
    (hB : ∀ i, B' i ≤ (1 + 2 / (d : ℝ)) ^ (2 * g * d))
    {T : Type*} [Fintype T] (C0 : T → ℝ) (hC0 : ∀ t, 0 ≤ C0 t)
    (C_minus C_plus : Fin g → T → ℝ)
    (hbridge0 : ∀ t, C_minus ⟨0, hg⟩ t ≤ B' ⟨0, hg⟩ * C0 t)
    (hbridge : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T),
      C_minus ⟨i.val + 1, hi⟩ t ≤ B' ⟨i.val + 1, hi⟩ * C_plus i t)
    (hcalib : ∀ (i : Fin g), i.val + 1 < g → ∀ (t : T),
      C_plus i t ≤ A' i * C_minus i t)
    (C_g_minus C_final η_ret ρ_plus : ℝ)
    (hjoin : C_g_minus ≤ ∑ t : T, C_minus ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ t)
    (hfinal : C_final ≤ A' ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ * C_g_minus + η_ret * ρ_plus) :
    C_final ≤ Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T, C0 t) + η_ret * ρ_plus :=
  Proofs.prop_width_cost_telescoping_full g d hg hd A' B' hA0 hB0 hA hB C0 hC0 C_minus C_plus
    hbridge0 hbridge hcalib C_g_minus C_final η_ret ρ_plus hjoin hfinal

/-- **Proposition 6.4 (Cofinal-Width & `k`-Multiple Relation-Bound Limit, Eq. (6.6))**
(`prop:rm-lower-bound`): Fixed-relation cofinal width limit retaining `+ C`, and `k`-multiple
scaling (`k → ∞`) eliminating relation-independent `C` to yield `normSq ≤ 8 s₀ C₀ R_* V`. -/
theorem prop_lower_bound_relation_limit
    (s0 C0 : ℕ) (a2 R_star V normSq C : ℝ)
    (ha2 : 0 < a2) (hV : 0 < V) (hC0 : 0 < C0) (hnorm : 0 ≤ normSq) :
    ((∃ M_seq : ℕ → ℝ, Filter.Tendsto M_seq Filter.atTop Filter.atTop ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          -2 * (s0 : ℝ) * R_star * M_seq n ≤
            -(1 / 2 : ℝ) * a2 * (2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * V)⌋ : ℝ)) * normSq +
              C * (2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * V)⌋ : ℝ))) →
      (1 / 2 : ℝ) * a2 * normSq ≤ 4 * (s0 : ℝ) * (C0 : ℝ) * a2 * R_star * V + C) ∧
    ((∀ k : ℕ, 1 ≤ k →
        ∃ M_seq : ℕ → ℝ, Filter.Tendsto M_seq Filter.atTop Filter.atTop ∧
          ∀ᶠ n : ℕ in Filter.atTop,
            -2 * (s0 : ℝ) * R_star * M_seq n ≤
              -(1 / 2 : ℝ) * a2 *
                (2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ)) *
                ((k : ℝ) ^ 2 * normSq) +
                C * (2 * (⌊M_seq n / (4 * (C0 : ℝ) * a2 * ((k : ℝ) ^ 2 * V))⌋ : ℝ))) →
      normSq ≤ 8 * (s0 : ℝ) * (C0 : ℝ) * R_star * V) :=
  Proofs.prop_lower_bound_relation_limit s0 C0 a2 R_star V normSq C ha2 hV hC0 hnorm

/-- **Proposition 6.4 (`χ`-Eigenspace Subspace Dimension Lower Bound)** (`prop:rm-lower-bound`):
Given an `H`-equivariant linear map `L : (Fin r × H → ℂ) →ₗ[ℂ] V` and the `χ`-projected relation
dominance bound on `ker L` with `M < c_i²`, deduces `r ≤ dim_ℂ V^χ`. -/
theorem prop_lower_bound_subspace_dim
    {H V : Type} [Group H] [Fintype H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V)
    (χ : H →* ℂˣ) (hunit : ∀ a : H, ‖(χ a : ℂ)‖ = 1)
    {r : ℕ} (L : (Fin r × H → ℂ) →ₗ[ℂ] V)
    (hequiv : ∀ (g : H) (w : Fin r × H → ℂ),
      ρ g (L w) = L (fun p => w (p.1, g⁻¹ * p.2)))
    (c : Fin r → ℝ) (M : ℝ) (hc : ∀ i, M < (c i) ^ 2)
    (hrel : ∀ w : Fin r × H → ℂ, L w = 0 →
      ∑ i : Fin r, (c i) ^ 2 * (‖∑ a : H, (χ a : ℂ) * w (i, a)‖ ^ 2 / (Fintype.card H : ℝ)) ≤
        M * ∑ i : Fin r, ∑ a : H, ‖w (i, a)‖ ^ 2) :
    let Vχ : Submodule ℂ V :=
      { carrier := { x : V | ∀ g : H, ρ g x = (χ g : ℂ) • x }
        add_mem' := fun hx hy g =>
          (map_add (ρ g) _ _).trans
            ((congrArg₂ (· + ·) (hx g) (hy g)).trans (smul_add (χ g : ℂ) _ _).symm)
        zero_mem' := fun g => (map_zero (ρ g)).trans (smul_zero (χ g : ℂ)).symm
        smul_mem' := fun c x hx g =>
          (map_smul (ρ g) c x).trans ((congrArg (c • ·) (hx g)).trans (smul_comm c (χ g : ℂ) x)) }
    r ≤ Module.finrank ℂ Vχ :=
  Proofs.prop_lower_bound_subspace_dim ρ χ hunit L hequiv c M hc hrel

/-! ### Additional Pure-Mathlib Assembly & Proposition 6.4 Theorems (Sections 2 & 6) -/

/-- **Proposition 6.4 (Full `E`-Kernel `(6.6)` & Gram `(4.6)` → `homMultiplicity`):**
Given a totally real number field `E`, finite group `H`, finite-dimensional `E`-representation
`ρE : Representation E H W`, real embedding `ν : E →+* ℝ`, character `χ : H →* ℂˣ`, `H`-equivariant
`E`-linear map `L_E : (Fin r × H → E) →ₗ[E] W`, suborder `𝒪 ≤ E` with `HasIntDenominators 𝒪`,
vectors `ζ : Fin r × H → 𝒰` satisfying the Gram law Eq. (4.6), and the `𝒪`-linear relation bound
Eq. (6.6) on `ker L_E ∩ 𝒪^{Fin r × H}` with `∀ i, M < (c i)²`, deduces
`r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE)` via
rational-integer clearing, flat base change (`Module.Flat.ker_lTensor_eq`), weak approximation
(`NumberField.InfiniteAdeleRing.denseRange_algebraMap`), and complexification with zero constant loss. -/
theorem prop_lower_bound_ekernel_to_homMultiplicity
    {E H W 𝒰 : Type} [Field E] [NumberField E]
    [Group H] [Fintype H]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    [NormedAddCommGroup 𝒰] [InnerProductSpace ℝ 𝒰]
    (ρE : Representation E H W) (ν : E →+* ℝ) (χ : H →* ℂˣ)
    {r : ℕ} (L_E : (Fin r × H → E) →ₗ[E] W)
    (hequiv : ∀ (g : H) (v : Fin r × H → E),
      ρE g (L_E v) = L_E (fun p => v (p.1, g⁻¹ * p.2)))
    (𝒪 : Subring E) (h𝒪_clear : HasIntDenominators 𝒪)
    (ζ : Fin r × H → 𝒰)
    (hgram : ∀ (i j : Fin r) (a b : H),
      inner ℝ (ζ (i, a)) (ζ (j, b)) = if i = j then ((χ (a⁻¹ * b) : ℂ)).re else 0)
    (c : Fin r → ℝ) (M : ℝ) (hc : ∀ i, M < (c i) ^ 2)
    (hrel : ∀ v : Fin r × H → 𝒪, L_E (fun p => (v p : E)) = 0 →
      ‖∑ i : Fin r, ∑ a : H, (c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2 ≤
        M * ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2) :
    r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) :=
  Proofs.prop_lower_bound_ekernel_to_homMultiplicity ρE ν χ L_E hequiv 𝒪 h𝒪_clear ζ hgram c M hc hrel

/-- **Proposition 6.4 (Real-Character `r`-Mark Quadratic-Twist Descent → `homMultiplicity`):**
For a real character `χ : H →* ℂˣ` (`∀ h, (χ h : ℂ) = 1 ∨ (χ h : ℂ) = -1`), an `r`-mark `E`-linear
map `L_E : (Fin r → E) →ₗ[E] W` landing in the `E`-rational `χ`-eigenspace, suborder `𝒪 ≤ E` with
`HasIntDenominators 𝒪`, orthonormal vectors `ζ : Fin r → 𝒰`, and the field-case Eq. (6.6) bound
on `ker L_E ∩ 𝒪^{Fin r}` with `∀ i, M < (c i)²`, deduces
`r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE)`. -/
theorem prop_lower_bound_real_char_rmark
    {E H W 𝒰 : Type} [Field E] [NumberField E] [Group H]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    [NormedAddCommGroup 𝒰] [InnerProductSpace ℝ 𝒰]
    (ρE : Representation E H W) (ν : E →+* ℝ) (χ : H →* ℂˣ)
    (hreal : ∀ h : H, (χ h : ℂ) = 1 ∨ (χ h : ℂ) = -1)
    {r : ℕ} (L_E : (Fin r → E) →ₗ[E] W)
    (heigen : ∀ (g : H) (w : Fin r → E),
      ((χ g : ℂ) = 1 → ρE g (L_E w) = L_E w) ∧
      ((χ g : ℂ) = -1 → ρE g (L_E w) = -L_E w))
    (𝒪 : Subring E) (h𝒪_clear : HasIntDenominators 𝒪)
    (ζ : Fin r → 𝒰)
    (hgram : ∀ i j : Fin r, inner ℝ (ζ i) (ζ j) = if i = j then 1 else 0)
    (c : Fin r → ℝ) (M : ℝ) (hc : ∀ i, M < (c i) ^ 2)
    (hrel : ∀ v : Fin r → 𝒪, L_E (fun i => (v i : E)) = 0 →
      ‖∑ i : Fin r, (c i * ν (v i : E)) • ζ i‖ ^ 2 ≤
        M * ∑ i : Fin r, ∑ τ : E →+* ℝ, |τ (v i : E)| ^ 2) :
    r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) :=
  Proofs.prop_lower_bound_real_char_rmark ρE ν χ hreal L_E heigen 𝒪 hclear_aux ζ hgram c M hc hrel
where
  hclear_aux := h𝒪_clear

/-- **Lemma 2.1(iv) (Global Iso-Invariance & Direct-Sum Multiplicativity from Dual Local Euler
Products):** For any entire family `L : FDRep ℂ G → (ℂ → ℂ)` agreeing on `Re s > 3/2` with a dual
local Euler product `HasEulerProduct D L`, proves `L ρ₁ = L ρ₂` (for `Nonempty (ρ₁ ≅ ρ₂)`) and
`L (prodFDRep ρ₁ ρ₂) = fun s => L ρ₁ s * L ρ₂ s` on all of `ℂ` via local Frobenius conjugacy,
block-diagonal determinants (`LinearMap.det_prodMap`), `HasProd.mul`/`HasProd.unique`, and
`AnalyticOnNhd.eq_of_eventuallyEq`. -/
theorem lem_euler_product_iso_and_prod
    {G : Type} [Group G] (D : LocalEulerData G) (L : FDRep ℂ G → (ℂ → ℂ))
    (hL_ana : ∀ ρ, AnalyticOnNhd ℂ (L ρ) Set.univ)
    (hL_euler : HasEulerProduct D L) :
    (∀ {ρ₁ ρ₂ : FDRep ℂ G}, Nonempty (ρ₁ ≅ ρ₂) → L ρ₁ = L ρ₂) ∧
    (∀ ρ₁ ρ₂ : FDRep ℂ G, L (prodFDRep ρ₁ ρ₂) = fun s => L ρ₁ s * L ρ₂ s) :=
  ⟨fun h => lFun_iso_of_eulerProduct D L hL_ana hL_euler h,
   fun ρ₁ ρ₂ => lFun_prod_of_eulerProduct D L hL_ana hL_euler ρ₁ ρ₂⟩

/-- **Theorem 2.4 Step 2 & Theorem 2.6(ii) (Global Character-Twist & Induced-Twist `L`-Invariance
from Dual Local Euler Products):** From `HasEulerProduct D L`, `AnalyticOnNhd ℂ (L ρ) Set.univ`,
and placewise inverse-shift `HasTwistedAut (D.localV v) (η⁻¹.comp (D.toG v))`, proves both
`L (oneDimFDRep (ψ * η)) = L (oneDimFDRep ψ)` and (via the projection formula)
`L (indSubgroupFDRep H (oneDimFDRep (χ * η.comp H.subtype))) = L (indSubgroupFDRep H (oneDimFDRep χ))`
on all of `ℂ`. -/
theorem lem_euler_product_twist_invariance
    {G : Type} [Group G] [Fintype G] (D : LocalEulerData G) (L : FDRep ℂ G → (ℂ → ℂ))
    (hL_ana : ∀ ρ, AnalyticOnNhd ℂ (L ρ) Set.univ)
    (hL_euler : HasEulerProduct D L)
    (η : G →* ℂˣ)
    (htw : ∀ v : D.Place, HasTwistedAut (D.localV v) (η⁻¹.comp (D.toG v))) :
    (∀ ψ : G →* ℂˣ, L (oneDimFDRep (ψ * η)) = L (oneDimFDRep ψ)) ∧
    (∀ (H : Subgroup G) (χ : H →* ℂˣ),
      L (indSubgroupFDRep H (oneDimFDRep (χ * η.comp H.subtype))) =
        L (indSubgroupFDRep H (oneDimFDRep χ))) :=
  ⟨fun ψ => lFun_oneDim_twist_eq_of_eulerProduct D L hL_ana hL_euler ψ η htw,
   fun H χ => lFun_ind_twist_eq_of_eulerProduct D L hL_ana hL_euler H χ η htw⟩

/-- **Theorem 2.4 Step 1 (Orthogonal Central-Idempotent Orbit Decomposition):**
Given a finite cyclic group `H`, `V : FDRep ℂ H`, and `numFactors` `H`-orbits of pairwise-orthogonal
idempotent projections `proj i : (H ⧸ stabSub i) → Module.End ℂ V` summing to `id` with
`H`-equivariance `h · proj i q v = proj i (h · q) (h · v)`, produces `stabSub i`-representations
`factor i` of dimension `finrank ℂ (LinearMap.range (proj i 1))` with
`V ≅ piFDRep fun i => indSubgroupFDRep (stabSub i) (factor i)`. -/
theorem cm_step1_idempotent_orbit_decomp
    {H : Type} [Group H] [Fintype H] [IsCyclic H]
    (V : FDRep ℂ H) (numFactors : ℕ) (stabSub : Fin numFactors → Subgroup H)
    (proj : (i : Fin numFactors) → (H ⧸ stabSub i) → Module.End ℂ V)
    (hproj_idem : ∀ i q, proj i q ∘ₗ proj i q = proj i q)
    (hproj_orth : ∀ i q j r, (i ≠ j ∨ ¬ HEq q r) → proj i q ∘ₗ proj j r = 0)
    (hproj_sum : (∑ i : Fin numFactors,
      letI : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
      letI : Fintype (H ⧸ stabSub i) := Fintype.ofFinite (H ⧸ stabSub i)
      ∑ q : H ⧸ stabSub i, proj i q) = LinearMap.id)
    (hproj_equiv : ∀ (h : H) (i : Fin numFactors) (q : H ⧸ stabSub i) (v : V),
      letI : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
      V.ρ h (proj i q v) = proj i ((h : H ⧸ stabSub i) * q) (V.ρ h v)) :
    ∃ factor : (i : Fin numFactors) → FDRep ℂ (stabSub i),
      (∀ i, Module.finrank ℂ (factor i) = Module.finrank ℂ (LinearMap.range (proj i 1))) ∧
      Nonempty (V ≅ piFDRep fun i : Fin numFactors => indSubgroupFDRep (stabSub i) (factor i)) :=
  ⟨fun i => idempotentRangeFDRep V (stabSub i) (proj i 1) (fun h v => by
      have : (stabSub i).Normal := Subgroup.normal_of_isMulCommutative (stabSub i)
      have h1 : ((h : H) : H ⧸ stabSub i) = 1 := (QuotientGroup.eq_one_iff (h : H)).mpr h.2
      simpa [h1] using hproj_equiv (h : H) i 1 v),
   fun _ => rfl,
   ⟨cm_step1_idempotent_orbit_iso V numFactors stabSub proj hproj_idem hproj_orth hproj_sum
     hproj_equiv⟩⟩

/-- **Theorem 2.4 Step 2 & Theorem 2.6(ii) `C = M` (Twisted Automorphisms from Endomorphism-Field
Actions on Pure Complex Modules):**
(i) Wires `cm_step2_character_shift_unit` (`z_η ∈ (ℂ ⊗_ℚ M)ˣ`) directly to `HasTwistedAut V (η ∘ φ)`
for ANY `V : FDRep ℂ D` carrying a `ℂ`-linear `D`-equivariant ring action of `ℂ ⊗_ℚ M` (no `ℚ`-form
assumed).
(ii) For ANY quadratic Galois extension `M / E` (`finrank E M = 2`) and `D`-semilinear `M`-ring
action on `V : FDRep ℂ D` (no `E`-form assumed), produces a quadratic character `δ : D →* ℂˣ`
(`δ^2 = 1`, `δ d = 1 ↔ cmAct d = 1`) and proves `HasTwistedAut V δ` via a skew unit `α ∈ Mˣ`. -/
theorem cm_step2_and_rm_cm_twisted_aut :
    (∀ {H₁ M₀ M D : Type} [Group H₁] [Fintype H₁] [IsCyclic H₁]
      [Field M₀] [NumberField M₀] [Field M] [NumberField M]
      [Algebra M₀ M] [IsGalois M₀ M] [Group D]
      (H₀ : Subgroup H₁)
      (_ : Module.finrank M₀ M = H₀.index)
      (act : H₁ →* (M ≃ₐ[M₀] M)) (_ : act.ker = H₀)
      (φ : D →* H₁) (V : FDRep ℂ D)
      (actAlg : TensorProduct ℚ ℂ M →+* Module.End ℂ V)
      (_ : ∀ (a : ℂ) (t : TensorProduct ℚ ℂ M) (v : V), actAlg (a • t) v = a • actAlg t v)
      (_ : ∀ (d : D) (t : TensorProduct ℚ ℂ M) (v : V),
        V.ρ d (actAlg t v) =
          actAlg (Algebra.TensorProduct.map (AlgHom.id ℚ ℂ)
            ((act (φ d)).toAlgHom.restrictScalars ℚ) t) (V.ρ d v))
      (η : QuotChars H₀),
      HasTwistedAut V (η.1.comp φ)) ∧
    (∀ {E M D : Type} [Field E] [Field M] [Algebra E M] [IsGalois E M] [Group D]
      (_ : Module.finrank E M = 2)
      (cmAct : D →* (M ≃ₐ[E] M))
      (V : FDRep ℂ D) (actM : M →+* Module.End ℂ V)
      (_ : ∀ (d : D) (x : M) (v : V), V.ρ d (actM x v) = actM (cmAct d x) (V.ρ d v)),
      ∃ δ : D →* ℂˣ,
        (∀ d, δ d ^ 2 = 1) ∧
        (∀ d, δ d = 1 ↔ cmAct d = 1) ∧
        HasTwistedAut V δ) :=
  ⟨fun H₀ hfin act hker φ V actAlg hsmul hequiv η =>
      cm_step2_hasTwistedAut_of_complexTensorAction H₀ hfin act hker φ V actAlg hsmul hequiv η,
   fun hdeg cmAct V actM hsemi =>
      ⟨quadCharOfAct hdeg cmAct,
       quadCharOfAct_sq hdeg cmAct,
       fun d => by
         classical
         simp only [quadCharOfAct, MonoidHom.coe_mk, OneHom.coe_mk]
         split_ifs with h1
         · simp [h1]
         · constructor
           · intro hneg; exact absurd (congrArg Units.val hneg) (by norm_num)
           · intro h1'; exact absurd h1' h1,
       rm_cm_branch_hasTwistedAut_of_ringAction hdeg cmAct V actM hsemi⟩⟩

/-! ### Additional Pure-Mathlib Section 2–6 Deductions (Step 3 CM Field, Local Artin / Mackey, RM Dichotomy, Calibration / Placewise Bracket, & Real Block Energy) -/

/-- **Theorem 2.4 Step 3 (Fixed Division Algebra → CM Field & Totally Real Subfield + `CyclicCMReductionData` Specialization)** (`thm:cm-cyclic-red`, `TeX 628–695`). -/
theorem cm_step3_rosati_and_fixed_division_cm_field :
    (∀ {M : Type} [Field M] [NumberField M] {e₀ g : ℕ} [NeZero e₀]
      (φ_mat : Matrix (Fin e₀) (Fin e₀) M ≃ₐ[M] Matrix (Fin e₀) (Fin e₀) M)
      (_ : ∀ X : Matrix (Fin e₀) (Fin e₀) M, φ_mat X = X → X ≠ 0 →
        ∃ Y : Matrix (Fin e₀) (Fin e₀) M, φ_mat Y = Y ∧ X * Y = 1 ∧ Y * X = 1)
      (dag : fixedSubalgebra φ_mat ≃ₐ[ℚ] fixedSubalgebra φ_mat)
      (hdag_inv : ∀ x, dag (dag x) = x)
      (φ_R : TensorProduct ℚ ℝ (fixedSubalgebra φ_mat) ≃ₐ[ℝ] (Fin g → ℂ))
      (_ : HasPositiveTraceInvolution (transportedRealInvolution dag hdag_inv φ_R)),
      ∃ (M' : Type) (_ : Field M') (_ : NumberField M') (_ : Algebra M M')
        (_ : IsScalarTower ℚ M M') (iso : fixedSubalgebra φ_mat ≃ₐ[M] M'),
        let dagM' : M' ≃ₐ[ℚ] M' :=
          (iso.restrictScalars ℚ).symm.trans (dag.trans (iso.restrictScalars ℚ))
        let E' := fixedSubfieldOfInvolution dagM'
        Module.finrank M M' = e₀ ∧
        (∀ (x : fixedSubalgebra φ_mat) (i : Fin g),
          φ_R (TensorProduct.tmul ℚ (1 : ℝ) (dag x)) i =
            star (φ_R (TensorProduct.tmul ℚ (1 : ℝ) x) i)) ∧
        NumberField.IsTotallyReal E' ∧ Module.finrank ℚ E' = g ∧
        NumberField.IsCMField M' ∧ Module.finrank E' M' = 2 ∧
        IsEmpty (M' →+* ℝ) ∧ (∃ x : M', dagM' x ≠ x) ∧
        (∀ σ : M' ≃ₐ[E'] M', σ = AlgEquiv.refl ∨ ∀ x : M', σ x = dagM' x)) ∧
    (∀ {H mwSpaceQ : Type} [Group H] [Fintype H] [IsCyclic H]
      [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
      {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
      (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH)
      (i : Fin D.numFactors) (j : Fin (D.numSplit i)),
      NumberField.IsTotallyReal (D.splitField i j) ∧
      Module.finrank ℚ (D.splitField i j) = D.splitRealDim i j ∧
      NumberField.IsCMField (D.splitCMField i j) ∧
      Module.finrank (D.splitField i j) (D.splitCMField i j) = 2 ∧
      IsEmpty (D.splitCMField i j →+* ℝ) ∧
      Module.finrank (D.centerField i) (D.splitCMField i j) = D.splitMatDeg i j) :=
  ⟨fun φ_mat hdiv dag hdag_inv φ_R hpos =>
      Proofs.cm_step3_fixed_division_algebra_is_cm_field φ_mat hdiv dag hdag_inv φ_R hpos,
   fun D i j => cyclicCMReductionData_step3_fields_proof D i j⟩

/-- **Lemma 2.1(iii)–(iv) (Basis-Free Cyclic Block Det, Local Place-Fiber Euler Identity, Global Artin Induction, & Finite-Product Factorization from Local Frobenius Blocks).** -/
theorem lem_local_artin_induction_and_products :
    (∀ (f : ℕ) [NeZero f] {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (T : Module.End ℂ U) (c : ℂ),
      LinearMap.det ((LinearMap.id : Module.End ℂ (Fin f → U)) - c • cyclicShiftEndo f T) =
        LinearMap.det ((LinearMap.id : Module.End ℂ U) - c ^ f • T)) ∧
    (∀ {ι G_tot : Type} [Fintype ι] [Group G_tot]
      (D_tot : LocalEulerData G_tot) (ρ_tot : FDRep ℂ G_tot) (L_tot : ℂ → ℂ)
      (_ : AnalyticOnNhd ℂ L_tot Set.univ)
      (_ : ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
        HasProd (fun v : D_tot.Place => localEulerFactor D_tot v ρ_tot s) (L_tot s))
      (G_i : ι → Type) [∀ i, Group (G_i i)]
      (D_i : ∀ i, LocalEulerData (G_i i)) (ρ_i : ∀ i, FDRep ℂ (G_i i)) (L_i : ι → ℂ → ℂ)
      (_ : ∀ i, AnalyticOnNhd ℂ (L_i i) Set.univ)
      (_ : ∀ (i : ι) (s : ℂ), (3 / 2 : ℝ) < s.re →
        HasProd (fun w : (D_i i).Place => localEulerFactor (D_i i) w (ρ_i i) s) (L_i i s))
      (_ : HasLocalBlockDecomp D_tot ρ_tot G_i D_i ρ_i),
      ∀ s : ℂ, L_tot s = ∏ i : ι, L_i i s) :=
  ⟨by intro f _ U _ _ _ T c; exact Proofs.det_id_sub_smul_cyclicShiftEndo f T c,
   fun D_tot ρ_tot L_tot ha he G_i _ D_i ρ_i L_i hai hei hblk =>
      Proofs.global_finite_product_of_hasLocalBlockDecomp D_tot ρ_tot L_tot ha he
        G_i D_i ρ_i L_i hai hei hblk⟩

/-- **Lemma 2.1(iii) (`TeX 357–367`, Dual/Projection Formula & Complete Mackey + Inertia-Orbit Local Euler Factor Identity for Arbitrary Local Weil Groups).** -/
theorem lem_local_artin_mackey_inertia :
    (∀ {G : Type} [Group G] [Fintype G] (H : Subgroup G) (τ : FDRep ℂ H),
      Nonempty (dualFDRep (indSubgroupFDRep H τ) ≅ indSubgroupFDRep H (dualFDRep τ))) ∧
    (∀ {G : Type} [Group G] [Fintype G] (H : Subgroup G) (V : FDRep ℂ G) (W : FDRep ℂ H),
      Nonempty (tensorFDRep V (indSubgroupFDRep H W) ≅
        indSubgroupFDRep H (tensorFDRep (resFDRep H.subtype V) W))) ∧
    (∀ {G ι : Type} [Group G] [Fintype G] [Fintype ι]
      (D_down : LocalEulerData G) (v : D_down.Place) (H : Subgroup G) (τ : FDRep ℂ H)
      (rep : ι → G)
      (_ : ∀ g : G, ∃! i : ι, ∃ h : H, ∃ d : D_down.Decomp v,
        g = (h : G) * rep i * D_down.toG v d)
      (f : ι → ℕ) [∀ i, NeZero (f i)]
      (Φ_w : ∀ i : ι, mackeySubgroup (D_down.toG v) H (rep i))
      (_ : ∀ (i : ι) (d : D_down.Decomp v),
        ∃! k : Fin (f i), ∃ h : mackeySubgroup (D_down.toG v) H (rep i),
          ∃ u : D_down.inertia v,
            d = (h : D_down.Decomp v) * (D_down.frob v) ^ k.val * (u : D_down.Decomp v))
      (_ : ∀ i : ι, ∃ u₀ : D_down.inertia v,
        (D_down.frob v) ^ (f i) =
          ((Φ_w i : mackeySubgroup (D_down.toG v) H (rep i)) : D_down.Decomp v) *
            (u₀ : D_down.Decomp v))
      (s : ℂ),
      localEulerFactor D_down v (indSubgroupFDRep H τ) s =
        ∏ i : ι,
          let D_i := mackeySubgroup (D_down.toG v) H (rep i)
          let U_i := tensorFDRep (resFDRep D_i.subtype (D_down.localV v))
            (mackeyConjFDRep (D_down.toG v) H (dualFDRep τ) (rep i))
          (LinearMap.det
            (LinearMap.id - ((D_down.q v ^ (f i) : ℝ) : ℂ) ^ (-s) •
              subFrobEndoOnInv (D_down.inertia v) D_i (Φ_w i) U_i))⁻¹) :=
  ⟨fun H τ => ⟨Proofs.dual_indSubgroupFDRep_iso H τ⟩,
   fun H V W => ⟨Proofs.tensor_indSubgroupFDRep_iso H V W⟩,
   fun D_down v H τ rep hm f _ Φ_w hc hr s =>
      Proofs.localEulerFactor_ind_mackey_eq D_down v H τ rep hm f Φ_w hc hr s⟩

/-- **Proposition 2.3 & Theorem 2.6(ii) (RM Dichotomy Assembly Wiring):** Derives the `C = E ∨ C = M` assembly branch directly from `prop_rm_dichotomy` on one unified centralizer `E`-algebra `C`. -/
theorem rm_dichotomy_assembly_wiring
    {E G W C : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    [Group G] [Fintype G] [AddCommGroup W] [Module E W] [FiniteDimensional E W]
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
            actC (centralizerAct ((eulerSigma σ).toG v d) x) (((eulerSigma σ).localV v).ρ d u))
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
        (_ : Module M W) (_ : IsScalarTower E M W) (_ : Module.finrank E M = 2)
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
                (lFunSigma σ (indSubgroupFDRep H (indSubgroupFDRep H₀ (oneDimFDRep ψ)))) 1))) :=
  Proofs.rm_dichotomy_to_assembly_branch ρE eulerSigma lFunSigma hL_ana hL_euler
    ι hι_inj hι_E centralizerAct hsemiW hlocalAct hprop64

/-- **Lemma 5.2 (`TeX 3037–3046`) & Lemma 6.1 (`TeX 3427–3441`) (Simplex Factorial Convolution & Row-Mask Bijection / Cardinality).** -/
theorem lem_calibration_simplex_and_row_crossing :
    (∀ (a b : ℕ) (R : ℝ),
      ∫ x in (0 : ℝ)..R, (x ^ a / (Nat.factorial a : ℝ)) * ((R - x) ^ b / (Nat.factorial b : ℝ)) =
        R ^ (a + b + 1) / (Nat.factorial (a + b + 1) : ℝ)) ∧
    (∀ {J H : Type} [Group J] [CommGroup H] (π : J →* H) (f_v : J) (σ_w a : H),
      π f_v = σ_w →
      Set.BijOn (fun k => f_v * k) { k : J | π k = (σ_w * a)⁻¹ } { k : J | π k = a⁻¹ } ∧
      (σ_w = a⁻¹ → σ_w * a = 1)) ∧
    (∀ {J H : Type} [Group J] [Group H] [Fintype J] [Fintype H] [DecidableEq H]
      (π : J →* H), Function.Surjective π → ∀ a : H,
      (Finset.univ.filter fun k : J => π k = a⁻¹).card * Fintype.card H = Fintype.card J) :=
  ⟨fun a b R => Proofs.lem_calibration_simplex_convolution a b R,
   fun π f_v σ_w a h => Proofs.lem_rm_row_crossing_pullback π f_v σ_w a h,
   fun π h a => Proofs.lem_rm_row_mask_card π h a⟩

/-- **Proposition 6.3 (`TeX 3655–3727`, Constructive Displayed Scalar Parameter & `l₀²`-Minor Relative-Gap Theorem).** -/
theorem prop_rm_placewise_bracket_params
    {g l₀ n N : ℕ} (hl₀ : 0 < l₀) (hn : 0 < n) (hN : 0 < N)
    {κ a₀ a₁ D₁ p lam₀ : ℝ}
    (hκ : 0 < κ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hD₁ : 0 < D₁) (hp : 1 < p) (hlam₀ : 0 < lam₀) :
    let Φ : ℝ → ℝ := fun x => x ^ g / ((Nat.factorial g : ℝ) * κ)
    ∃ (c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ : ℝ),
      0 < c_star ∧ 0 < ξ ∧ 0 < t ∧ 0 < γ ∧ 0 < δ' ∧ δ' < 1 / 20 ∧
      0 < β ∧ 0 < α ∧ 0 < ε ∧ 0 < ℓ ∧ 0 < h' ∧ h' < ℓ ∧ 0 < ρ ∧ 1 < Q₀ ∧
      t < c_star / 12 ∧ (l₀ : ℝ) * a₁ * c_star < 1 ∧
      (l₀ : ℝ) ^ 2 * c_star + 2 * ξ + 2 * t < 1 / 10 ∧
      a₁ * ((l₀ : ℝ) ^ 2 * c_star + t) < 1 / 4 ∧
      (1 - γ) * Φ t ≤ Φ ((1 - δ') * t) ∧
      ((1 + γ) / (1 - γ)) * Φ ((1 + 5 * δ') * t) ≤ (1 + 5 * γ) * Φ t ∧
      2 * β / a₀ < δ' * t / 4 ∧ α < γ ^ 2 * Φ t / 100 ∧
      ε * (1 + 4 / β) < min (α / 100) (β / 4) ∧
      Real.exp ℓ - 1 < α * ((1 / 2) * Φ (β / a₀)) / 100 ∧
      h' * Real.log p < 1 / 4 ∧ ρ < min t (γ * h') ∧
      (∀ q : ℝ, Q₀ < q → 2 * (n : ℝ) * (N : ℝ) * D₁ / (ρ * Real.log q) < γ * Φ t) ∧
      (l₀ : ℝ) ^ 2 * (1 - ((1 - 11 * γ) * Φ t - α / 10) / ((1 + 5 * γ) * Φ t)) < lam₀ :=
  Proofs.prop_rm_placewise_bracket_parameters hl₀ hn hN hκ ha₀ ha₁ hD₁ hp hlam₀

/-- **Section 4.3 (Step Toward `Eq. (4.1)`, `TeX 2008–2040`) & Lemma 3.3(iii) Finite Orbit-Cycle Average (`TeX 1035–1038`).** -/
theorem sec4_convolution_idempotent_and_orbit_avg :
    (∀ {K : Type} [Group K] [Fintype K] (J : Subgroup K) (γ χ : J →* ℂˣ),
      γ * χ ≠ (γ * χ)⁻¹ → γ * χ⁻¹ ≠ (γ * χ⁻¹)⁻¹ → γ ≠ γ⁻¹ →
      letI := Classical.decEq (J →* ℂˣ)
      let d : ℕ := if χ = χ⁻¹ then 1 else 2
      let e : K → ℝ := elemRealProj J γ χ d
      groupStar e = e ∧ groupConv e e = e ∧
      (∀ a b : K, ∑ k : K, e (a * k * b) = 0) ∧
      (∀ c : K, ((Fintype.card K : ℝ)⁻¹) * ∑ k : K, e k * e (k * c) = e c)) ∧
    (∀ {K : Type} [Group K] [Fintype K] {m : ℕ}
      (J : Subgroup K) (χ : J →* ℂˣ) (ρ : J →* Matrix (Fin m) (Fin m) ℂ),
      (∀ k : J, Matrix.conjTranspose (ρ k) * ρ k = 1) →
      ∀ (Φ : K) (j : ℕ)
        [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K ⧸ J)))],
      ((Fintype.card K : ℂ)⁻¹) * ((Fintype.card K : ℂ)⁻¹) *
          ∑ k : K, ∑ l : K,
            Matrix.trace (Matrix.conjTranspose (subgroupMatrixExt J χ ρ k) *
              subgroupMatrixExt J χ ρ (k * (l⁻¹ * Φ ^ j * l))) =
        ((J.index : ℂ) ^ 2)⁻¹ *
          ∑ ω : Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K ⧸ J)),
            let q₀ : K ⧸ J := Quotient.out ω
            let fω : ℕ := cosetOrbitLen J Φ q₀
            if fω ∣ j then
              (fω : ℂ) * (χ (cosetReturnFrob J Φ q₀ ^ (j / fω)) : ℂ) *
                Matrix.trace (ρ (cosetReturnFrob J Φ q₀ ^ (j / fω)))
            else 0) ∧
    (∀ {K : Type} [Group K] [Fintype K] (J : Subgroup K) (γ χ : J →* ℂˣ)
      (d : ℕ) (Φ : K) (j : ℕ)
      [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K ⧸ J)))],
      ((Fintype.card K : ℝ)⁻¹) * ∑ l : K, elemRealProj J γ χ d (l⁻¹ * Φ ^ j * l) =
        ∑ ω : Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K ⧸ J)),
          let q₀ : K ⧸ J := Quotient.out ω
          let fω : ℕ := cosetOrbitLen J Φ q₀
          if fω ∣ j then
            (fω : ℝ) * (d : ℝ) * (2 * (γ (cosetReturnFrob J Φ q₀ ^ (j / fω)) : ℂ).re) *
              (χ (cosetReturnFrob J Φ q₀ ^ (j / fω)) : ℂ).re
          else 0) :=
  ⟨fun J γ χ h1 h2 h3 => Proofs.sec4_elem_real_idempotent J γ χ h1 h2 h3,
   fun J χ ρ hu Φ j => Proofs.lem_prime_sums_orbit_cycle_sum J χ ρ hu Φ j,
   fun J γ χ d Φ j => Proofs.sec4_elem_real_proj_conj_avg J γ χ d Φ j⟩

/-- **Section 4.3 (`Eq. (4.2)` Tracial Energy Form on `ℝ/ℂ/ℍ` Block Products & Quaternion Anticommuting Units `⋆`-Inclusion, `TeX 2060–2088`).** -/
theorem sec4_tracial_energy_and_quaternion_block :
    (∀ {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G]
      (q : ι → ℕ) (_ : ∀ s, 0 < q s)
      (D : ι → Type) [∀ s, Ring (D s)] [∀ s, StarRing (D s)] [∀ s, Algebra ℝ (D s)]
      [∀ s, HasRealPartStar (D s)]
      (T : G →* (∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s))ˣ)
      (_ : ∀ g : G, star ((T g : _) : ∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)) =
        ((T g⁻¹ : _) : ∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)))
      (_ : Submodule.span ℝ (Set.range (fun g : G =>
        ((T g : _) : ∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)))) = ⊤)
      (B : (∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)) →ₗ[ℝ]
           (∀ s, Matrix (Fin (q s)) (Fin (q s)) (D s)) →ₗ[ℝ] ℝ),
      (∀ X Y, B X Y = B Y X) → (∀ X, 0 ≤ B X X) →
      (∀ (g : G) X Y, B ((T g : _) * X) ((T g : _) * Y) = B X Y) →
      (∀ (g : G) X Y, B (X * (T g : _)) (Y * (T g : _)) = B X Y) →
      (∀ s : ι, 0 ≤ B (Pi.single s 1) (Pi.single s 1)) ∧
      ∀ X Y, B X Y = ∑ s : ι, B (Pi.single s 1) (Pi.single s 1) *
        matNormRealTrace (Matrix.conjTranspose (X s) * Y s)) ∧
    (∀ {U S : Type} [Group U] [Ring S] [StarRing S] [Algebra ℝ S] [StarModule ℝ S]
      (T : Subgroup U) (T_S : U →* Sˣ)
      (_ : ∀ u : U, star ((T_S u : Sˣ) : S) = ((T_S u⁻¹ : Sˣ) : S))
      (lam : T →* ℂˣ) (t : T) (_ : (lam t : ℂ) = Complex.I)
      (_ : ∀ t' : T, ((T_S (t' : U) : Sˣ) : S) =
        (lam t' : ℂ).re • (1 : S) + (lam t' : ℂ).im • ((T_S (t : U) : Sˣ) : S))
      (c : U) (_ : c * (t : U) * c⁻¹ = ((t⁻¹ : T) : U))
      (hc2_mem : c * c ∈ T) (_ : (lam ⟨c * c, hc2_mem⟩ : ℂ) = -1),
      ∃ ι : Quaternion ℝ →ₐ[ℝ] S,
        ι ⟨0, 1, 0, 0⟩ = ((T_S (t : U) : Sˣ) : S) ∧
        ι ⟨0, 0, 1, 0⟩ = ((T_S c : Sˣ) : S) ∧
        (∀ q : Quaternion ℝ, ι (star q) = star (ι q)) ∧
        (∀ t' : T, ((T_S (t' : U) : Sˣ) : S) = ι ⟨(lam t' : ℂ).re, (lam t' : ℂ).im, 0, 0⟩) ∧
        (Nontrivial S → Function.Injective ι)) :=
  ⟨fun q hq D _ _ _ _ T hu hs B hsym hpsd hl hr =>
      Proofs.sec4_tracial_form_of_group_invariance q hq D T hu hs B hsym hpsd hl hr,
   fun T T_S hu lam t hlt hw c hc hc2 hl2 =>
      Proofs.sec4_block_quaternion_star_inclusion T T_S hu lam t hlt hw c hc hc2 hl2⟩

/-- **Lemma 4.6 (`sc:trace`, `Eq. (4.5)`, `TeX 2690–2715`) Compressed-Trace Quotient-by-Radical Isometry (Full Finite-Group Model + `d = 4b` `α`-Specialization).** -/
theorem lem_compressed_trace_radical_quotient_eq :
    (∀ {U : Type} [Group U] [Fintype U] {d : ℕ}
      (M : U → U → Matrix (Fin d) (Fin d) ℝ),
      (∀ u v, Matrix.transpose (M u v) = M v u) →
      (∀ f : U → (Fin d → ℝ), 0 ≤ blockGramForm M f f) →
      (∀ u v g : U, M (u * g) (v * g) = M u v) → M 1 1 = 1 →
      ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
        (_ : FiniteDimensional ℝ W) (V_S : Submodule ℝ W)
        (e₀ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] V_S) (R : U → (W ≃ₗᵢ[ℝ] W)),
        R 1 = LinearIsometryEquiv.refl ℝ W ∧
        (∀ g₁ g₂ : U, R (g₁ * g₂) = (R g₁).trans (R g₂)) ∧
        (⨆ u : U, V_S.map (R u).toLinearMap) = ⊤ ∧
        (∀ (u : U) (x y : EuclideanSpace ℝ (Fin d)),
          inner ℝ (e₀ x : W) (R u (e₀ y : W)) = dotProduct x.ofLp ((M 1 u).mulVec y.ofLp)) ∧
        (∀ (u : U) (y : EuclideanSpace ℝ (Fin d)),
          (e₀.symm (V_S.orthogonalProjectionOnto (R u (e₀ y : W)))).ofLp = (M 1 u).mulVec y.ofLp) ∧
        (∀ u : U,
          LinearMap.trace ℝ V_S
            (V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ (R u).toLinearMap ∘ₗ V_S.subtype) =
            Matrix.trace (M 1 u)) ∧
        (∀ u : U, Matrix.trace (M 1 u⁻¹) = Matrix.trace (M 1 u)) ∧
        (∀ g : U, Matrix.trace (M 1 g) = (d : ℝ) →
          M 1 g = 1 ∧ ∀ v : V_S, R g (v : W) = (v : W)) ∧
        (∀ (N : Subgroup U) [N.Normal],
          (∀ h ∈ N, Matrix.trace (M 1 h) = (d : ℝ)) → ∀ h ∈ N, ∀ w : W, R h w = w) ∧
        (∀ (T : Subgroup U) [Fintype (U ⧸ T)] (rep : U ⧸ T → U) (a : U),
          let avgOp : W →ₗ[ℝ] W :=
            ((2 * (T.index : ℝ))⁻¹) •
              ∑ q : U ⧸ T,
                ((R (rep q * a * (rep q)⁻¹)).toLinearMap +
                 (R (rep q * a⁻¹ * (rep q)⁻¹)).toLinearMap)
          ((d : ℝ)⁻¹) * LinearMap.trace ℝ V_S
              (V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ avgOp ∘ₗ V_S.subtype) =
            ((d : ℝ)⁻¹) * ((2 * (T.index : ℝ))⁻¹) *
              ∑ q : U ⧸ T,
                (Matrix.trace (M 1 (rep q * a * (rep q)⁻¹)) +
                 Matrix.trace (M 1 (rep q * a⁻¹ * (rep q)⁻¹))))) ∧
    (∀ {U : Type} [Group U] [Fintype U] {b : ℕ}, 0 < b →
      ∀ (M : U → U → Matrix (Fin (4 * b)) (Fin (4 * b)) ℝ),
      (∀ u v, Matrix.transpose (M u v) = M v u) →
      (∀ f : U → (Fin (4 * b) → ℝ), 0 ≤ blockGramForm M f f) →
      (∀ u v g : U, M (u * g) (v * g) = M u v) → M 1 1 = 1 →
      ∀ (T : Subgroup U) [Fintype (U ⧸ T)] (rep : U ⧸ T → U) (a : U) (α : ℝ),
      ((2 * (T.index : ℝ))⁻¹) *
        ∑ q : U ⧸ T,
          (Matrix.trace (M 1 (rep q * a * (rep q)⁻¹)) +
           Matrix.trace (M 1 (rep q * a⁻¹ * (rep q)⁻¹))) = (4 * b : ℝ) * α →
      ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
        (_ : FiniteDimensional ℝ W) (V_S : Submodule ℝ W)
        (_ : EuclideanSpace ℝ (Fin (4 * b)) ≃ₗᵢ[ℝ] V_S) (R : U → (W ≃ₗᵢ[ℝ] W)),
        R 1 = LinearIsometryEquiv.refl ℝ W ∧
        (∀ g₁ g₂ : U, R (g₁ * g₂) = (R g₁).trans (R g₂)) ∧
        ((4 * b : ℝ)⁻¹) * LinearMap.trace ℝ V_S
          (V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ
            (((2 * (T.index : ℝ))⁻¹) •
              ∑ q : U ⧸ T,
                ((R (rep q * a * (rep q)⁻¹)).toLinearMap +
                 (R (rep q * a⁻¹ * (rep q)⁻¹)).toLinearMap)) ∘ₗ
            V_S.subtype) = α) :=
  ⟨fun M hs hp ht h1 => Proofs.lem_compressed_trace_radical_quotient M hs hp ht h1,
   fun hb M hs hp ht h1 T _ rep a α hev =>
      Proofs.lem_compressed_trace_eq_alpha hb M hs hp ht h1 T rep a α hev⟩

/-! ### Pure-Mathlib Section 3–6 Core & Blocks 1–5 Interface Closure (Declarations 56–68) -/

/-- **Section 4.1 (`Lemma 4.1`, `sc:action`, `TeX 1835–1860`):**
Choquet level-set characterization, subadditivity, charged `L(w Z) ≤ L(Z) + M L(w)`, and
uncharged class-event weight & convex interpolation bounds. -/
theorem sec4_choquet_submodular_and_class_bounds
    {α : Type*} [Fintype α] [DecidableEq α] {c : Finset α → ℝ} (hc : IsSubmodularCost c) :
    (∀ (Z : α → ℝ) (π : Fin (Fintype.card α) ≃ α), Antitone (Z ∘ π) →
      choquetIntegral c Z =
        ∑ k : Fin (Fintype.card α), choquetGap Z π k * c (choquetPrefixSet π (k.1 + 1))) ∧
    (∀ Z₁ Z₂ : α → ℝ,
      choquetIntegral c (fun a => Z₁ a + Z₂ a) ≤ choquetIntegral c Z₁ + choquetIntegral c Z₂) ∧
    (∀ (Z w : α → ℝ) (M : ℝ),
      (∀ a, 0 ≤ Z a) → (∀ a, Z a ≤ M) → 0 ≤ M → (∀ a, 0 ≤ w a) → (∀ a, w a ≤ 1) →
      choquetIntegral c (fun a => w a * Z a) ≤ choquetIntegral c Z + M * choquetIntegral c w) ∧
    (∀ (Z w : α → ℝ), (∀ a, 0 ≤ Z a) → (∀ a, 0 ≤ w a) → (∀ a, w a ≤ 1) →
      (∀ r : ℝ, let A := Finset.univ.filter fun a : α => r < w a; c A + c Aᶜ = c Finset.univ) →
      choquetIntegral c (fun a => w a * Z a) ≤ choquetIntegral c Z) ∧
    (∀ {ι : Type*} [Fintype ι] (w Z : ι → α → ℝ),
      (∀ v a, 0 ≤ Z v a) → (∀ v a, 0 ≤ w v a) → (∀ v a, w v a ≤ 1) →
      (∀ v (r : ℝ), let A := Finset.univ.filter fun a : α => r < w v a;
        c A + c Aᶜ = c Finset.univ) →
      choquetIntegral c (fun a => ∑ v : ι, w v a * Z v a) ≤ ∑ v : ι, choquetIntegral c (Z v)) :=
  Proofs.sec4_choquet_submodular_and_class_bounds_proof hc

/-- **Sections 5.1–5.3 (`Eq. (5.1)`, `Lemmas 5.2–5.3`, `TeX 2974–3155`):**
Lattice submodular mask bound, vertical calibration det `b n`, rank-1 domination rigidity,
ambient ratio, and saturated-quotient / primal-dual retention bound. -/
theorem sec5_calibration_and_retention_bounds :
    (∀ {L : Type*} [Lattice L] (f : L → ℝ),
      (∀ X, 0 ≤ f X) → (∀ X Y, f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y) →
      ∀ X M : L, f (X ⊓ M) ≤ f X + f M - f (X ⊔ M) ∧ f (X ⊓ M) ≤ f X + f M) ∧
    (∀ (n b s : ℝ), s ^ 2 = 1 →
      Matrix.det (n • Matrix.vecMulVec ![1, s] ![1, s] + b • Matrix.vecMulVec ![1, 0] ![1, 0]) =
        b * n) ∧
    (∀ (ϱ : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ), P 0 1 = P 1 0 →
      (∀ v : Fin 2 → ℝ, 0 ≤ dotProduct v (P.mulVec v)) →
      (∀ v : Fin 2 → ℝ,
        dotProduct v (P.mulVec v) ≤ dotProduct v ((calibrationRank1Matrix ϱ).mulVec v)) →
      P.mulVec ![1, -ϱ] = 0 ∧ P = P 1 1 • calibrationRank1Matrix ϱ ∧
      (P 1 1 = 1 → ∀ a c : ℝ, dotProduct ![a, c] (P.mulVec ![a, c]) = (ϱ * a + c) ^ 2)) ∧
    (∀ (f_new f_old n K_passive a c b β δ : ℝ),
      f_new ≤ n * f_old → 0 < K_passive → 0 < a → 0 < c → 0 < b + β → 0 < c + δ →
      f_new / (K_passive * (a * c)) ≤
        (n * (b + β) * (c + δ) / (a * c)) * (f_old / (K_passive * ((b + β) * (c + δ))))) ∧
    (∀ (degS degS' degL degL' degQ degQ' degDual degDual' A B : ℝ),
      degQ = degS - degL → degQ' = degS' - degL' → degS' = degS → degL ≤ degL' →
      -degDual = degQ → -degDual' = degQ' → 0 < A → (-degDual) / A ≤ B →
      degQ' ≤ degQ ∧ (-degDual') / A ≤ B) :=
  Proofs.sec5_calibration_and_retention_bounds_proof

/-- **Section 4.4 (`Lemma 4.3`, `sc:volume`, `TeX 2170–2269`):**
Schur block-probe det, probe germ derivative, rank-1 `det` + `iteratedDeriv` `fallingFact` →
`α ∈ ℕ₊`, Gronwall zero-propagation, and column-attachment PD splitting. -/
theorem lem_block_volume_germ_and_gronwall :
    (∀ {m q : ℕ} (u : Fin m → ℝ) (D : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin m) (Fin q) ℝ)
        (v t b : ℝ), 1 + v * t / b ≠ 0 →
      Matrix.det (Matrix.fromBlocks (1 + Matrix.diagonal u * D) (Matrix.diagonal u * X)
          (v • Xᵀ) ((1 + v * t / b) • (1 : Matrix (Fin q) (Fin q) ℝ))) =
        (1 + v * t / b) ^ q *
          Matrix.det (1 + Matrix.diagonal u * (D - (v / (1 + v * t / b)) • (X * Xᵀ)))) ∧
    (∀ {ι : Type*} (F : Matrix ι ι ℝ → ℝ) (D H : Matrix ι ι ℝ) (t b dH : ℝ), b ≠ 0 →
      HasDerivAt (fun s : ℝ => F (D - s • H)) (-dH) 0 →
      HasDerivAt (fun v : ℝ => (1 + v * t / b) ^ b * F (D - (v / (1 + v * t / b)) • H))
        (t * F D - dH) 0) ∧
    (∀ {m : ℕ} (u : Fin m → ℝ),
      Matrix.det (1 + Matrix.diagonal u * Matrix.of (fun _ _ : Fin m => (1 : ℝ))) =
        1 + ∑ i : Fin m, u i) ∧
    (∀ (α : ℝ) (m : ℕ), iteratedDeriv m (fun x : ℝ => (1 + x) ^ α) 0 = fallingFact α m) ∧
    (∀ (α : ℝ), 0 < α → (∀ m : ℕ, 0 ≤ iteratedDeriv m (fun x : ℝ => (1 + x) ^ α) 0) →
      ∃ k : ℕ, 0 < k ∧ α = (k : ℝ)) ∧
    (∀ (g : ℝ → ℝ) (a b C : ℝ), a ≤ b →
      ContinuousOn g (Set.Icc a b) → DifferentiableOn ℝ g (Set.Ioo a b) →
      (∀ s ∈ Set.Icc a b, 0 ≤ g s) → g a = 0 → (∀ s ∈ Set.Ioo a b, deriv g s ≤ C * g s) →
      ∀ s ∈ Set.Icc a b, g s = 0) ∧
    (∀ {m q : ℕ} (A : Matrix (Fin m × Fin q) (Fin m × Fin q) ℝ)
        (C : Fin m → Matrix (Fin q) (Fin q) ℝ) (δ u lam₀ : ℝ),
      0 < δ → (∀ x, lam₀ * dotProduct x x ≤ dotProduct x (A.mulVec x)) →
      δ < lam₀ → δ⁻¹ * ∑ i : Fin m, ∑ r : Fin q, ∑ s : Fin q, (C i r s) ^ 2 < u →
      let C_col : Matrix (Fin m × Fin q) (Fin q) ℝ := Matrix.of fun p j => C p.1 p.2 j
      ∀ w : (Fin m × Fin q) ⊕ Fin q → ℝ, w ≠ 0 →
        0 < dotProduct w ((Matrix.fromBlocks A C_col C_colᵀ (u • 1)).mulVec w)) :=
  Proofs.lem_block_volume_germ_and_gronwall_proof

/-- **Section 4.4 (`Lemma 4.5`, `sc:probe-lemma`, `TeX 2453–2456`, `2515–2526`):**
Two-presentation Schur limit `1 - (2/(1+s)) R_j R_jᵀ → X⁻¹` and collected-residual cross-term
cancellation, conditional pivot `r' ε / (r' + ε)`, covariance increment `r'⁻¹ C Cᵀ`, and det
scaling `(r')^{-(b d)}`. -/
theorem lem_probe_presentation_and_residual :
    (∀ {n k : ℕ} (R_j : Matrix (Fin n) (Fin k) ℝ) (X_inv : Matrix (Fin n) (Fin n) ℝ),
      R_j * R_jᵀ = 1 - X_inv →
      (∀ s : ℝ, 1 + s ≠ 0 →
        (1 : Matrix (Fin n) (Fin n) ℝ) - (2 / (1 + s)) • (R_j * R_jᵀ) =
          X_inv + ((s - 1) / (1 + s)) • (1 - X_inv)) ∧
      (∀ a b : Fin n, Filter.Tendsto (fun s : ℝ =>
          ((1 : Matrix (Fin n) (Fin n) ℝ) - (2 / (1 + s)) • (R_j * R_jᵀ)) a b)
        (nhds 1) (nhds (X_inv a b)))) ∧
    (∀ {p q : ℕ}, 0 < q → ∀ (b d : ℕ) (δ : ℝ), δ ≠ 0 → 0 < 1 - δ ^ 2 →
      ∀ (C : Matrix (Fin p) (Fin q) ℝ) (U_N : Matrix (Fin q) (Fin q) ℝ),
        let ε : ℝ := δ ^ 2; let r' : ℝ := 1 - ε
        (r' + ε) - r' * r'⁻¹ * r' = ε ∧ r' - r' * (r' + ε)⁻¹ * r' = r' * ε / (r' + ε) ∧
        C * U_Nᵀ + (r'⁻¹ : ℝ) • (C * ((-r') • U_Nᵀ)) = 0 ∧
        C * (r'⁻¹ • (1 : Matrix (Fin q) (Fin q) ℝ)) * Cᵀ = r'⁻¹ • (C * Cᵀ) ∧
        ((Matrix.det (r' • (1 : Matrix (Fin q) (Fin q) ℝ))) ^ ((b : ℝ) / (q : ℝ))) ^ (-(d : ℝ)) =
          r' ^ (-((b : ℝ) * (d : ℝ)))) :=
  Proofs.lem_probe_presentation_and_residual_proof

/-- **Section 4.5 (`sc:count`, `Eq. (4.6)` `sc:gram`, `TeX 2796–2858`):**
Central idempotent `L²` norm, block dim lower bound, and `E_+` real & complex orthonormal
direction extraction proving BOTH equivariance and the Gram law `Eq. (4.6)`. -/
theorem sec4_direction_extraction_eq46 :
    (∀ {U : Type*} [Group U] [Fintype U] (s : ℝ), s ≠ 0 →
      ∀ (τ : U → ℝ), τ 1 = 1 → (∀ u : U, s * τ u⁻¹ = s * τ u) →
      (∀ x : U, ((Fintype.card U : ℝ)⁻¹) * ∑ y : U, (s * τ y) * (s * τ (y⁻¹ * x)) = s * τ x) →
      s * (((Fintype.card U : ℝ)⁻¹) * ∑ u : U, (τ u) ^ 2) = 1) ∧
    (∀ {ι : Type*} [Fintype ι] (dimW b τ : ι → ℝ),
      (∀ i, 0 ≤ τ i) → (∀ i, 4 * b i ≤ dimW i) →
      4 * ∑ i : ι, b i * τ i ≤ ∑ i : ι, dimW i * τ i) ∧
    (∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
        (L_i L_j I_op : W →ₗᵢ[ℝ] W),
      (∀ w, L_i (L_i w) = -w) → (∀ w, L_j (L_j w) = -w) →
      (∀ w, L_j (L_i w) = -(L_i (L_j w))) → (∀ w, I_op (I_op w) = -w) →
      (∀ w, L_i (I_op w) = I_op (L_i w)) → (∀ w, L_j (I_op w) = I_op (L_j w)) →
      let cSmul : ℂ → W → W := fun z w => z.re • w + z.im • L_i w
      let E_plus : Submodule ℝ W :=
        LinearMap.ker (-(L_i.toLinearMap ∘ₗ I_op.toLinearMap) - LinearMap.id)
      ∃ dC : ℕ, (∀ w ∈ E_plus, L_i w ∈ E_plus) ∧
        2 * dC = Module.finrank ℝ E_plus ∧ 4 * dC = Module.finrank ℝ W ∧
        (∀ r : ℕ, r ≤ Module.finrank ℝ E_plus → ∃ ξ : Fin r → E_plus,
          (∀ i j : Fin r, inner ℝ (ξ i : W) (ξ j : W) = if i = j then 1 else 0) ∧
          (∀ {H J : Type*} [Group H] [Fintype H] [Group J]
              (π : J →* H) (γ : J →* ℂˣ) (χ : H →* ℂˣ)
              (_ : ∀ a : H, (χ a : ℂ) = 1 ∨ (χ a : ℂ) = -1) (R : J → W → W)
              (_ : ∀ (i : Fin r) (k : J),
                R k (ξ i : W) = cSmul ((γ k : ℂ) * (χ (π k) : ℂ)) (ξ i : W)),
            let ζ : Fin r → H → W := fun i a => cSmul ((χ a : ℂ)⁻¹) (ξ i : W)
            (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ → R k (ξ i : W) = cSmul (γ k : ℂ) (ζ i a)) ∧
            (∀ (i j : Fin r) (a b : H),
              inner ℝ (ζ i a) (ζ j b) = if i = j then (χ (a⁻¹ * b) : ℂ).re else 0))) ∧
        (∀ r : ℕ, r ≤ dC → ∃ ξ : Fin r → E_plus,
          (∀ (i j : Fin r) (z₁ z₂ : ℂ),
            inner ℝ (cSmul z₁ (ξ i : W)) (cSmul z₂ (ξ j : W)) =
              if i = j then (z₁ * star z₂).re else 0) ∧
          (∀ {H J : Type*} [Group H] [Fintype H] [Group J]
              (π : J →* H) (γ : J →* ℂˣ) (χ : H →* ℂˣ)
              (χ_i : Fin r → (H →* ℂˣ)) (_ : ∀ i, χ_i i = χ ∨ χ_i i = χ⁻¹) (R : J → W → W)
              (_ : ∀ (i : Fin r) (k : J),
                R k (ξ i : W) = cSmul ((γ k : ℂ) * (χ_i i (π k) : ℂ)) (ξ i : W)),
            let ζ : Fin r → H → W := fun i a => cSmul ((χ_i i a : ℂ)⁻¹) (ξ i : W)
            (∀ (i : Fin r) (k : J) (a : H), π k = a⁻¹ → R k (ξ i : W) = cSmul (γ k : ℂ) (ζ i a)) ∧
            (∀ (i j : Fin r) (a b : H),
              inner ℝ (ζ i a) (ζ j b) = if i = j then (χ (a⁻¹ * b) : ℂ).re else 0)))) :=
  Proofs.sec4_direction_extraction_eq46_proof

/-- **Sections 4.2, 4.4, 4.5 (`Lemmas 4.2, 4.4, 4.7`):**
CM trace polarization & `j S¹` squaring to `-1`, spreading isometry Schur det, resolvent
derivative `D_j'(s) = -A_j G_s^{-2} A_jᵀ`, Jacobi `log det` derivative & telescoping, and
real-multiplier cosine translate `2 n cos θ = c`. -/
theorem lem_lift_spreading_and_joint_cosine :
    (∀ {K M : Type*} [Field K] [Field M] [Algebra K M], (2 : K) ≠ 0 →
      ∀ (conjM : M ≃ₐ[K] M), (∀ x, conjM (conjM x) = x) → ∀ (δ : M), conjM δ = -δ →
      let ω : M → M → K := fun x y => Algebra.trace K M (δ * x * conjM y)
      (∀ x y, ω y x = -ω x y) ∧ (∀ x, ω x x = 0) ∧ (∀ x y, ω (conjM x) (conjM y) = -ω x y)) ∧
    (∀ (a b u v : ℝ), a ^ 2 + b ^ 2 = 1 →
      let q : Quaternion ℝ := (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨a, b, 0, 0⟩
      q * q = -1 ∧ q⁻¹ = -q ∧ q * (⟨u, v, 0, 0⟩ : Quaternion ℝ) * q⁻¹ = ⟨u, -v, 0, 0⟩) ∧
    (∀ {m n r : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (B' : Matrix (Fin m) (Fin r) ℝ)
        (C : Matrix (Fin r) (Fin r) ℝ), IsUnit C.det →
      ∀ (U0 : Matrix (Fin n) (Fin r) ℝ), U0ᵀ * U0 = 1 →
      (Matrix.fromBlocks D (B' * U0ᵀ) (U0 * B'ᵀ) (1 + U0 * (C - 1) * U0ᵀ)).det =
        C.det * (D - B' * C⁻¹ * B'ᵀ).det) ∧
    (∀ {m r : ℕ} (K0 : Matrix (Fin r) (Fin r) ℝ) (D0 : Matrix (Fin m) (Fin m) ℝ)
        (A : Matrix (Fin m) (Fin r) ℝ) (s : ℝ), IsUnit (1 + s • K0).det →
      let Gs := 1 + s • K0
      HasDerivAt (fun t : ℝ => (1 + t • K0)⁻¹) (-(Gs⁻¹ * K0 * Gs⁻¹)) s ∧
      HasDerivAt (fun t : ℝ => D0 - t • (A * (1 + t • K0)⁻¹ * Aᵀ))
        (-(A * Gs⁻¹ * Gs⁻¹ * Aᵀ)) s) ∧
    (∀ {r : ℕ} (K0 : Matrix (Fin r) (Fin r) ℝ) (s : ℝ), IsUnit (1 + s • K0).det →
      HasDerivAt (fun t : ℝ => Real.log (1 + t • K0).det) (Matrix.trace K0) 0 ∧
      HasDerivAt (fun t : ℝ => Real.log (1 + t • K0).det) (Matrix.trace (K0 * (1 + s • K0)⁻¹)) s) ∧
    (∀ {k : ℕ} (W : ℕ → ℝ → ℝ) (m err : Fin k → ℝ), ∑ j : Fin k, m j = 1 →
      (∀ (j : Fin k) (t : ℝ), |W (j.1 + 1) t - W j.1 (t + m j)| ≤ err j) →
      |W k 0 - W 0 1| ≤ ∑ j : Fin k, err j) ∧
    (∀ c : ℝ, ∃ (n : ℕ) (θ : ℝ), 1 ≤ n ∧ 2 * (n : ℝ) * Real.cos θ = c ∧
      (n : ℕ) • (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) =
        (c : ℂ)) :=
  Proofs.lem_lift_spreading_and_joint_cosine_proof

/-- **Section 3 (`Lemma 3.2`, `lem:primitive-all`, `TeX 964–987`):**
Conjugate order symmetry `r_{ν, χ} = r_{ν, χ̄}` and uniform `O(a + 1)` Artin + monodromy
log-conductor bound. -/
theorem lem_primitive_order_and_conductor :
    (∀ (L_chi L_chibar : ℂ → ℂ) (A : ℝ), 0 < A → ∀ (n : ℕ) (ε : ℂ), ‖ε‖ = 1 →
      AnalyticAt ℂ L_chi 1 → AnalyticAt ℂ L_chibar 1 →
      (∀ᶠ s : ℂ in nhds (1 : ℂ),
        (A : ℂ) ^ (s / 2) * gammaC s ^ n * L_chi s =
          ε * ((A : ℂ) ^ ((2 - s) / 2) * gammaC (2 - s) ^ n * L_chibar (2 - s))) →
      analyticOrderAt L_chi 1 = analyticOrderAt L_chibar 1 ∧
      (analyticOrderAt L_chi 1 ≠ ⊤ →
        analyticOrderAt L_chibar 1 ≠ ⊤ ∧
        analyticOrderNatAt L_chi 1 = analyticOrderNatAt L_chibar 1)) ∧
    (∀ {K G V : Type*} [Field K] [Group G] [Finite G]
        [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        {k : ℕ} (I0 : Subgroup G) (I : Fin (k + 1) → Subgroup G), (∀ i, I i ≤ I0) →
      ∀ (ρ : G →* (V →ₗ[K] V)) (N : V →ₗ[K] V) (a : ℕ), Module.finrank K V = a + 1 →
      let w : Fin (k + 1) → ℝ := fun i => (Nat.card (I i) : ℝ) / (Nat.card I0 : ℝ)
      let Vinv : Subgroup G → Submodule K V := fun H => ⨅ g ∈ H, LinearMap.ker (ρ g - LinearMap.id)
      (∑ i : Fin (k + 1), w i * ((Module.finrank K V - Module.finrank K (Vinv (I i)) : ℕ) : ℝ)) +
        ((Module.finrank K (Vinv I0) - Module.finrank K ↥(Vinv I0 ⊓ LinearMap.ker N) : ℕ) : ℝ) ≤
        ((∑ i : Fin (k + 1), w i) + 1) * ((a + 1 : ℕ) : ℝ)) ∧
    (∀ {ι : Type*} (S : Finset ι) (log_q K_local c_local : ι → ℝ) (a : ℕ),
      (∀ v ∈ S, 0 ≤ log_q v) → (∀ v ∈ S, c_local v ≤ K_local v * ((a + 1 : ℕ) : ℝ)) →
      ∑ v ∈ S, log_q v * c_local v ≤ (∑ v ∈ S, log_q v * K_local v) * ((a + 1 : ℕ) : ℝ)) :=
  Proofs.lem_primitive_order_and_conductor_proof

/-- **Section 3 (`Lemma 3.4` & `Proposition 3.5`, `TeX 1213–1560`):**
Dyadic ampleness params, moving real clocks & `Eq. (3.8)` entry ratio, `a_n √q`, `3×3` shear
conjugacy, repeat-marker invariance & baseline saving, and Dirichlet path-resistance + midpoint
sandwich. -/
theorem prop_mixed_dyadic_exchange_and_resistance :
    (∀ {d : ℕ} (ω b r : Fin d → ℝ) (t g δ' s : ℝ) (m : ℕ),
      (∀ i, 0 < ω i) → ∑ i, ω i = 1 → (∀ i, 0 ≤ b i) → (∀ i, 0 < r i) →
      0 ≤ 3 * t + (d : ℝ) * g + δ' + 1 → 1 ≤ s →
      (∀ i, b i * ((2 ^ m : ℕ) : ℝ) ^ 2 / (ω i * r i) + (3 * t + (d : ℝ) * g + δ' + 1) ≤
        4 * s * ((2 ^ m : ℕ) : ℝ) ^ 2) →
      ∃ (k a : Fin d → ℕ), ∀ i : Fin d,
        let M : ℝ := ((2 ^ m : ℕ) : ℝ)
        let B_i : ℝ := b i * M ^ 2 / (ω i * r i) + (3 * t + (d : ℝ) * g + δ' + 1)
        let n_i : ℝ := ((a i * (2 ^ k i) ^ 2 : ℕ) : ℝ)
        2 ^ k i ∣ 2 ^ m ∧ 1 ≤ a i ∧ (a i : ℝ) ≤ 4 * s + 1 ∧ B_i < n_i ∧
        n_i - B_i ≤ 1 + B_i / s ∧
        n_i * r i / M ^ 2 ≤ (b i / ω i) * (1 + 1 / s) +
          (r i / M ^ 2) * ((3 * t + (d : ℝ) * g + δ' + 1) * (1 + 1 / s) + 1)) ∧
    (∀ {g : ℕ}, 0 < g → ∀ (r_base : ℝ), 0 < r_base → ∀ (t u : Fin g → ℝ), (∀ σ, u σ ≠ 0) →
      let r : Fin g → ℝ := fun σ => r_base * Real.exp (-t σ)
      let rbar : ℝ := r_base * Real.exp (-(((g : ℝ)⁻¹) * ∑ σ : Fin g, t σ))
      (∏ σ : Fin g, r σ = rbar ^ g) ∧
      (|∏ σ : Fin g, u σ| = 1 → ∏ σ : Fin g, (rbar / (r σ * (u σ) ^ 2)) = 1) ∧
      (∀ (r_j rbar_j u_j r'_i rbar'_i u'_i P_2 T_ji : ℝ),
        r_j ≠ 0 → r'_i ≠ 0 → rbar'_i ≠ 0 → P_2 ≠ 0 → u_j ≠ 0 → u'_i ≠ 0 →
        (rbar_j / (P_2 ^ 2 * rbar'_i)) * |u_j⁻¹ * T_ji * u'_i| ^ 2 =
          ((rbar_j / (r_j * u_j ^ 2)) / (rbar'_i / (r'_i * u'_i ^ 2))) *
            (r_j / (P_2 ^ 2 * r'_i)) * |T_ji| ^ 2)) ∧
    (∀ (n q : ℝ), 0 < n → 0 < q →
      |((n ^ (70 : ℕ))⁻¹ * (⌊n ^ (70 : ℕ) / Real.sqrt q + 1 / 2⌋ : ℝ)) * Real.sqrt q - 1| ≤
        Real.sqrt q / (2 * n ^ (70 : ℕ))) ∧
    (∀ (θ δ0 δ1 δ2 : ℝ), δ0 ≠ 0 → δ1 ≠ 0 → δ2 ≠ 0 →
      let L : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
      let U : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; -θ, 0, 1]
      let Uinv : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; θ, 0, 1]
      let U' : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, -θ, 1]
      let Δ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![δ0, δ1, δ2]
      let Δ'inv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![δ1⁻¹, δ0⁻¹, δ2⁻¹]
      L * U * Lᵀ = U' ∧ Δ * Uinv * Lᵀ * U' * Δ'inv = Lᵀ) ∧
    (∀ {R : Type*} [CommRing R] {m : ℕ} (H G G' T' : Matrix (Fin m) (Fin m) R) (P_2R t : R),
      H * G * T' = P_2R • G' → ∀ (x w h : Fin m → R),
      H.mulVec (G.mulVec (x + t • T'.mulVec h)) - P_2R • t • G'.mulVec (w + h) =
        H.mulVec (G.mulVec x) - P_2R • t • G'.mulVec w) ∧
    (∀ (g : ℕ) (W P_2 N_0 : ℝ), 0 < P_2 → 0 < N_0 →
      W * Real.log (P_2 ^ (6 * g) / N_0 ^ (3 * g)) / 2 =
        (3 * (g : ℝ) / 2) * W * Real.log (P_2 ^ 2 / N_0)) ∧
    (∀ {k : ℕ} (δ : Fin (k + 1) → ℝ), δ 0 = 0 → ∀ (w : Fin k → ℝ), (∀ j, 0 < w j) →
      ∀ {ι : Type*} (S : Finset ι) (R : ι → ℝ), (∀ i ∈ S, 0 ≤ R i) → ∀ (ΔV : ℝ),
      (∑ i ∈ S, R i) + (1 / 2 : ℝ) * (∑ j : Fin k, w j * (δ j.castSucc - δ j.succ) ^ 2) ≤ ΔV →
      |δ (Fin.last k)| ≤ Real.sqrt (2 * (∑ j : Fin k, (w j)⁻¹) * ΔV)) ∧
    (∀ (d_first d_mid d_last Q : ℝ), d_first = d_last →
      d_last - 6 / Q ≤ d_mid → d_mid ≤ d_first + 6 / Q → |d_mid - d_first| ≤ 6 / Q) :=
  Proofs.prop_mixed_dyadic_exchange_and_resistance_proof

/-- **Section 6 (`Proposition 6.4`, `prop:rm-lower-bound`, `TeX 3745–3886`):**
`7/16` modified-slope prefix rank bound, binary-form prime-sum positivity, `0.98 h d` degree-one
count wired to `d = 1`, and relation cutoff `h_rel` + Cauchy–Schwarz check. -/
theorem prop_lower_bound_support_and_deg_one :
    (∀ {α : Type*} (T : Finset α), T.Nonempty → ∀ (s : α → ℝ), (∀ i ∈ T, s i ≤ 0) →
      ∀ (β D1 b ε : ℝ), 0 < β → 0 < D1 → 0 < b → 0 ≤ ε → ε + 4 * ε / β ≤ β / 4 →
      -(2 * β + ε + 4 * ε / β) * D1 * b ≤ ((T.card : ℝ)⁻¹) * ∑ i ∈ T, s i →
      (7 / 16 : ℝ) * (T.card : ℝ) ≤
        ((T.filter (fun i => -(4 * β * D1 * b) ≤ s i)).card : ℝ)) ∧
    (∀ (a1 N ρ : ℝ), 0 < a1 → 1 ≤ N → 0 < ρ →
      let b' : ℝ := (Nat.ceil (10 * N / ρ) : ℝ)
      let drift : ℝ := (98 / 100 : ℝ) * ρ / (a1 * b' * N) - 2 / (a1 * b' ^ 2)
      0 < drift ∧ (∀ (Q : ℕ → Finset ℕ),
        Filter.Tendsto (fun n => ∑ q ∈ Q n, Real.log (q : ℝ) / (q : ℝ))
          Filter.atTop Filter.atTop →
        ∀ T : ℝ, ∃ n : ℕ, T < drift * ∑ q ∈ Q n, Real.log (q : ℝ) / (q : ℝ))) ∧
    (∀ {γ β : Type*} (h d : ℕ), 1 ≤ h → 1 ≤ d →
      ∀ (π_P π_Pa : ℝ → ℝ) (C_excl : ℝ), 0 ≤ C_excl →
      Filter.Tendsto π_P Filter.atTop Filter.atTop →
      Filter.Tendsto (fun x => π_Pa x / π_P x) Filter.atTop (nhds 1) →
      (∀ᶠ x : ℝ in Filter.atTop,
        ∃ (W_x : Finset γ) (P_w : γ → Finset β) (f : γ → β → ℕ) (κ : γ → β → ℝ),
          (∀ w ∈ W_x, (∀ v ∈ P_w w, 1 ≤ f w v) ∧ (∑ v ∈ P_w w, f w v = h * d) ∧
            (∀ v ∈ P_w w, 0 ≤ κ w v ∧ κ w v ≤ 1) ∧ (∀ v ∈ P_w w, 1 < f w v → κ w v = 0) ∧
            (98 / 100 : ℝ) ≤ (((h * d : ℕ) : ℝ)⁻¹) * ∑ v ∈ P_w w, (f w v : ℝ) * κ w v) ∧
          π_P x ≤ (h : ℝ) * (W_x.card : ℝ) + C_excl ∧
          (∑ w ∈ W_x, (((P_w w).filter (fun v => f w v = 1)).card : ℝ)) ≤ π_Pa x) →
      d = 1) ∧
    (∀ (g s0 : ℕ) (a2 V eN : ℝ), 0 < a2 → 0 < V → 0 < eN →
      ∀ {κ : Type*} [Fintype κ] (v : κ → Fin s0 → ℝ),
      let C0 : ℕ := 4 * (g + 1) * (g + 2)
      let h_rel : ℝ → ℝ := fun M0 => 2 * (⌊M0 / (4 * (C0 : ℝ) * a2 * V)⌋ : ℝ)
      (∀ᶠ M0 : ℝ in Filter.atTop, 4 * (s0 : ℝ) * eN < h_rel M0) ∧
      (∀ M0 : ℝ, h_rel M0 * (2 * (C0 : ℝ) * a2 * V) ≤ M0) ∧
      (∀ τ : κ, ∑ idx : Fin s0, |v τ idx| ≤
        Real.sqrt (s0 : ℝ) * Real.sqrt (∑ idx : Fin s0, (v τ idx) ^ 2))) :=
  Proofs.prop_lower_bound_support_and_deg_one_proof

/-- **Blocks 1–3 Interface Closure (`block123_interface_closure`):**
Packages the direct main-system interface proofs closing Blocks 1–2 and Block 3's product
continuation, non-zero-germ, and zero-admitting critical-line removable-extension deductions:
1. `IsogenousProductSystem` genuine rational-isogeny `mwRep` isomorphism & `HasEulerProduct Q.eulerProd Q.lFun`;
2. `CyclicCMReductionData` Step 1 entireness, non-zero germ, and orbit Euler product;
3. `SelfAdjointRMSystem` rational-to-per-embedding Mordell–Weil isomorphism;
4. Non-zero germ `analyticOrderAt L 1 ≠ ⊤` from absolute Euler convergence at one point `s₀`;
5. Proposition 3.1 (`TeX 961`) filled-in entire removable extension `C_ext` from the cited
   one-sided `Re(-B'/B)` Abel–Laplace bound on `Re u = 1/2` (allowing arbitrary zeros `m ≥ 0`
   and transferring the functional equation to all of `ℂ`). -/
theorem block123_interface_closure :
    (∀ {F R P : Type} [Field F] [NumberField F] [Field R] [NumberField R] [Field P] [NumberField P]
      [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
      [IsGalois F R] [IsGalois F P] (Q : IsogenousProductSystem F R P),
      HasEulerProduct Q.eulerProd Q.lFun ∧
      Nonempty (Q.mwRep ≅
        prodFDRep (piFDRep fun i => (Q.cmFactors i).mwRep)
          (piFDRep fun j => (Q.rmFactors j).mwRep))) ∧
    (∀ {H mwSpaceQ : Type} [Group H] [Fintype H] [IsCyclic H]
      [AddCommGroup mwSpaceQ] [Module ℚ mwSpaceQ] [FiniteDimensional ℚ mwSpaceQ]
      {mwRepQ : Representation ℚ H mwSpaceQ} {eulerH : LocalEulerData H}
      (D : CyclicCMReductionData H mwSpaceQ mwRepQ eulerH) (χ : H →* ℂˣ),
      AnalyticOnNhd ℂ (D.lFun χ) Set.univ ∧ analyticOrderAt (D.lFun χ) 1 ≠ ⊤ ∧
      (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
        HasProd (fun v : eulerH.Place => localEulerFactor eulerH v (oneDimFDRep χ) s) (D.lFun χ s))) ∧
    (∀ {F R P E : Type} [Field F] [NumberField F] [Field R] [NumberField R]
      [Field P] [NumberField P] [Field E] [NumberField E]
      [Algebra F R] [Algebra R P] [Algebra F P] [IsScalarTower F R P]
      [IsGalois F R] [IsGalois F P] [NumberField.IsTotallyReal E]
      (S : SelfAdjointRMSystem F R P E),
      haveI : FiniteDimensional ℚ S.mwSpaceK := Module.Finite.trans E S.mwSpaceK
      Nonempty (invariantsFDRep (AlgEquiv.restrictNormalHom P)
        (AlgEquiv.restrictNormalHom_surjective S.K)
        (ratBaseChangeFDRep (restrictScalarsRepQ S.mwRepE)) ≅ S.mwRep)) ∧
    (∀ {ι : Type*} (L : ℂ → ℂ), AnalyticOnNhd ℂ L Set.univ →
      ∀ (s₀ : ℂ) (f : ι → ℂ), HasProd f (L s₀) → (∀ v, f v ≠ 0) →
      Summable (fun v => ‖f v - 1‖) → L s₀ ≠ 0 ∧ analyticOrderAt L 1 ≠ ⊤) ∧
    (∀ (B C Cdual ε : ℂ → ℂ),
      (∃ U : ℂ → ℂ, ∀ u : ℂ, 0 < u.re → AnalyticAt ℂ U u ∧ U u ≠ 0 ∧ C u = U u * B u) →
      (∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ B u ∧ B u ≠ 0) →
      (∀ u : ℂ, u.re ≠ (1 / 2 : ℝ) → C u = ε u * Cdual (1 - u)) →
      (∀ u : ℂ, AnalyticAt ℂ ε u ∧ ε u ≠ 0) →
      (∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ Cdual u ∧ Cdual u ≠ 0) →
      (∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) →
        ∃ (m : ℤ) (g : ℂ → ℂ), AnalyticAt ℂ g u₀ ∧ g u₀ ≠ 0 ∧
          ∀ᶠ u : ℂ in nhdsWithin u₀ {u₀}ᶜ, C u = (u - u₀) ^ m * g u) →
      (∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) →
        ∃ θ : ℝ, θ < 1 ∧
          ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
            δ * (-(deriv B (u₀ + (δ : ℂ)) / B (u₀ + (δ : ℂ)))).re ≤ θ) →
      ∃ C_ext : ℂ → ℂ,
        AnalyticOnNhd ℂ C_ext Set.univ ∧
        (∀ u : ℂ, u.re ≠ (1 / 2 : ℝ) → C_ext u = C u ∧ C_ext u ≠ 0) ∧
        (∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) → ∀ᶠ u : ℂ in nhdsWithin u₀ {u₀}ᶜ, C_ext u = C u) ∧
        (AnalyticOnNhd ℂ Cdual Set.univ → ∀ u : ℂ, C_ext u = ε u * Cdual (1 - u))) :=
  ⟨fun Q => ⟨Proofs.isogenousProduct_hasEulerProduct_proved Q, ⟨Proofs.isogenousProduct_mwRep_iso_proved Q⟩⟩,
   fun D χ => Proofs.cyclicCMReductionData_lFun_analytic_and_euler D χ,
   fun S => ⟨Proofs.rm_ratMW_iso_mwRep S (restrictScalarsRepQ S.mwRepE) (fun _ _ => rfl)⟩,
   fun L hL s₀ f hprod hne hsum => Proofs.analyticOrderAt_ne_top_of_hasProd_summable L hL s₀ f hprod hne hsum,
   fun B C Cdual ε hCB hB hfe hε hCdual hmero hBlog =>
     Proofs.prop_rm_completion_removable_extension B C Cdual ε hCB hB hfe hε hCdual hmero hBlog⟩

/-- **Block 3 Full Closure (`prop31_virtual_quotient_and_lfun_completion`, `TeX 947–971`):**
Proves Phragmén–Lindelöf vertical-strip cosine-multiplier growth (`PhragmenLindelof.vertical_strip`),
the Proposition 3.1 global order-`≤ 1` virtual-quotient removable extension (`e = 0` and general
`e ≥ 1`), Lemma 3.2(i) uncompleted `L`-function entireness and non-zero germ via `Complex.Gammaℂ`,
and direct discharges of `Prop31CompletedLFunData` and `CompletedLFunData`. -/
theorem prop31_virtual_quotient_and_lfun_completion :
    (∀ (C : ℂ → ℂ) {a b ρ K M A : ℝ}, a < b → 0 ≤ K → 0 ≤ M →
      DiffContOnCl ℂ C (Complex.re ⁻¹' Set.Ioo a b) →
      (∀ u : ℂ, a < u.re → u.re < b → ‖C u‖ ≤ Real.exp (K * (1 + ‖u‖) ^ ρ)) →
      (∀ u : ℂ, u.re = a → ‖C u‖ ≤ M * Real.exp (A * |u.im|)) →
      (∀ u : ℂ, u.re = b → ‖C u‖ ≤ M * Real.exp (A * |u.im|)) →
      (∃ M' A' : ℝ, 0 ≤ M' ∧ 0 ≤ A' ∧
        ∀ u : ℂ, a ≤ u.re → u.re ≤ b → ‖C u‖ ≤ M' * Real.exp (A' * |u.im|)) ∧
      HasOrderAtMostOneOn C {u : ℂ | a ≤ u.re ∧ u.re ≤ b}) ∧
    (∀ (Λ : ℂ → ℂ) (A_cond : ℝ), 0 < A_cond → ∀ (n : ℕ),
      AnalyticOnNhd ℂ Λ Set.univ → Λ 2 ≠ 0 →
      let L_ext : ℂ → ℂ := fun s => Λ s * (A_cond : ℂ) ^ (-s / 2) * (Complex.Gammaℂ s)⁻¹ ^ n
      AnalyticOnNhd ℂ L_ext Set.univ ∧
      (∀ s : ℂ, 0 < s.re → Λ s = (A_cond : ℂ) ^ (s / 2) * (Complex.Gammaℂ s) ^ n * L_ext s) ∧
      L_ext 2 ≠ 0 ∧ analyticOrderAt L_ext 1 ≠ ⊤ ∧
      analyticOrderAt L_ext 1 = analyticOrderAt Λ 1 ∧
      analyticOrderNatAt L_ext 1 = analyticOrderNatAt Λ 1) ∧
    (∀ {F R : Type} [Field F] [Field R] [Algebra F R] (L : ℂ → ℂ), Prop31CompletedLFunData F R L →
      AnalyticOnNhd ℂ L Set.univ ∧ analyticOrderAt L 1 ≠ ⊤ ∧
      ∃ C_ext : ℂ → ℂ, AnalyticOnNhd ℂ C_ext Set.univ ∧ HasOrderAtMostOneOn C_ext Set.univ ∧
        analyticOrderNatAt L 1 = analyticOrderNatAt (fun s => C_ext (s - (1 / 2 : ℂ))) 1) ∧
    (∀ (L : ℂ → ℂ), CompletedLFunData L →
      AnalyticOnNhd ℂ L Set.univ ∧ analyticOrderAt L 1 ≠ ⊤) :=
  ⟨fun C _ _ _ _ _ _ hab hK hM hdiff hfin ha hb =>
     Proofs.phragmen_lindelof_vertical_strip_cosine C hab hK hM hdiff hfin ha hb,
   fun Λ A_cond hA n hΛ hne =>
     Proofs.lFun_entire_and_nonzero_germ_of_completed Λ A_cond hA n hΛ hne,
   fun L h => Proofs.prop31_completed_lFun_entire_and_nonzero_germ L h,
   fun L h => Proofs.completed_lFun_entire_and_nonzero_germ L h⟩

/-- **Block 4 Full Closure (`prop36_four_interval_shift_upper_bound`, `TeX 1015–1710`):**
Proves the exact 4-interval-pair weight sum `(1 + p_*⁻¹)²`, coordinate-flip odd-lag shift-bit
cancellation at trace-zero places, finite-sample averaging existence, the `𝒪_E`-maximal-order
lattice embedding (`TeX 1624–1628`), the `f_w`-cycle recurrence & normalized stability bound
(`TeX 1678–1684`), the Section 3.4–3.5 local weighted-nef + midpoint error bound, the Section 3.3
orbit-cycle two-hit weight identity, the dimension-one (`g = 1`) arbitrary-`m` upper bound, the
full converse-proof `RMUpperBoundClosureData ν g m r → m ≤ r` deduction (`E_hi_s = o(1)` +
load-bearing Section 3.4–3.5 error bounds), and the CM trivial-subgroup (`H = ⊥`) aggregate upper
bound `cm_upper_bound_K_of_split_bounds`. -/
theorem prop36_four_interval_shift_upper_bound :
    (∀ p_star : ℝ, ∑ pair : Fin 2 × Fin 2, intervalPairWeight p_star pair = (1 + p_star⁻¹) ^ 2) ∧
    (∀ {α : Type} (S_zero : Finset α) (q : {x // x ∈ S_zero}),
      ∑ σ : ({x // x ∈ S_zero} → Bool), shiftBitSign (σ q) = 0) ∧
    (∀ {Ω : Type*} [Fintype Ω] [Nonempty Ω] (L U : Ω → ℝ),
      ((Fintype.card Ω : ℝ)⁻¹) * ∑ ω : Ω, L ω ≤ ((Fintype.card Ω : ℝ)⁻¹) * ∑ ω : Ω, U ω →
      ∃ ω₀ : Ω, L ω₀ ≤ U ω₀) ∧
    (∀ {E W : Type} [Field E] [CharZero E] [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      {g : ℕ} (ω : Fin g → E) (c_one : Fin g → ℤ),
      ∑ i : Fin g, (c_one i : E) * ω i = 1 →
      ∀ (d : ℕ), 0 < d → ∀ (ν : E →+* ℝ),
      let Φ : W →ₗ[E] (Fin g → W) :=
        { toFun := fun x i => ((d : E) * ω i) • x
          map_add' := fun x y => funext fun i => smul_add ((d : E) * ω i) x y
          map_smul' := fun a x => funext fun i =>
            (smul_smul ((d : E) * ω i) a x).trans
              ((congrArg (· • x) (mul_comm ((d : E) * ω i) a)).trans
                (smul_smul a ((d : E) * ω i) x).symm) }
      Function.Injective Φ ∧
      Module.finrank E (LinearMap.range Φ) = Module.finrank E W ∧
      (∀ (α : E) (M_α : Matrix (Fin g) (Fin g) ℤ),
        (∀ i : Fin g, α * ω i = ∑ j : Fin g, (M_α i j : E) * ω j) →
        ∀ x : W, (fun i : Fin g => ∑ j : Fin g, (M_α i j : E) • (Φ x j)) = Φ (α • x)) ∧
      0 < (d : ℝ) ^ 2 * ∑ i : Fin g, (ν (ω i)) ^ 2) ∧
    (∀ {V_sp : Type*} [NormedAddCommGroup V_sp] [NormedSpace ℝ V_sp]
      (U_prev U_mid U_next : V_sp) (θ L_0 : ℝ),
      U_next + U_prev = (2 * Real.cos θ) • U_mid →
      ‖U_mid‖ = Real.sqrt 2 →
      |Real.cos θ| < Real.exp (-L_0) →
      ∀ (B h_j d_Y I_minus I_plus C_g : ℝ), 0 < B →
      I_minus * I_plus ≤ C_g * B ^ 2 * Real.exp (L_0 / 2) →
      ‖U_next + U_prev‖ = 2 * Real.sqrt 2 * |Real.cos θ| ∧
      ‖U_next + U_prev‖ < 2 * Real.sqrt 2 * Real.exp (-L_0) ∧
      (let ξ_0 : ℝ := 4 * Real.exp (-L_0) / B
       let H : ℝ := h_j * d_Y * I_minus
       let V : ℝ := h_j * d_Y * I_plus
       let d_0 : ℝ := H * ξ_0 / 2
       V * d_0 ≤ (2 * C_g * d_Y ^ 2) * (h_j ^ 2 * B * Real.exp (-L_0 / 2)))) ∧
    (∀ {V_loc : Type*} [AddCommGroup V_loc] [Module ℝ V_loc]
      (Q_loc : QuadraticForm ℝ V_loc), (∀ v, 0 ≤ Q_loc v) →
      ∀ {d : ℕ} (ω : Fin d → ℝ) (f : Fin d → V_loc),
      (∀ i, 0 < ω i) → ∑ i, ω i = 1 →
      ∀ (d_first d_mid d_last Q_res : ℝ),
      d_first = d_last → d_last - 6 / Q_res ≤ d_mid → d_mid ≤ d_first + 6 / Q_res →
      Q_loc (∑ i, f i) + |d_mid - d_first| ≤ (∑ i, (ω i)⁻¹ * Q_loc (f i)) + 6 / Q_res) ∧
    (∀ {K_Y : Type*} [Group K_Y] [Fintype K_Y]
      (J_Y : Subgroup K_Y) (Φ : K_Y) (j : ℕ)
      [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K_Y ⧸ J_Y)))],
      ((Fintype.card K_Y : ℂ)⁻¹) * ((Fintype.card K_Y : ℂ)⁻¹) *
          ∑ k : K_Y, ∑ l : K_Y,
            Matrix.trace (Matrix.conjTranspose (subgroupMatrixExt J_Y (1 : J_Y →* ℂˣ)
              (1 : J_Y →* Matrix (Fin 1) (Fin 1) ℂ) k) *
              subgroupMatrixExt J_Y (1 : J_Y →* ℂˣ)
              (1 : J_Y →* Matrix (Fin 1) (Fin 1) ℂ) (k * (l⁻¹ * Φ ^ j * l))) =
        ((J_Y.index : ℂ) ^ 2)⁻¹ *
          ∑ ω : Quotient (MulAction.orbitRel (Subgroup.zpowers Φ) (K_Y ⧸ J_Y)),
            if cosetOrbitLen J_Y Φ (Quotient.out ω) ∣ j then
              (cosetOrbitLen J_Y Φ (Quotient.out ω) : ℂ)
            else 0) ∧
    (∀ (g m r : ℕ), g = 1 →
      (1 ≤ m → ∀ lam : ℕ, 1 ≤ lam →
        ∃ (N_seq : ℕ → ℕ) (p_star err1 err2 : ℕ → ℝ),
          Filter.Tendsto (fun n => (N_seq n : ℝ)) Filter.atTop Filter.atTop ∧
          Filter.Tendsto p_star Filter.atTop Filter.atTop ∧
          Filter.Tendsto err1 Filter.atTop (nhds 0) ∧
          Filter.Tendsto err2 Filter.atTop (nhds 0) ∧
          ∀ᶠ n : ℕ in Filter.atTop,
            2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) * (1 + (p_star n)⁻¹) - err1 n ≤
              (1 + 5 / (N_seq n : ℝ)) *
                ((m : ℝ) * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) +
                  (r : ℝ) * (1 + (p_star n)⁻¹) ^ 2 + err2 n)) →
      m ≤ r) ∧
    (∀ {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
      (ν : E →+* ℝ) (g m r : ℕ), RMUpperBoundClosureData ν g m r → m ≤ r) ∧
    (∀ {G_K W_KQ : Type} [Group G_K] [Fintype G_K]
      [AddCommGroup W_KQ] [Module ℚ W_KQ] [FiniteDimensional ℚ W_KQ]
      (mwRepKQ : Representation ℚ G_K W_KQ) (eulerK : LocalEulerData G_K)
      (lFunK : FDRep ℂ G_K → (ℂ → ℂ)),
      (∀ ρ, AnalyticOnNhd ℂ (lFunK ρ) Set.univ) → HasEulerProduct eulerK lFunK →
      ∀ (D : CyclicCMReductionData (⊥ : Subgroup G_K) W_KQ
        (mwRepKQ.comp (⊥ : Subgroup G_K).subtype) (restrictEulerData eulerK (⊥ : Subgroup G_K))),
      (∀ (i : Fin D.numFactors) (j : Fin (D.numSplit i)) (σ : D.splitField i j →+* ℝ),
        let _ : ∀ k, (D.stabSub k).Normal := fun k => Subgroup.normal_of_isMulCommutative (D.stabSub k)
        Module.finrank (D.splitField i j) (LinearMap.range (D.splitProjQ i j)) ≤
          analyticOrderNatAt (D.splitLFun i j σ 1) 1) →
      Module.finrank ℂ (ratBaseChangeFDRep mwRepKQ) ≤
        analyticOrderNatAt (lFunK (indSubgroupFDRep (⊥ : Subgroup G_K) (trivialFDRep _))) 1) :=
  ⟨Proofs.four_interval_pair_weight_sum,
   fun S_zero q => Proofs.shift_bit_average_cancels_odd S_zero q,
   fun L U h => Proofs.exists_sample_of_finite_average_le L U h,
   fun ω c_one h1 d hd ν => Proofs.maximal_order_lattice_embedding ω c_one h1 d hd ν,
   fun Up Um Un θ L0 hrec hUm hcos B hj dY Im Ip Cg hB hprod =>
     Proofs.fw_cycle_recurrence_and_stability_bound Up Um Un θ L0 hrec hUm hcos B hj dY Im Ip Cg hB hprod,
   fun {_V} _ _ Q hQ {_d} ω f hω hωs df dm dl Qr heq hlo hhi =>
     Proofs.mixed_local_charge_and_midpoint_bound Q hQ ω f hω hωs df dm dl Qr heq hlo hhi,
   fun J_Y Φ j => Proofs.orbit_cycle_two_hit_weight_eq J_Y Φ j,
   fun g m r hg h => Proofs.rm_upper_bound_dim_one g m r hg h,
   fun ν g m r h => Proofs.rm_upper_bound_of_closure_data ν g m r h,
   fun mwRepKQ eulerK lFunK hana heu D hsp =>
     (Proofs.cm_upper_bound_K_of_split_bounds mwRepKQ eulerK lFunK hana heu D hsp).2.2.2⟩

/-- **Block 5 Full Closure (`prop64_equivariance_and_geometric_bundle`, `TeX 3826–3895`):**
Proves Rank–Nullity injective shortening contradiction (`< 9/1000`), Section 6.4 equivariance and
real-eigenspace deduction for `Q`, constructed `pointMapNonreal`/`pointMapReal` equivariance laws,
and unified `Prop64GeometricBundle` discharge to `Prop64LowerBoundData` and `r ≤ homMultiplicity`
(wired directly into `PotentiallyCMSystem`, `SelfAdjointRMSystem`, and `thm_cm_cyclic_reduction`). -/
theorem prop64_equivariance_and_geometric_bundle :
    (∀ {𝕜 V_cut V_target : Type*} [Field 𝕜]
      [AddCommGroup V_cut] [Module 𝕜 V_cut] [FiniteDimensional 𝕜 V_cut]
      [AddCommGroup V_target] [Module 𝕜 V_target],
      0 < Module.finrank 𝕜 V_cut →
      ∀ (φ : V_cut →ₗ[𝕜] V_target), Function.Injective φ →
      (Module.finrank 𝕜 (LinearMap.range φ) : ℝ) / (Module.finrank 𝕜 V_cut : ℝ) < (9 / 1000 : ℝ) →
      False) ∧
    (∀ {E H W_mw : Type} [Field E] [Group H] [AddCommGroup W_mw] [Module E W_mw]
      (ρE : Representation E H W_mw) {r : ℕ} (Q : Fin r × H → W_mw),
      (∀ (i : Fin r) (a : H), Q (i, 1) ≠ ρE a⁻¹ (Q (i, a)) →
        ∃ (𝕜 V_cut V_target : Type) (_ : Field 𝕜)
          (_ : AddCommGroup V_cut) (_ : Module 𝕜 V_cut) (_ : FiniteDimensional 𝕜 V_cut)
          (_ : AddCommGroup V_target) (_ : Module 𝕜 V_target)
          (φ : V_cut →ₗ[𝕜] V_target),
          0 < Module.finrank 𝕜 V_cut ∧ Function.Injective φ ∧
          (Module.finrank 𝕜 (LinearMap.range φ) : ℝ) / (Module.finrank 𝕜 V_cut : ℝ) < (9 / 1000 : ℝ)) →
      ∀ (i : Fin r) (a : H), Q (i, a) = ρE a (Q (i, 1))) ∧
    (∀ {E H W_mw : Type} [Field E] [Group H] [Fintype H] [AddCommGroup W_mw] [Module E W_mw]
      (ρE : Representation E H W_mw) {r : ℕ} (Q : Fin r × H → W_mw),
      (∀ (i : Fin r) (a : H), Q (i, a) = ρE a (Q (i, 1))) →
      ∀ (g : H) (v : Fin r × H → E),
        ρE g (pointMapNonreal Q v) = pointMapNonreal Q (fun p => v (p.1, g⁻¹ * p.2))) ∧
    (∀ {U H : Type*} [Group U] [Fintype U] [Group H]
      (J : Subgroup U) (π : J →* H) (γ : J →* ℂˣ) (χ : H →* ℂˣ),
      γ * χ.comp π ≠ (γ * χ.comp π)⁻¹ →
      γ * (χ.comp π)⁻¹ ≠ (γ * (χ.comp π)⁻¹)⁻¹ →
      γ ≠ γ⁻¹ →
      letI := Classical.decEq (J →* ℂˣ)
      let d : ℕ := if χ.comp π = (χ.comp π)⁻¹ then 1 else 2
      let e : U → ℝ := elemRealProj J γ (χ.comp π) d
      groupStar e = e ∧ groupConv e e = e ∧ ∑ k : U, e k = 0 ∧
      (∀ c : U, ((Fintype.card U : ℝ)⁻¹) * ∑ k : U, e k * e (k * c) = e c)) ∧
    (∀ {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Finite H]
      [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
      (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ),
      Prop64GeometricBundle ρE ν χ r →
      Prop64LowerBoundData ρE ν χ r ∧
      r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE)) :=
  ⟨fun hpos φ hinj hloss => Proofs.not_injective_shortening_of_bracket_loss hpos φ hinj hloss,
   fun ρE _ Q hsep => Proofs.prop64_equivariance_of_bracket_loss ρE Q hsep,
   fun ρE _ Q hQ => Proofs.pointMapNonreal_equiv ρE Q hQ,
   fun J π γ χ h1 h2 h3 => Proofs.sec4_elem_real_idempotent_of_pi J π γ χ h1 h2 h3,
   fun ρE ν χ r hB => Proofs.prop64_from_geometric_bundle ρE ν χ r hB⟩

/-- **Block 5 Final 7 Provable Own-Paper Steps (`prop64_block5_final_list2_steps`,
`TeX 2205–2218, 2490–2545, 2635–2692, 2870–2918, 3205–3316, 3538–3848`):**
Unconditional pure-Mathlib closure of all 7 remaining provable algebra, Galois, linear-algebra,
and real-analysis steps across Sections 4–6 (`4e-1`, `1c-2`, `2c-1`, `4e-3`, `4e-2`, `1c-1`, `4e-4`):
1. `4e-1` (Lemma 4.6): positive-weighted nonpositive sum zero-forcing, parallelogram equality &
   cross-block formula, and invertible matrix trace cyclicity `Tr(M̄) = d α`.
2. `1c-2` (Remark 6.2 §9.10): Frobenius minor vanishing & ideal membership `I_low + Frob(I_high)`,
   prime-`q` lifting into `I_vert ⊔ (I_high^q ⊔ (q))`, and 3-minor Plücker identity.
3. `2c-1` (Prop. 6.4): power-count margin `< N k / 10`, two-variable `𝔽_q`-linear pencil minor
   expansion into `l₀²` coordinate minors, and coordinate-ratio field descent `[P(α):P]=1 ⇒ α ∈ P`.
4. `4e-3` (Lemma 5.3 & Prop. 5.4): distant-band retention `r' ≤ (4/ε)(C₁ h'² + C₀ e^{-Y})` and
   saturated integral image bridge.
5. `4e-2` (§4.6 & Lemma 5.1): compositum Galois embedding `Gal(L_aux/RF₁) ↪ Gal(P₀/R)` preserving
   abelianness and surjective finite-group uniform-average pushforward.
6. `1c-1` (Prop. 6.3): Chebotarev band-sum limit `(t₁ - t₂)(ℓ₁ - ℓ₂)/(n h)` and single-place `1/n`
   error scaling `ω / (1/n) ≤ α τ₀² / 10`.
7. `4e-4` (Lemmas 4.3 & 4.5): `m = 2` differential inequality `dg ≤ (b τ / k_j)(ΔF - ΔV)` and
   averaged-placement one-sided `limsup` derivative bound `≤ -S_g`. -/
theorem prop64_block5_final_list2_steps :
    ((∀ {ι : Type*} (s : Finset ι) (w x : ι → ℝ),
      (∀ i ∈ s, 0 < w i) → (∀ i ∈ s, x i ≤ 0) →
      0 ≤ ∑ i ∈ s, w i * x i → ∀ i ∈ s, x i = 0) ∧
     (∀ S_pos S_neg A B α C : ℝ,
      S_pos ≤ A + B + 2 * α * C →
      S_neg ≤ A + B - 2 * α * C →
      S_pos + S_neg = 2 * (A + B) →
      S_pos = A + B + 2 * α * C ∧
      S_neg = A + B - 2 * α * C ∧
      (α ≠ 0 → C = (S_pos - S_neg) / (4 * α))) ∧
     (∀ {d : ℕ} (C₁ C₂ M_bar : Matrix (Fin d) (Fin d) ℝ) (α : ℝ),
      IsUnit C₁.det → IsUnit C₂.det →
      C₁ᵀ * M_bar * C₂ = α • (C₁ᵀ * C₂) →
      M_bar.trace = (d : ℝ) * α)) ∧
    ((∀ {R : Type*} [CommRing R] (Frob : R →+* R) (x_j x_l y_j y_l y₀_j y₀_l : R),
      ((x_j = Frob y_j ∧ x_l = Frob y_l) → x_j * Frob y_l - x_l * Frob y_j = 0) ∧
      x_j * Frob y_l - x_l * Frob y_j ∈
        Ideal.span ({x_j - Frob y₀_j, x_l - Frob y₀_l, Frob (y_l - y₀_l), Frob (y_j - y₀_j)} : Set R)) ∧
     (∀ {R : Type*} [CommRing R] {q : ℕ}, Nat.Prime q →
      ∀ (I_vert I_high : Ideal R) (x_j x_l y_j y_l α_j α_l β_j β_l : R),
        x_j - α_j ∈ I_vert → x_l - α_l ∈ I_vert →
        y_j - β_j ∈ I_high → y_l - β_l ∈ I_high →
        β_j ^ q - α_j ∈ Ideal.span {(q : R)} → β_l ^ q - α_l ∈ Ideal.span {(q : R)} →
        x_j * y_l ^ q - x_l * y_j ^ q ∈ I_vert ⊔ (I_high ^ q ⊔ Ideal.span {(q : R)})) ∧
     (∀ {R : Type*} [CommRing R] {l₀ : ℕ} (x y : Fin l₀ → R) (q : ℕ) (i j l : Fin l₀),
      x i * (x j * y l ^ q - x l * y j ^ q) +
      x j * (x l * y i ^ q - x i * y l ^ q) +
      x l * (x i * y j ^ q - x j * y i ^ q) = 0)) ∧
    ((∀ (l₀ : ℕ) (c_star ξ t N k q : ℝ),
      0 < t → 0 < N → 0 < k → 1 ≤ q →
      (l₀ : ℝ) ^ 2 * c_star + 2 * ξ + 2 * t < 1 / 10 →
      ((l₀ : ℝ) ^ 2 * c_star + t) * N * k + k * (ξ * N) + k * (ξ * (q * N)) / q <
        N * k / 10) ∧
     (∀ {k R : Type*} [Field k] [Fintype k] [CommRing R] [Algebra k R]
      {l₀ : ℕ} (c d : Fin l₀ → k) (x y : Fin l₀ → R),
      let q : ℕ := Fintype.card k
      let P₀ : (Fin l₀ → R) → R := fun z => ∑ j : Fin l₀, algebraMap k R (c j) * z j
      let P₁ : (Fin l₀ → R) → R := fun z => ∑ l : Fin l₀, algebraMap k R (d l) * z l
      P₀ x * (P₁ y) ^ q - P₁ x * (P₀ y) ^ q =
        ∑ j : Fin l₀, ∑ l : Fin l₀,
          algebraMap k R (c j * d l) * (x j * y l ^ q - x l * y j ^ q)) ∧
     (∀ {P K : Type*} [Field P] [Field K] [Algebra P K] {l₀ : ℕ}
      (Y : Fin l₀ → K) (j₀ : Fin l₀),
      Y j₀ ≠ 0 →
      (∀ j : Fin l₀, j ≠ j₀ →
        Module.finrank P (IntermediateField.adjoin P ({Y j / Y j₀} : Set K)) = 1) →
      ∀ j : Fin l₀, ∃ c : P, algebraMap P K c = Y j / Y j₀)) ∧
    ((∀ (r' Y w ε C_0 C_1 C_2 l h' : ℝ),
      0 < ε → 0 ≤ r' →
      Real.exp l * (w + C_2 * h') - w ≤ ε / 4 →
      r' * Real.exp Y * (w + ε / 2) - C_0 ≤
        C_1 * Real.exp Y * h' ^ 2 + r' * Real.exp (Y + l) * (w + C_2 * h') →
      r' ≤ (4 / ε) * (C_1 * h' ^ 2 + C_0 * Real.exp (-Y))) ∧
     (∀ (degSatH degSatH' degKer A_old A_new : ℝ),
      degSatH - degKer ≤ degSatH' → degKer ≤ 0 → 0 < A_old → 0 < A_new →
      (-degSatH') / A_new ≤ (A_old / A_new) * ((-degSatH) / A_old))) ∧
    ((∀ {R RF₁ P₀ L_aux : Type*} [Field R] [Field RF₁] [Field P₀] [Field L_aux]
      [Algebra R RF₁] [Algebra RF₁ L_aux] [Algebra R P₀] [Algebra P₀ L_aux] [Algebra R L_aux]
      [IsScalarTower R RF₁ L_aux] [IsScalarTower R P₀ L_aux] [Normal R P₀],
      Algebra.adjoin RF₁ (Set.range (algebraMap P₀ L_aux)) = ⊤ →
      ∃ ι : (L_aux ≃ₐ[RF₁] L_aux) →* (P₀ ≃ₐ[R] P₀),
        Function.Injective ι ∧
        (IsMulCommutative (P₀ ≃ₐ[R] P₀) → IsMulCommutative (L_aux ≃ₐ[RF₁] L_aux))) ∧
     (∀ {G₁ G₂ V : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
      [AddCommGroup V] [Module ℝ V]
      (φ : G₁ →* G₂), Function.Surjective φ → ∀ (f : G₂ → V),
      ((Fintype.card G₁ : ℝ)⁻¹) • ∑ g : G₁, f (φ g) =
        ((Fintype.card G₂ : ℝ)⁻¹) • ∑ h : G₂, f h)) ∧
    (∀ (n h : ℕ), 0 < n → 0 < h →
      ∀ (ℓ₁ ℓ₂ t₁ t₂ : ℝ) (S : ℝ → ℝ) (C_M : ℝ),
        Filter.Tendsto (fun X : ℝ => S X - Real.log X / (h : ℝ)) Filter.atTop (nhds C_M) →
        ∀ (v₁ v₂ : ℕ → ℝ), (∀ k, 0 < v₁ k) → (∀ k, 0 < v₂ k) →
        Filter.Tendsto (fun k : ℕ => v₂ k / v₁ k) Filter.atTop Filter.atTop →
        let v₁_plus : ℕ → ℝ := fun k => Real.exp ℓ₁ * v₁ k
        let v₂_plus : ℕ → ℝ := fun k => Real.exp ℓ₂ * v₂ k
        Filter.Tendsto
          (fun k : ℕ => (t₁ - t₂) * ((S (v₂ k / v₁ k) - S (v₂_plus k / v₁_plus k)) / (n : ℝ)))
          Filter.atTop
          (nhds ((t₁ - t₂) * (ℓ₁ - ℓ₂) / ((n * h : ℕ) : ℝ))) ∧
        (∀ (α τ₀ ω : ℝ), ω ≤ α * τ₀ ^ 2 / (10 * (n : ℝ)) →
          ω / (1 / (n : ℝ)) ≤ α * τ₀ ^ 2 / 10)) ∧
    ((∀ (ΔV ΔF dg k_j b τ : ℝ) (ΔV_T ΔF_T e err : ℝ → ℝ),
      0 < k_j →
      Filter.Tendsto e Filter.atTop (nhds 0) →
      Filter.Tendsto err Filter.atTop (nhds 0) →
      (∀ᶠ T' : ℝ in Filter.atTop, ΔV_T T' ≤ ΔV * ((T' * k_j - b * τ + e T') / k_j)) →
      (∀ᶠ T' : ℝ in Filter.atTop, ΔF_T T' = ΔF * ((T' * k_j - b * τ) / k_j)) →
      (∀ᶠ T' : ℝ in Filter.atTop, ΔV_T T' - ΔF_T T' = -T' * (ΔF - ΔV) + dg + err T') →
      dg ≤ (b * τ / k_j) * (ΔF - ΔV)) ∧
     (∀ (ρ₀ S_g C : ℝ) (ρ_val : ℝ → ℝ),
      (∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ρ_val δ ≤ ρ₀ - δ * S_g + C * δ ^ 2) →
      (∀ ε > 0, ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), (ρ_val δ - ρ₀) / δ ≤ -S_g + ε) ∧
      (Filter.IsCoboundedUnder (· ≤ ·) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (fun δ => (ρ_val δ - ρ₀) / δ) →
        Filter.limsup (fun δ => (ρ_val δ - ρ₀) / δ) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) ≤ -S_g))) :=
  ⟨Proofs.step_4e1_nonpos_weight_parallelogram_trace,
   Proofs.step_1c2_frobenius_minor_vanishing_and_ideal,
   Proofs.step_2c1_power_margin_pencil_minor_field_descent,
   Proofs.step_4e3_distant_band_and_saturated_bridge,
   Proofs.step_4e2_compositum_galois_and_group_pushforward,
   fun n h hn hh ℓ₁ ℓ₂ t₁ t₂ S C_M hcheb v₁ v₂ hv₁ hv₂ hrat =>
     Proofs.step_1c1_chebotarev_band_sum_and_place_error n h hn hh ℓ₁ ℓ₂ t₁ t₂ S C_M hcheb v₁ v₂ hv₁ hv₂ hrat,
   Proofs.step_4e4_m2_diff_ineq_and_onesided_deriv⟩

/-- **Block 5 Additional Algebraic & Analytic Steps (`prop64_block5_list2_algebra_extras`,
`TeX 2350–2360, 2694–2696, 3325–3328, 3600–3612, 3699–3705, 3808–3868`):**
Unconditional pure-Mathlib proofs of 8 additional non-overlapping Section 4–6 steps:
1. Lemma 4.5 conjugation + inverse average equals `U ⧸ T` coset average, is self-adjoint & central;
2. Lemma 4.6 real linear contraction with `trace A = finrank ℝ W` equals `LinearMap.id`;
3. Prop. 5.4 totally real norm-one rescaling `∏_τ (τ x^g / N_{E/ℚ}(x))² = 1`;
4. Prop. 6.3 single-place `1/n` rank-ratio invariance & excess-length bound `< γ v`;
5. Prop. 6.4 nilpotent radical-ideal linear containment `I^m ≤ J ⇒ I^(m*k) ≤ J^k`;
6. Prop. 6.4 inertia-degree multiplicativity & unramified splitting count `W_above.card = h`;
7. Prop. 6.4 pullback sup-norm non-expansiveness & matrix denominator clearing;
8. Prop. 6.4 integer torsion clearing preserving Eq. `(6.6)` with zero loss. -/
theorem prop64_block5_list2_algebra_extras :
    (∀ {U S : Type*} [Group U] [Fintype U]
      [Ring S] [StarRing S] [Algebra ℝ S] [StarModule ℝ S]
      (T : Subgroup U) [T.Normal] (T_S : U →* Sˣ),
      (∀ u : U, star ((T_S u : Sˣ) : S) = ((T_S u⁻¹ : Sˣ) : S)) →
      ∀ (a : U), (∀ t : T, (T_S a : S) * (T_S (t : U) : S) = (T_S (t : U) : S) * (T_S a : S)) →
      ∀ (rep : U ⧸ T → U), (∀ q : U ⧸ T, (rep q : U ⧸ T) = q) →
      let M : S :=
        ((2 * Fintype.card U : ℝ)⁻¹) •
          ∑ v : U, (((T_S (v * a * v⁻¹) : Sˣ) : S) + ((T_S (v * a⁻¹ * v⁻¹) : Sˣ) : S))
      M = ((2 * Fintype.card (U ⧸ T) : ℝ)⁻¹) •
            ∑ q : U ⧸ T, (((T_S (rep q * a * (rep q)⁻¹) : Sˣ) : S) +
                          ((T_S (rep q * a⁻¹ * (rep q)⁻¹) : Sˣ) : S)) ∧
      star M = M ∧
      ∀ g : U, ((T_S g : Sˣ) : S) * M = M * ((T_S g : Sˣ) : S)) ∧
    (∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (A : W →ₗ[ℝ] W), (∀ x : W, ‖A x‖ ≤ ‖x‖) →
      LinearMap.trace ℝ W A = (Module.finrank ℝ W : ℝ) →
      A = LinearMap.id) ∧
    (∀ {E : Type*} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
      (x : E), x ≠ 0 →
      let g : ℕ := Module.finrank ℚ E
      let Q : (E →+* ℝ) → ℝ := fun τ => (τ x ^ g / (Algebra.norm ℚ x : ℝ)) ^ 2
      (∀ τ : E →+* ℝ, 0 < Q τ) ∧
      (∏ τ : E →+* ℝ, Q τ) = 1) ∧
    (∀ {n N : ℕ}, 0 < n →
      ∀ {D₁ ρ γ v Q₀ : ℝ}, 0 < ρ → 1 < Q₀ →
      ∀ (rank_low len_ex q : ℝ), 0 < rank_low →
      len_ex ≤ 2 * (N : ℝ) * D₁ * rank_low → Q₀ < q →
      2 * (n : ℝ) * (N : ℝ) * D₁ / (ρ * Real.log q) < γ * v →
      (∀ a b : ℝ, ((1 / (n : ℝ)) * a) / ((1 / (n : ℝ)) * b) = a / b) ∧
      len_ex / (((ρ * Real.log q) / (n : ℝ)) * rank_low) < γ * v) ∧
    (∀ {R : Type*} [CommRing R] (I J : Ideal R) (m k : ℕ), I ^ m ≤ J → I ^ (m * k) ≤ J ^ k) ∧
    (∀ {β : Type*} (f_down f_up h : ℕ) (W_above : Finset β) (e f : β → ℕ),
      (∀ w' ∈ W_above, e w' = 1) → (∀ w' ∈ W_above, f w' = 1) →
      ∑ w' ∈ W_above, e w' * f w' = h →
      (f_down * f_up = 1 ↔ f_down = 1 ∧ f_up = 1) ∧ W_above.card = h) ∧
    (∀ {Idx_inf X_src X_tgt : Type*} [Fintype Idx_inf] [Nonempty Idx_inf]
      (s : X_src → X_tgt) (f : Idx_inf → X_tgt → ℝ) (C : Idx_inf → ℝ),
      (∀ σ x, f σ x ≤ C σ) →
      (∀ (σ : Idx_inf) (z : X_src), f σ (s z) ≤ Finset.univ.sup' Finset.univ_nonempty C) ∧
      (∀ {R : Type*} [CommRing R] {m : ℕ} (W_mat A_mat M_mat : Matrix (Fin m) (Fin m) R) (d_N : R),
        W_mat * A_mat = M_mat →
        (d_N • W_mat) * A_mat = M_mat * (d_N • (1 : Matrix (Fin m) (Fin m) R)))) ∧
    (∀ {E H W : Type} [Field E] [NumberField E] [Group H] [Fintype H]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (𝒪 : Subring E) (ν : E →+* ℝ) {r : ℕ}
      (c : Fin r → ℝ) (ζ : Fin r × H → W) (K_bound : ℝ)
      (v : Fin r × H → 𝒪) (m : ℕ), 0 < m →
      ‖∑ i : Fin r, ∑ a : H, (c i * ν (((m : 𝒪) * v (i, a) : 𝒪) : E)) • ζ (i, a)‖ ^ 2 ≤
        K_bound * ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (((m : 𝒪) * v (i, a) : 𝒪) : E)| ^ 2 →
      ‖∑ i : Fin r, ∑ a : H, (c i * ν (v (i, a) : E)) • ζ (i, a)‖ ^ 2 ≤
        K_bound * ∑ i : Fin r, ∑ a : H, ∑ τ : E →+* ℝ, |τ (v (i, a) : E)| ^ 2) :=
  ⟨fun T _ T_S hu a hc rep hr => Proofs.sec4_conj_avg_commutes_and_selfadjoint T T_S hu a hc rep hr,
   fun A hc ht => Proofs.sec4_trace_contraction_eq_id A hc ht,
   fun x hx => Proofs.sec5_norm_one_totally_real_rescaling x hx,
   fun {_n _N} hn {_D₁ _ρ _γ _v _Q₀} hρ hQ₀ rl le q hr hl hq hb =>
     Proofs.sec63_placewise_excess_length_bound hn hρ hQ₀ rl le q hr hl hq hb,
   fun I J m k h => Proofs.sec64_radical_ideal_nilpotent_linear I J m k h,
   fun fd fu h W e f he hf hs => Proofs.sec64_galois_deg_one_places_split_below fd fu h W e f he hf hs,
   fun s f C hf => Proofs.sec64_pullback_metric_nonexpansive_and_matrix_clear s f C hf,
   fun {_E _H _W} _ _ _ _ _ _ 𝒪 ν {_r} c ζ K v m hm hb =>
     Proofs.sec64_torsion_clear_preserves_relation_bound 𝒪 ν c ζ K v m hm hb⟩

/-- **Block 5 Section 4–5 Deep Deductions (`prop64_block5_sec45_deep_deductions`,
`TeX 1959–2004, 2719–2820, 2892–3402`):**
Unconditional pure-Mathlib proofs of four Section 4–5 deductions:
1. Connected circle section `σ : Circle →* T` and Lemma 4.2 period-lattice lift & faithful-coordinate
   derivation of `hconj`, `hc2_mem`, `hlam_c2`;
2. Pairwise-orthogonal block-subspace projection builder (`P_blk, P₁, P₂`, `∑ P_blk = P₁ + P₂`,
   `∑ finrank (V_blk s) = finrank W₁ + finrank W₂`);
3. Central-idempotent pointwise fixing of `V_S` and `W_S` and mutual orthogonality `W_S ⊥ W_{S'}`
   (note: the supporting secant/two-placement/compressed-trace theorem
   `sec4_block_variation_placements_and_projected_trace` lives separately in
   `Block5Sec45DeepDeductions.lean`);
4. Lemma 5.1 Moret–Bailly local formal-group logarithm nontorsion + positive rank + abelian eligible
   tower, and Lemmas 5.2–5.3 / Prop. 5.4 derivation of `hbridge0`, `hbridge`, and `hpre_retain`. -/
theorem prop64_block5_sec45_deep_deductions :
    (∀ {ι_pl : Type*} [Fintype ι_pl] (i₀ : ι_pl)
      (T : Subgroup (ι_pl → Circle)),
      (∀ t : ι_pl → Circle,
        (∀ m : ι_pl → ℤ, (∀ s ∈ T, (∏ i : ι_pl, (s i : ℂ) ^ (m i)) = 1) →
          (∏ i : ι_pl, (t i : ℂ) ^ (m i)) = 1) →
        t ∈ T) →
      ∀ (e : ι_pl → ℤ), (∀ i : ι_pl, e i = 1 ∨ e i = -1) →
      (∀ m : ι_pl → ℤ,
        (∀ s ∈ T, (∏ i : ι_pl, (s i : ℂ) ^ (m i)) = 1) →
        ∃ k : ℕ, 0 < k ∧ (k : ℤ) * (∑ i : ι_pl, m i * e i) = 0) →
      ∃ σ : Circle →* T,
        Continuous σ ∧
        (∀ z : Circle, ((σ z : ι_pl → Circle) i₀ : ℂ) = (z : ℂ)) ∧
        ∃ (t_T t_neg1 : T),
          ((t_T : ι_pl → Circle) i₀ : ℂ) = Complex.I ∧
          ((t_neg1 : ι_pl → Circle) i₀ : ℂ) = -1 ∧
          t_T * t_T = t_neg1) ∧
    (∀ {B ι_H : Type*} [Field B] (hodgeType : (B →+* ℂ) → ι_H),
      (∀ o : B →+* ℂ, hodgeType ((starRingEnd ℂ).comp o) ≠ hodgeType o) →
      ∀ {M : Type*} [Field M] [Algebra ℚ M]
        (conjM : M ≃ₐ[ℚ] M), (∀ x : M, conjM (conjM x) = x) →
      ∀ (δ : M), conjM δ = -δ →
      ∀ {U G_fin ι_blk : Type*} [Group U] [Group G_fin]
        (T_sub : Subgroup U) (lam_T : T_sub →* ℂˣ) (t_T t_neg1 : T_sub),
        (lam_T t_T : ℂ) = Complex.I → (lam_T t_neg1 : ℂ) = -1 →
      ∀ (c_U : U) (coord : U →* (ι_blk → (Quaternion ℝ)ˣ) × G_fin),
        Function.Injective coord →
        (∀ t : T_sub, (coord (t : U)).2 = 1) →
        (∀ (t : T_sub) (k : ι_blk),
          (((coord (t : U)).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
            ⟨(lam_T t : ℂ).re, (lam_T t : ℂ).im, 0, 0⟩) →
        (coord c_U).2 * (coord c_U).2 = 1 →
        (∀ k : ι_blk, ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
          (((coord c_U).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
            (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨a, b, 0, 0⟩) →
        let E_alt : M → M → ℚ := fun x y => Algebra.trace ℚ M (δ * x * conjM y)
        let E_alt_conj : M → M → ℚ := fun x y => -E_alt x y
        IsEmpty (B →+* ℝ) ∧
        (∀ o : B →+* ℂ, (starRingEnd ℂ).comp o ≠ o ∧
          (starRingEnd ℂ).comp ((starRingEnd ℂ).comp o) = o) ∧
        ((∀ x y : M, E_alt y x = -E_alt x y) ∧ (∀ x : M, E_alt x x = 0) ∧
          (∀ x y : M, E_alt_conj (conjM x) (conjM y) = E_alt x y)) ∧
        (∀ (a b u v : ℝ), a ^ 2 + b ^ 2 = 1 →
          let q : Quaternion ℝ := ⟨0, 0, 1, 0⟩ * ⟨a, b, 0, 0⟩
          q * q = -1 ∧ q⁻¹ = -q ∧ q * ⟨u, v, 0, 0⟩ * q⁻¹ = ⟨u, -v, 0, 0⟩) ∧
        c_U * (t_T : U) * c_U⁻¹ = ((t_T⁻¹ : T_sub) : U) ∧
        (∃ hc2_mem : c_U * c_U ∈ T_sub, (lam_T ⟨c_U * c_U, hc2_mem⟩ : ℂ) = -1)) ∧
    (∀ {W ι_blk : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      [Fintype ι_blk] (V_blk : ι_blk → Submodule ℝ W) (W₁ W₂ : Submodule ℝ W),
      (∀ s t : ι_blk, s ≠ t → ∀ x ∈ V_blk s, ∀ y ∈ V_blk t, inner ℝ x y = 0) →
      (∀ u ∈ W₁, ∀ v ∈ W₂, inner ℝ u v = 0) →
      (⨆ s : ι_blk, V_blk s) = W₁ ⊔ W₂ →
      let P_blk : ι_blk → (W →L[ℝ] W) := fun s => (V_blk s).starProjection
      let P₁ : W →L[ℝ] W := W₁.starProjection
      let P₂ : W →L[ℝ] W := W₂.starProjection
      (∀ s, P_blk s * P_blk s = P_blk s ∧ star (P_blk s) = P_blk s ∧
        LinearMap.range (P_blk s).toLinearMap = V_blk s) ∧
      (∀ s t, s ≠ t → P_blk s * P_blk t = 0) ∧
      (P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ ∧ P₁ * P₂ = 0 ∧
        LinearMap.range P₁.toLinearMap = W₁ ∧ LinearMap.range P₂.toLinearMap = W₂) ∧
      (∑ s : ι_blk, P_blk s = P₁ + P₂) ∧
      (∑ s : ι_blk, Module.finrank ℝ (V_blk s) = Module.finrank ℝ W₁ + Module.finrank ℝ W₂)) ∧
    (∀ {W ι_blk : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (P_cent : ι_blk → (W →L[ℝ] W)),
      (∀ s, star (P_cent s) = P_cent s) →
      (∀ s (x : W), ‖P_cent s x‖ ≤ ‖x‖) →
      (∀ s t, s ≠ t → P_cent s * P_cent t = 0) →
      ∀ (V_S : ι_blk → Submodule ℝ W),
      (∀ s,
        LinearMap.trace ℝ (V_S s)
          ((V_S s).orthogonalProjectionOnto.toLinearMap ∘ₗ
            (P_cent s).toLinearMap ∘ₗ (V_S s).subtype) =
          (Module.finrank ℝ (V_S s) : ℝ)) →
      ∀ {Idx_act : Type*} (act : Idx_act → (W →L[ℝ] W)),
      (∀ s a, P_cent s * act a = act a * P_cent s) →
      let W_S : ι_blk → Submodule ℝ W := fun s =>
        ⨆ a : Idx_act, (V_S s).map (act a).toLinearMap
      (∀ s (x : W), x ∈ V_S s → P_cent s x = x) ∧
      (∀ s (x : W), x ∈ W_S s → P_cent s x = x) ∧
      (∀ s t, s ≠ t → ∀ x ∈ W_S s, ∀ y ∈ W_S t, inner ℝ x y = 0)) ∧
    (∀ {A_Laux W_Q ι_p : Type} [AddCommGroup A_Laux]
      [AddCommGroup W_Q] [Module ℚ W_Q] [FiniteDimensional ℚ W_Q] [Nonempty ι_p]
      (A_v : ι_p → Type) [∀ v, AddCommGroup (A_v v)]
      (V_v : ι_p → Type) [∀ v, AddCommGroup (V_v v)] [∀ v, Module ℚ (V_v v)]
      (loc : ∀ v, A_Laux →+ A_v v) (U_v : ∀ v, AddSubgroup (A_v v))
      (log_v : ∀ v, U_v v →+ V_v v), (∀ v, Function.Injective (log_v v)) →
      ∀ (P_glob : A_Laux), (∀ v, loc v P_glob ∈ U_v v) → (∀ v, loc v P_glob ≠ 0) →
      ∀ (toVec : A_Laux →+ W_Q),
        (∀ x : A_Laux, toVec x = 0 → ∃ n : ℕ, 0 < n ∧ n • x = 0) →
      ∀ {R RF₁ P₀ L_aux : Type} [Field R] [Field RF₁] [Field P₀] [Field L_aux]
        [Algebra R RF₁] [Algebra RF₁ L_aux] [Algebra R P₀] [Algebra P₀ L_aux] [Algebra R L_aux]
        [IsScalarTower R RF₁ L_aux] [IsScalarTower R P₀ L_aux] [Normal R P₀],
        Algebra.adjoin RF₁ (Set.range (algebraMap P₀ L_aux)) = ⊤ →
        IsMulCommutative (P₀ ≃ₐ[R] P₀) →
      ∀ {T_c J H : Type} [Group J] [Group H] [Fintype J] [Fintype H] [DecidableEq H]
        (g : ℕ) (hg : 1 ≤ g)
        (B' : Fin g → ℝ) (C0_tc : T_c → ℝ), (∀ t, 0 ≤ C0_tc t) →
        ∀ (C_minus C_plus : Fin g → T_c → ℝ), (∀ i t, 0 ≤ C_plus i t) →
        ∀ (degH0 degH0' degK0 Aold0 Anew0 : T_c → ℝ),
          (∀ t, degH0 t - degK0 t ≤ degH0' t) → (∀ t, degK0 t ≤ 0) →
          (∀ t, 0 < Aold0 t) → (∀ t, 0 < Anew0 t) →
          (∀ t, Aold0 t / Anew0 t ≤ B' ⟨0, hg⟩) →
          (∀ t, C0_tc t = (-degH0 t) / Aold0 t) →
          (∀ t, C_minus ⟨0, hg⟩ t = (-degH0' t) / Anew0 t) →
        ∀ (degHbr degHbr' degKbr Aoldbr Anewbr : Fin g → T_c → ℝ),
          (∀ (i : Fin g), i.val + 1 < g → ∀ t, degHbr i t - degKbr i t ≤ degHbr' i t) →
          (∀ (i : Fin g), i.val + 1 < g → ∀ t, degKbr i t ≤ 0) →
          (∀ (i : Fin g), i.val + 1 < g → ∀ t, 0 < Aoldbr i t) →
          (∀ (i : Fin g), i.val + 1 < g → ∀ t, 0 < Anewbr i t) →
          (∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
            Aoldbr i t / Anewbr i t ≤ B' ⟨i.val + 1, hi⟩) →
          (∀ (i : Fin g), i.val + 1 < g → ∀ t, C_plus i t = (-degHbr i t) / Aoldbr i t) →
          (∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
            C_minus ⟨i.val + 1, hi⟩ t = (-degHbr' i t) / Anewbr i t) →
        ∀ (π : J →* H), Function.Surjective π → ∀ (a_row : H)
          (A_ret_unit degDual C_g_minus η_ret ρ_plus : ℝ)
          (f_old_last f_new_last K_last n_last a_last c_last b_last β_last δ_last : ℝ),
          0 < A_ret_unit → 0 < K_last → 0 < a_last → 0 < c_last →
          0 < b_last + β_last → 0 < c_last + δ_last →
          f_new_last ≤ n_last * f_old_last →
          f_old_last / (K_last * ((b_last + β_last) * (c_last + δ_last))) ≤ C_g_minus →
          0 ≤ n_last →
          ((-degDual) / (((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * A_ret_unit) ≤
            f_new_last / (K_last * (a_last * c_last)) + η_ret * ρ_plus) →
        (∀ (v : ι_p) (n : ℕ), 0 < n → n • loc v P_glob ≠ 0) ∧
        (∀ n : ℕ, 0 < n → n • P_glob ≠ 0) ∧
        toVec P_glob ≠ 0 ∧
        1 ≤ Module.finrank ℚ W_Q ∧
        IsMulCommutative (L_aux ≃ₐ[RF₁] L_aux) ∧
        (∀ t : T_c, C_minus ⟨0, hg⟩ t ≤ B' ⟨0, hg⟩ * C0_tc t) ∧
        (∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
          C_minus ⟨i.val + 1, hi⟩ t ≤ B' ⟨i.val + 1, hi⟩ * C_plus i t) ∧
        ((-degDual) / (((Fintype.card J : ℝ) / (Fintype.card H : ℝ)) * A_ret_unit) ≤
          (n_last * (b_last + β_last) * (c_last + δ_last) / (a_last * c_last)) * C_g_minus +
            η_ret * ρ_plus)) :=
  ⟨fun i₀ T hd e he hh => Proofs.sec4_connected_circle_section_of_hecke_exponents i₀ T hd e he hh,
   fun {_B _ιH} _ hT hh {_M} _ _ cM hci δ hδ {_U _G _ιB} _ _ Ts lT tT tn1 hlt hln cU cd hci' hTf hTb hcf hcb =>
     Proofs.sec4_lemma42_period_lift_derives_conj_and_sign hT hh cM hci δ hδ Ts lT tT tn1 hlt hln cU cd hci' hTf hTb hcf hcb,
   fun V W₁ W₂ ho h12 hs => Proofs.sec4_construct_orth_proj_sum_of_subspaces V W₁ W₂ ho h12 hs,
   fun {_W _ιB} _ _ _ Pc hPs hPc hPo VS hVt {_Ia} act hca =>
     Proofs.sec4_central_idempotent_fixes_WS_and_orth Pc hPs hPc hPo VS hVt act hca,
   fun {_A _W _ι} _ _ _ _ _ Av _ Vv _ _ loc Uv logv hli Pg hPm hPn tV hkt {_R _RF _P0 _La} _ _ _ _ _ _ _ _ _ _ _ _ hc hab
       {_Tc _J _H} _ _ _ _ _ g hg B' C0 hC0 Cm Cp hCp d0 d0' k0 Ao0 An0 hd0 hk0 hAo0 hAn0 hAr0 hC0e hCm0
       dbr dbr' kbr Aob Anb hdbr hkbr hAob hAnb hArb hCpe hCme π hs ar Aru dD Cgm η ρ fo fn Kl nl al cl bl βl δl
       hAru hKl hal hcl hbβ hcδ hfl hCg hnl hrr =>
     Proofs.sec5_moret_bailly_nontorsion_tower_and_masked_stages Av Vv loc Uv logv hli Pg hPm hPn tV hkt hc hab
       g hg B' C0 hC0 Cm Cp hCp d0 d0' k0 Ao0 An0 hd0 hk0 hAo0 hAn0 hAr0 hC0e hCm0
       dbr dbr' kbr Aob Anb hdbr hkbr hAob hAnb hArb hCpe hCme π hs ar Aru dD Cgm η ρ fo fn Kl nl al cl bl βl δl
       hAru hKl hal hcl hbβ hcδ hfl hCg hnl hrr⟩

/-- **Proposition 6.4 End-to-End Assembly from Separated Outside Inputs (`prop64_from_separated_inputs`):**
Chains all six rewritten own-paper steps (`Step4eA`, `Step4eB`, `Step4eC`, `Step2c2`, `Step1c3`,
and `Step3b1`) from the separated cited-input structures in `Inputs.Prop64SeparatedInputs`
directly into `Prop64LowerBoundData ρE ν χ r` and
`r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE)`
(wired directly into `PotentiallyCMSystem`, `SelfAdjointRMSystem`, and `thm_cm_cyclic_reduction`). -/
theorem prop64_from_separated_inputs
    {E H W_mw : Type} [Field E] [NumberField E] [Group H] [Finite H]
    [AddCommGroup W_mw] [Module E W_mw] [FiniteDimensional E W_mw]
    (ρE : Representation E H W_mw) (ν : E →+* ℝ) (χ : H →* ℂˣ) (r : ℕ)
    (hB : Inputs.Prop64SeparatedInputs ρE ν χ r) :
    Prop64LowerBoundData ρE ν χ r ∧
    r ≤ homMultiplicity (oneDimFDRep χ) (baseChangeFDRep (Complex.ofRealHom.comp ν) ρE) :=
  Inputs.prop64_from_separated_inputs ρE ν χ r hB

end BSDArtinCMRM
