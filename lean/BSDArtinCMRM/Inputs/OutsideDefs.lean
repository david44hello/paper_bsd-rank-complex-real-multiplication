-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.BlockEnergyDefs
public import BSDArtinCMRM.Defs.CalibrationDefs
public import BSDArtinCMRM.Defs.Block5BundleDefs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace BSDArtinCMRM.Inputs

open BSDArtinCMRM
open scoped BigOperators Matrix Classical Polynomial

/-! ### Separated Outside-Input Interfaces for Sections 4.1–4.2 and 6.3–6.4 (`Inputs/OutsideDefs.lean`)

States ONLY the cited outside theorems (`GoelRM`, `GoelCM`, `ChenRM`, `OAIRH`, `ChandlerGL`,
and standard algebraic number theory: Hecke character uniqueness, Chebotarev density, Prime Ideal
Theorem, closed-embedding descent) in their actual printed scope, with zero own-paper deductions
bundled inside them:
1. **`OutsideSec4LiftData` (Section 4.1–4.2, Lemma 4.2, `TeX 1743–1803, 1938–2005`):**
   - Full non-finite ambient phase group `K_grp`, open connected torus `T_grp`, finite-index
     extension `K_N = 𝒦_{[N]}` (`Finite (K_N ⧸ T_grp.subgroupOf K_N)`), unitary Hecke characters
     `ψ_hecke` with `[GoelRM Prop. 2.1]` ordered prime returns and independent cited Hecke
     character uniqueness (NOT assuming angular-power annihilation on `T_tor`!),
   - Actual wreath-product **block permutation group** `BlockPermGrp perm_blk` (`TeX 1803`),
   - 2-object groupoid frame functor `b_frame` (`src tgt : Bool`) avoiding any single-homomorphism
     obstruction on `M = ℚ(i), E = ℚ` (`TeX 1767–1777, 1974–1998`),
   - Full non-finite preimage `J_full := { u : U_grp | (coord_U u).2 ∈ Gal_NB }` (CONTAINING
     `T_grp` and the connected circle `S¹`!) with unconditional `π_full` and `γ_full` (no pre-shrunk
     finite `J` input!).
2. **`OutsidePairEquivData` (Section 6.3–6.4 Equivariance, `TeX 3491–3516, 3699–3770, 3851–3861`):**
   - Unconditional data (never guarded by failure of equivariance),
   - Chebotarev prime-place count `d_q(f)` (band-sum limit proved in `Step1c3`),
   - Actual characteristic-`q` thick-point jet ring `R_jet` with coordinate elements `X_jet, Y_jet`
     and nilpotent thick-point ideals `I_low, I_high` (ideal containment `[G, H^q] ∈ I_low + I_high^q`
     and nilpotency of remainders PROVED in `Step1c3`, never assumed!),
   - Whole-interval `[ChandlerGL §9.11]` + `[OAIRH Cor. 5.55]` (`1/n_B` place scaling) bounds.
3. **`OutsideDescentData` (Section 6.4 Field of Definition & Descent, `TeX 3518–3559, 3773–3848`):**
   - Explicit split prime supply (`∀ q ∈ Q_dr_seq n, Nat.Prime q`),
   - Actual fiber `(Places_P x).filter (fun w' => below_P w' = w)` (no separate unlinked `W_above`),
   - Explicit shortening formula `phiQ q y₀ y₁ := y₀ * y₁ ^ q - y₁ * y₀ ^ q` acting on actual
     characteristic-`q` thick-point jet rings `R_jet_v` over `AdjoinRoot (g_fac w w' v)` (unitness
     and vanishing kernel on `deg > 1` PROVED in `Step2c2`!).
4. **`OutsideSlopeData` (Section 6.4 Relations, `TeX 3561–3594, 3863–3888`):**
   - Unconditional `B`-sections & monic Gröbner division `W_mat * A_mat = M_mat` on `A/B` PRIOR
     to pullback, and unconditional wide cuts `B_cut : ℕ → Fin s0 → ConcreteGramLattice` (shared
     across all relations!),
   - Explicit `[ChandlerGL (9.19)]` matrix `mat919` (positive-definiteness PROVED at every real
     embedding `τ` in `Step3b1`!),
   - Actual `B`-rational pullback `pullback_s` along `s_v(z) = ∑ (k v_i) z_i` with pullback
     non-expansion and commutative factorization diagram binding `S_int * T_int` directly to
     `pullback_s (act_H H_int)`!
-/

/-! ### 1. Wreath-Product Block Permutation Group (`TeX 1803`) & Section 4.1–4.2 Outside Data -/

/-- Ambient compact block permutation group `((ι_blk → (Quaternion ℝ)ˣ) ⋊ G_fin)` (`TeX 1803`)
for a finite-label permutation action `perm_blk : G_fin →* Equiv.Perm ι_blk`.
Multiplication is `(u₁, g₁) * (u₂, g₂) = (fun k => u₁ k * u₂ (perm_blk g₁⁻¹ k), g₁ * g₂)`. -/
@[ext]
structure BlockPermGrp {ι_blk G_fin : Type} [Group G_fin]
    (perm_blk : G_fin →* Equiv.Perm ι_blk) where
  blk : ι_blk → (Quaternion ℝ)ˣ
  fin : G_fin

instance instGroupBlockPermGrp {ι_blk G_fin : Type} [Group G_fin]
    (perm_blk : G_fin →* Equiv.Perm ι_blk) : Group (BlockPermGrp perm_blk) where
  one := ⟨fun _ => 1, 1⟩
  mul x y := ⟨fun k => x.blk k * y.blk (perm_blk x.fin⁻¹ k), x.fin * y.fin⟩
  inv x := ⟨fun k => (x.blk (perm_blk x.fin k))⁻¹, x.fin⁻¹⟩
  mul_assoc x y z := by
    apply BlockPermGrp.ext
    · funext k
      change (x.blk k * y.blk (perm_blk x.fin⁻¹ k)) * z.blk (perm_blk (x.fin * y.fin)⁻¹ k) =
        x.blk k * (y.blk (perm_blk x.fin⁻¹ k) * z.blk (perm_blk y.fin⁻¹ (perm_blk x.fin⁻¹ k)))
      rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, mul_assoc]
    · exact mul_assoc x.fin y.fin z.fin
  one_mul x := by
    apply BlockPermGrp.ext
    · funext k
      change 1 * x.blk (perm_blk (1 : G_fin)⁻¹ k) = x.blk k
      simp
    · exact one_mul x.fin
  mul_one x := by
    apply BlockPermGrp.ext
    · funext k
      change x.blk k * 1 = x.blk k
      simp
    · exact mul_one x.fin
  inv_mul_cancel x := by
    apply BlockPermGrp.ext
    · funext k
      change (x.blk (perm_blk x.fin k))⁻¹ * x.blk (perm_blk x.fin⁻¹⁻¹ k) = 1
      rw [inv_inv, inv_mul_cancel]
    · exact inv_mul_cancel x.fin

@[simp] lemma BlockPermGrp.one_blk {ι_blk G_fin : Type} [Group G_fin]
    {perm_blk : G_fin →* Equiv.Perm ι_blk} (k : ι_blk) :
    (1 : BlockPermGrp perm_blk).blk k = 1 := rfl

@[simp] lemma BlockPermGrp.one_fin {ι_blk G_fin : Type} [Group G_fin]
    {perm_blk : G_fin →* Equiv.Perm ι_blk} :
    (1 : BlockPermGrp perm_blk).fin = 1 := rfl

@[simp] lemma BlockPermGrp.mul_blk {ι_blk G_fin : Type} [Group G_fin]
    {perm_blk : G_fin →* Equiv.Perm ι_blk} (x y : BlockPermGrp perm_blk) (k : ι_blk) :
    (x * y).blk k = x.blk k * y.blk (perm_blk x.fin⁻¹ k) := rfl

@[simp] lemma BlockPermGrp.mul_fin {ι_blk G_fin : Type} [Group G_fin]
    {perm_blk : G_fin →* Equiv.Perm ι_blk} (x y : BlockPermGrp perm_blk) :
    (x * y).fin = x.fin * y.fin := rfl

@[simp] lemma BlockPermGrp.inv_blk {ι_blk G_fin : Type} [Group G_fin]
    {perm_blk : G_fin →* Equiv.Perm ι_blk} (x : BlockPermGrp perm_blk) (k : ι_blk) :
    (x⁻¹).blk k = (x.blk (perm_blk x.fin k))⁻¹ := rfl

@[simp] lemma BlockPermGrp.inv_fin {ι_blk G_fin : Type} [Group G_fin]
    {perm_blk : G_fin →* Equiv.Perm ι_blk} (x : BlockPermGrp perm_blk) :
    (x⁻¹).fin = x.fin⁻¹ := rfl

/-- Outside inputs for Section 4.1–4.2 (connected circle section on an arbitrary-dimension torus
`T_grp`, Lemma 4.2 lift `c`, and justified reduction from the **actual non-finite** full preimage
`J_full = 𝒦_{[B]}` to a provably finite quotient/subgroup):
- Takes NO pre-shrunk finite `J` input (`J_full` is defined inside as `{ u | (coord_U u).fin ∈ Gal_NB }`
  and contains `T_grp` and the full circle `S¹`!),
- Derives angular-power annihilation from finite index `[K_N : T_grp] < ∞`, `[GoelRM Prop. 2.1]`
  ordered prime returns into `K_N`, and independent Hecke character uniqueness,
- Uses the actual wreath-product block permutation group `BlockPermGrp perm_blk`,
- Uses the 2-object groupoid frame functor `b_frame` (`src tgt : Bool`) for conjugate pairs. -/
structure OutsideSec4LiftData {H : Type} [Group H] where
  /-- Actual ambient phase group `𝒦` (NOT assumed finite). -/
  K_grp : Type
  [instGroupK : Group K_grp]
  /-- Connected torus component `T = 𝒦°` and finite-index subgroup `K_N = 𝒦_{[N]}` inside `K_grp`. -/
  T_grp : Subgroup K_grp
  K_N : Subgroup K_grp
  hTK_N : T_grp ≤ K_N
  [instFinKN : Finite (K_N ⧸ T_grp.subgroupOf K_N)]
  ι_pl : Type
  [instFinPl : Fintype ι_pl]
  i₀ : ι_pl
  T_tor : Subgroup (ι_pl → Circle)
  eT : T_grp ≃* T_tor
  coord_KN : K_N →* (ι_pl → Circle)
  hcoord_KN_ext : ∀ t : T_grp, coord_KN ⟨(t : K_grp), hTK_N t.2⟩ = (eT t : ι_pl → Circle)
  /-- Integral characters detect the closed subtorus `T_tor`. -/
  hdetect : ∀ t : ι_pl → Circle,
    (∀ m : ι_pl → ℤ, (∀ s ∈ T_tor, (∏ i : ι_pl, (s i : ℂ) ^ (m i)) = 1) →
      (∏ i : ι_pl, (t i : ℂ) ^ (m i)) = 1) →
    t ∈ T_tor
  /-- Unitary Hecke characters `ψ_hecke` over `N`, weight-one Hodge angular exponents `e_hodge` (`±1`),
  `[GoelRM Prop. 2.1]` ordered prime returns into `K_N`, and cited Hecke character uniqueness
  (independent of `T_tor`!). -/
  Place_N : Type
  S_bad_N : Finset Place_N
  ψ_hecke : ι_pl → Place_N → Circle
  e_hodge : ι_pl → ℤ
  he_hodge : ∀ i : ι_pl, e_hodge i = 1 ∨ e_hodge i = -1
  hprime_return : ∀ v : Place_N, v ∉ S_bad_N →
    ∃ f_v : K_N, ∀ i : ι_pl, coord_KN f_v i = ψ_hecke i v
  hhecke_unique : ∀ k : ι_pl → ℤ,
    (∀ v : Place_N, v ∉ S_bad_N → (∏ i : ι_pl, (ψ_hecke i v) ^ (k i)) = 1) →
    ∃ M_ord : ℕ, 0 < M_ord ∧
      ∀ z : Circle, z ^ ((M_ord : ℤ) * (∑ i : ι_pl, k i * e_hodge i)) = 1
  /-- Distinct conjugate Hodge types on the base field `B` of the CM family. -/
  B_field : Type
  ι_H : Type
  [instFieldB : Field B_field]
  hodgeType : (B_field →+* ℂ) → ι_H
  hhodge : ∀ o : B_field →+* ℂ, hodgeType ((starRingEnd ℂ).comp o) ≠ hodgeType o
  /-- Finite-dimensional CM field `M`, complex conjugation `conjM`, imaginary element `i_M`,
  nonzero polarization element `δ_cm`, and full period lattice `Λ_per` (`span ℚ Λ_per = ⊤`). -/
  M_cm : Type
  [instFieldM : Field M_cm]
  [instAlgQM : Algebra ℚ M_cm]
  [instFinM : FiniteDimensional ℚ M_cm]
  conjM : M_cm ≃ₐ[ℚ] M_cm
  hconjM_inv : ∀ x : M_cm, conjM (conjM x) = x
  i_M : M_cm
  hi_M_conj : conjM i_M = -i_M
  δ_cm : M_cm
  hδ_cm_ne : δ_cm ≠ 0
  hδ_cm : conjM δ_cm = -δ_cm
  Λ_per : AddSubgroup M_cm
  hΛ_full : Submodule.span ℚ (Λ_per : Set M_cm) = ⊤
  N_den : ℕ
  hN_den : 0 < N_den
  hΛ_comm : ∀ x ∈ Λ_per, (N_den : ℚ) • conjM x ∈ Λ_per
  /-- Stabilizer subgroup `U_grp ≤ K_grp` (`T_grp ≤ U_grp`), finite-label group `G_fin`,
  block index `ι_blk` with block-permutation action `perm_blk : G_fin →* Equiv.Perm ι_blk`,
  per-block ordered-plane map `i_of_blk`, distinguished block `k₀`, and faithful wreath-product
  coordinates `coord_U : U_grp →* BlockPermGrp perm_blk` (`TeX 1803`). -/
  U_grp : Subgroup K_grp
  hTU : T_grp ≤ U_grp
  hT_norm_U : ∀ (u : U_grp) (t : T_grp), (u : K_grp) * (t : K_grp) * (u : K_grp)⁻¹ ∈ T_grp
  G_fin : Type
  ι_blk : Type
  [instGroupGfin : Group G_fin]
  [instFinGfin : Fintype G_fin]
  [instFinBlk : Fintype ι_blk]
  perm_blk : G_fin →* Equiv.Perm ι_blk
  i_of_blk : ι_blk → ι_pl
  k₀ : ι_blk
  hk₀ : i_of_blk k₀ = i₀
  coord_U : U_grp →* BlockPermGrp perm_blk
  hcoord_inj : Function.Injective coord_U
  hKN_ker : ∀ u : U_grp, (coord_U u).fin = 1 → (u : K_grp) ∈ K_N
  hcoord_T_fin : ∀ t : T_grp, (coord_U ⟨(t : K_grp), hTU t.2⟩).fin = 1
  hcoord_T_blk : ∀ (t : T_grp) (k : ι_blk),
    (((coord_U ⟨(t : K_grp), hTU t.2⟩).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
      ⟨(((eT t : ι_pl → Circle) (i_of_blk k) : ℂ)).re,
       (((eT t : ι_pl → Circle) (i_of_blk k) : ℂ)).im, 0, 0⟩
  /-- 2-object groupoid frame functor `b_frame` between the conjugate pair of objects
  (`false` = `A` with alternating form `E_alt`, `true` = `^c A` with `-E_alt`), defined ONLY on
  allowed `E_fix`-linear polarization-preserving quasi-isogenies (`TeX 1767–1777, 1974–1998`). -/
  c_U : U_grp
  hcoord_c_fin : (coord_U c_U).fin * (coord_U c_U).fin = 1
  he_hodge_conj : ∀ k : ι_blk,
    e_hodge (i_of_blk (perm_blk (coord_U c_U).fin k)) = e_hodge (i_of_blk k)
  /-- Naturality on the identity-label torus `T_grp` (`TeX 1995–1997`): equal entries on each
  conjugate pair `{k, σ_c k}`, proving `c_U` inverts `λ` on ALL of `T_grp` and normalizes `ker(λ)`! -/
  hT_conj_eq : ∀ (t : T_grp) (k : ι_blk),
    (eT t : ι_pl → Circle) (i_of_blk (perm_blk (coord_U c_U).fin k)) =
      (eT t : ι_pl → Circle) (i_of_blk k)
  b_frame : ∀ (_k : ι_blk) (src tgt : Bool) (f : M_cm ≃ₗ[ℚ] M_cm),
    (if src = tgt then
       ∀ m x : M_cm, f (m * x) = m * f x
     else
       ∀ m x : M_cm, f (m * x) = conjM m * f x) →
    (if src = tgt then
       ∀ x y : M_cm, Algebra.trace ℚ M_cm (δ_cm * f x * conjM (f y)) =
         Algebra.trace ℚ M_cm (δ_cm * x * conjM y)
     else
       ∀ x y : M_cm, Algebra.trace ℚ M_cm (δ_cm * f x * conjM (f y)) =
         -Algebra.trace ℚ M_cm (δ_cm * x * conjM y)) →
    (Quaternion ℝ)ˣ
  hb_refl : ∀ (k : ι_blk) (o : Bool) hE hpol,
    b_frame k o o (LinearEquiv.refl ℚ M_cm) hE hpol = 1
  hb_trans : ∀ (k : ι_blk) (o₁ o₂ o₃ : Bool) (f₁ f₂ : M_cm ≃ₗ[ℚ] M_cm)
      hE₁ hpol₁ hE₂ hpol₂ hE₁₂ hpol₁₂,
    b_frame k o₁ o₃ (f₁.trans f₂) hE₁₂ hpol₁₂ =
      b_frame k o₂ o₃ f₂ hE₂ hpol₂ * b_frame k o₁ o₂ f₁ hE₁ hpol₁
  q₁_raw : ι_blk → (Quaternion ℝ)ˣ
  q₂_raw : ι_blk → (Quaternion ℝ)ˣ
  i_c : ι_blk → Quaternion ℝ
  hb_intertwine : ∀ (k : ι_blk) (s : M_cm ≃ₗ[ℚ] M_cm) hE hpol,
    (∀ x : M_cm, s (i_M * x) = (-i_M) * s x) →
    ((b_frame k true false s hE hpol : (Quaternion ℝ)ˣ) : Quaternion ℝ) * i_c k =
      (⟨0, -1, 0, 0⟩ : Quaternion ℝ) * ((b_frame k true false s hE hpol : (Quaternion ℝ)ˣ) : Quaternion ℝ)
  hnat_raw : ∀ (k : ι_blk) hE hpol_tf hpol_ft,
    q₁_raw k * b_frame k true false conjM.toLinearEquiv hE hpol_tf =
      b_frame k false true conjM.toLinearEquiv hE hpol_ft * q₂_raw k
  hc_transport : ∀ k : ι_blk,
    ((q₁_raw k : (Quaternion ℝ)ˣ) : Quaternion ℝ) * (⟨0, 1, 0, 0⟩ : Quaternion ℝ) =
      i_c k * ((q₁_raw k : (Quaternion ℝ)ˣ) : Quaternion ℝ)
  /-- Frame identification on the conjugate pair `{k, σ_c k}` (`TeX 1990–1993`): the two arrows of
  `c_U` have identified entries `b(s) * q₁_raw k` and `q₂_raw k * b(^c s)` (proved EQUAL in `Step4eA`
  by `hnat_raw`, so `(c_U * c_U).blk k = q_k * q_k = -1` in the wreath product `BlockPermGrp`!). -/
  hframe_id_lo : ∀ (k : ι_blk) hE hpol_tf,
    (coord_U c_U).blk k = b_frame k true false conjM.toLinearEquiv hE hpol_tf * q₁_raw k
  hframe_id_hi : ∀ (k : ι_blk) hE hpol_ft,
    (coord_U c_U).blk (perm_blk (coord_U c_U).fin k) =
      q₂_raw k * b_frame k false true conjM.toLinearEquiv hE hpol_ft
  hcoord_c_norm : ∀ k : ι_blk,
    Quaternion.normSq (((coord_U c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) = 1
  /-- Full Galois subgroup `Gal_NB ≤ G_fin` with surjective restriction `π_gal : Gal_NB →* H`
  and Chebotarev label surjectivity (`TeX 1746–1758`): the full preimage
  `J_full := { u : U_grp | (coord_U u).fin ∈ Gal_NB }` contains `T_grp` and the connected circle `S¹`! -/
  Gal_NB : Subgroup G_fin
  π_gal : Gal_NB →* H
  hπ_gal_surj : Function.Surjective π_gal
  hlabel_surj : ∀ g ∈ Gal_NB, ∃ u : U_grp, (coord_U u).fin = g
  hJ_full_ordered : ∀ u : U_grp, (coord_U u).fin ∈ Gal_NB →
    perm_blk (coord_U u).fin k₀ = k₀ ∧
    (∀ k : ι_blk, e_hodge (i_of_blk (perm_blk (coord_U u).fin k)) = e_hodge (i_of_blk k)) ∧
    (∀ k : ι_blk, ∃ z : Circle,
      (((coord_U u).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) = ⟨(z : ℂ).re, (z : ℂ).im, 0, 0⟩)

/-- Full preimage `J_full = 𝒦_{[B]} ≤ U_grp` (contains `T_grp` and the connected circle `S¹`!). -/
def OutsideSec4LiftData.J_full {H : Type} [Group H] (D : OutsideSec4LiftData (H := H)) :
    letI := D.instGroupK
    Subgroup D.U_grp :=
  letI := D.instGroupK
  letI := D.instGroupGfin
  { carrier := {u : D.U_grp | (D.coord_U u).fin ∈ D.Gal_NB}
    one_mem' := by simp [map_one]
    mul_mem' := fun {a b} ha hb => by
      change (D.coord_U (a * b)).fin ∈ D.Gal_NB
      rw [map_mul, BlockPermGrp.mul_fin]
      exact D.Gal_NB.mul_mem ha hb
    inv_mem' := fun {a} ha => by
      change (D.coord_U a⁻¹).fin ∈ D.Gal_NB
      rw [map_inv, BlockPermGrp.inv_fin]
      exact D.Gal_NB.inv_mem ha }

/-- Unconditional restriction homomorphism `π_full : J_full →* H` (no side condition!). -/
def OutsideSec4LiftData.π_full {H : Type} [Group H] (D : OutsideSec4LiftData (H := H)) :
    letI := D.instGroupK
    D.J_full →* H :=
  letI := D.instGroupK
  letI := D.instGroupGfin
  { toFun := fun u => D.π_gal ⟨(D.coord_U u.1).fin, u.2⟩
    map_one' := by
      have : (⟨(D.coord_U 1).fin, (D.J_full).one_mem⟩ : D.Gal_NB) = 1 :=
        Subtype.ext (by simp [map_one])
      change D.π_gal ⟨(D.coord_U 1).fin, (D.J_full).one_mem⟩ = 1
      rw [this, map_one]
    map_mul' := fun a b => by
      have hab : (D.coord_U (a.1 * b.1)).fin ∈ D.Gal_NB := D.J_full.mul_mem a.2 b.2
      have : (⟨(D.coord_U (a.1 * b.1)).fin, hab⟩ : D.Gal_NB) =
          ⟨(D.coord_U a.1).fin, a.2⟩ * ⟨(D.coord_U b.1).fin, b.2⟩ :=
        Subtype.ext (by simp [map_mul])
      change D.π_gal ⟨(D.coord_U (a.1 * b.1)).fin, hab⟩ = _
      rw [this, map_mul] }

/-- Unconditional scalar circle character `γ_full : J_full →* ℂˣ` read directly from block `k₀`. -/
noncomputable def OutsideSec4LiftData.γ_full {H : Type} [Group H] (D : OutsideSec4LiftData (H := H)) :
    letI := D.instGroupK
    D.J_full →* ℂˣ :=
  letI := D.instGroupK
  letI := D.instGroupGfin
  { toFun := fun u =>
      let z := (D.hJ_full_ordered u.1 u.2).2.2 D.k₀ |>.choose
      Units.mk0 (z : ℂ) (Circle.coe_ne_zero z)
    map_one' := by
      apply Units.ext
      change (((D.hJ_full_ordered 1 (D.J_full).one_mem).2.2 D.k₀).choose : ℂ) = 1
      have hspec := ((D.hJ_full_ordered 1 (D.J_full).one_mem).2.2 D.k₀).choose_spec
      simp only [map_one, BlockPermGrp.one_blk, Units.val_one] at hspec
      apply Complex.ext
      · simpa using (congrArg QuaternionAlgebra.re hspec).symm
      · simpa using (congrArg QuaternionAlgebra.imI hspec).symm
    map_mul' := fun a b => by
      apply Units.ext
      have hab_mem : (D.coord_U (a.1 * b.1)).fin ∈ D.Gal_NB := D.J_full.mul_mem a.2 b.2
      change (((D.hJ_full_ordered (a.1 * b.1) hab_mem).2.2 D.k₀).choose : ℂ) =
        (((D.hJ_full_ordered a.1 a.2).2.2 D.k₀).choose : ℂ) *
        (((D.hJ_full_ordered b.1 b.2).2.2 D.k₀).choose : ℂ)
      set zab : Circle := ((D.hJ_full_ordered (a.1 * b.1) hab_mem).2.2 D.k₀).choose
      set za : Circle := ((D.hJ_full_ordered a.1 a.2).2.2 D.k₀).choose
      set zb : Circle := ((D.hJ_full_ordered b.1 b.2).2.2 D.k₀).choose
      have hab : (((D.coord_U (a.1 * b.1)).blk D.k₀ : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
          ⟨(zab : ℂ).re, (zab : ℂ).im, 0, 0⟩ :=
        ((D.hJ_full_ordered (a.1 * b.1) hab_mem).2.2 D.k₀).choose_spec
      have ha : (((D.coord_U a.1).blk D.k₀ : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
          ⟨(za : ℂ).re, (za : ℂ).im, 0, 0⟩ :=
        ((D.hJ_full_ordered a.1 a.2).2.2 D.k₀).choose_spec
      have hb : (((D.coord_U b.1).blk D.k₀ : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
          ⟨(zb : ℂ).re, (zb : ℂ).im, 0, 0⟩ :=
        ((D.hJ_full_ordered b.1 b.2).2.2 D.k₀).choose_spec
      have hfix_a : D.perm_blk (D.coord_U a.1).fin⁻¹ D.k₀ = D.k₀ := by
        have hf := (D.hJ_full_ordered a.1 a.2).1
        rw [map_inv]
        exact (Equiv.Perm.inv_def _ ▸ Equiv.symm_apply_eq (D.perm_blk (D.coord_U a.1).fin)).mpr hf.symm
      have hmul_q :
          (((D.coord_U (a.1 * b.1)).blk D.k₀ : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
            (((D.coord_U a.1).blk D.k₀ : (Quaternion ℝ)ˣ) : Quaternion ℝ) *
            (((D.coord_U b.1).blk D.k₀ : (Quaternion ℝ)ˣ) : Quaternion ℝ) := by
        rw [map_mul, BlockPermGrp.mul_blk, hfix_a, Units.val_mul]
      have hq_eq :
          (⟨(zab : ℂ).re, (zab : ℂ).im, 0, 0⟩ : Quaternion ℝ) =
          ⟨(za : ℂ).re, (za : ℂ).im, 0, 0⟩ * ⟨(zb : ℂ).re, (zb : ℂ).im, 0, 0⟩ :=
        hab.symm.trans (hmul_q.trans (congrArg₂ (· * ·) ha hb))
      change (zab : ℂ) = (za : ℂ) * (zb : ℂ)
      apply Complex.ext
      · have hre := congrArg QuaternionAlgebra.re hq_eq
        simp at hre
        rw [Complex.mul_re]; linarith
      · have him := congrArg QuaternionAlgebra.imI hq_eq
        simp at him
        rw [Complex.mul_im]; linarith }

/-! ### 2. Section 6.3–6.4 Equivariance Outside Data (Chebotarev Band Asymptotics, Char-`q` Jet Ideals) -/

/-- Outside inputs for Proposition 6.3–6.4 Equivariance for a pair `(Y_1, Y_2, Y_high)` (supplied
UNCONDITIONALLY, never guarded by failure of equivariance!):
- Chebotarev prime-place count `d_q` with explicit asymptotic `∑_{q ≤ X} d_q(q) log q / (n_B q) ~ log X / (n_B h_card)`
  (band-sum limit `(t₁ - t₂) ∑ d_q log q / (n_B q) → (t₁ - t₂)(ℓ₁ - ℓ₂) / (n_B h_card)` PROVED in `Step1c3`),
- Chebotarev sequence of degree-one finite residue fields `k_seq n` of prime char `q_seq n`,
- Actual characteristic-`q` thick-point jet ring `R_jet` with coordinate elements `X_jet, Y_jet`
  and nilpotent thick-point ideals `I_low, I_high` (ideal containment `[G, H^q] ∈ I_low + I_high^q`
  and nilpotency of remainders PROVED in `Step1c3` from `CharP R_jet (q_seq n)`!),
- Whole-interval `[ChandlerGL §9.11]` + `[OAIRH Cor. 5.55]` (`1/n_B` place scaling) bounds. -/
structure OutsidePairEquivData
    {K_alg : Type} [Field K_alg]
    (g l₀ n_B N_cut h_card : ℕ) (κ_euler a₀ a₁ D₁ p_ret : ℝ)
    (𝒪_loc : Subring K_alg)
    (Y_1 Y_2 Y_high : Fin l₀ → K_alg) where
  hY1_mem : ∀ j : Fin l₀, Y_1 j ∈ 𝒪_loc
  hY2_mem : ∀ j : Fin l₀, Y_2 j ∈ 𝒪_loc
  hYhigh_mem : ∀ j : Fin l₀, Y_high j ∈ 𝒪_loc
  /-- Chebotarev prime-place count `d_q(q)` for a Frobenius class `f ∈ H` (`TeX 3700–3712`). -/
  d_q : ℕ → ℕ
  hchebotarev_dq :
    Filter.Tendsto
      (fun X : ℝ =>
        (∑ q ∈ Finset.range (Nat.floor X + 1),
          (d_q q : ℝ) * Real.log (q : ℝ) / ((n_B : ℝ) * (q : ℝ))) / Real.log X)
      Filter.atTop (nhds (1 / ((n_B : ℝ) * (h_card : ℝ))))
  /-- Chebotarev sequence of prime residue fields `k_seq n` of characteristic `q_seq n`. -/
  q_seq : ℕ → ℕ
  hq_prime : ∀ n : ℕ, Nat.Prime (q_seq n)
  hq_top : Filter.Tendsto (fun n : ℕ => (q_seq n : ℝ)) Filter.atTop Filter.atTop
  k_seq : ℕ → Type
  [instFieldK : ∀ n : ℕ, Field (k_seq n)]
  [instFinK : ∀ n : ℕ, Fintype (k_seq n)]
  [instCharK : ∀ n : ℕ, CharP (k_seq n) (q_seq n)]
  red_w : ∀ n : ℕ, 𝒪_loc →+* k_seq n
  hfrob_compat : ∀ (n : ℕ) (j : Fin l₀),
    red_w n ⟨Y_2 j, hY2_mem j⟩ = (red_w n ⟨Y_high j, hYhigh_mem j⟩) ^ (q_seq n)
  hgood_ev : ∀ Δ : 𝒪_loc, (Δ : K_alg) ≠ 0 → ∀ᶠ n : ℕ in Filter.atTop, red_w n Δ ≠ 0
  /-- `[ChandlerGL §§9.10–9.11]` + `[OAIRH Cor. 5.55]` at a place `n` with `Q₀ < (q_seq n : ℝ)`:
  stated on actual thick-point coordinate elements `X_jet, Y_jet : Fin l₀ → R_jet` over the
  characteristic-`q_seq n` jet ring `R_jet` with nilpotent thick-point ideals `I_low, I_high`
  (the minor `X_jet r * Y_jet s ^ q - X_jet s * Y_jet r ^ q` and its nilpotent remainder in
  `I_low + I_high ^ q` are PROVED in `Step1c3`!), and whole-interval low-arrow excess `≤ 2 N D₁`
  divided by local place duration `(1 / n_B) * ρ * log q_n`! -/
  hplace_data : ∀ (c_star ξ t γ_p δ' β α ε ℓ h' ρ Q₀ : ℝ),
    Prop63BracketParams g l₀ n_B N_cut κ_euler a₀ a₁ D₁ p_ret
      c_star ξ t γ_p δ' β α ε ℓ h' ρ Q₀ →
    γ_p < 1 / 20 →
    ∀ n : ℕ, Q₀ < (q_seq n : ℝ) →
    let v : ℝ := t ^ g / ((Nat.factorial g : ℝ) * κ_euler)
    let x_pt : Fin l₀ → k_seq n := fun j => red_w n ⟨Y_1 j, hY1_mem j⟩
    let y_high_pt : Fin l₀ → k_seq n := fun j => red_w n ⟨Y_high j, hYhigh_mem j⟩
    ∃ (α₁ α₂ α_amb R_jet V_cut M_jet : Type)
      (_ : DecidableEq α_amb)
      (_ : CommRing R_jet) (_ : Algebra (k_seq n) R_jet) (_ : CharP R_jet (q_seq n))
      (_ : AddCommGroup V_cut) (_ : Module (k_seq n) V_cut) (_ : FiniteDimensional (k_seq n) V_cut)
      (_ : AddCommGroup M_jet) (_ : Module (k_seq n) M_jet) (_ : Module R_jet M_jet)
      (_ : IsScalarTower (k_seq n) R_jet M_jet)
      (I_low I_high : Ideal R_jet)
      (X_jet Y_jet : Fin l₀ → R_jet) (k_pow : ℕ)
      (ι_jet : V_cut →ₗ[k_seq n] M_jet) (W_out : Submodule (k_seq n) M_jet)
      (_ : FiniteDimensional (k_seq n) W_out)
      (T₁ : Finset α₁) (T₂ : Finset α₂) (s₁ : α₁ → ℝ) (s₂ : α₂ → ℝ)
      (b₁ b₂ dur len_out_T len_out_S : ℝ)
      (Ω_amb : Finset α_amb) (wt : α_amb → ℝ)
      (E_low E_high : Fin l₀ × Fin l₀ → Finset α_amb)
      (err_excess_whole err_whole len_out_m : Fin l₀ × Fin l₀ → ℝ),
      -- Nilpotent thick-point jet ideals `I_low, I_high` containing `X_jet - x_pt` and `Y_jet - y_high_pt`
      (∀ z ∈ I_low, IsNilpotent z) ∧
      (∀ z ∈ I_high, IsNilpotent z) ∧
      (∀ j : Fin l₀, X_jet j - algebraMap (k_seq n) R_jet (x_pt j) ∈ I_low) ∧
      (∀ j : Fin l₀, Y_jet j - algebraMap (k_seq n) R_jet (y_high_pt j) ∈ I_high) ∧
      -- Actual `q_n`-powered coordinate minors `(X_jet r * Y_jet s ^ q - X_jet s * Y_jet r ^ q) ^ k_pow`
      (∀ (r_c s_c : Fin l₀) (v_cut : V_cut),
        ((X_jet r_c * (Y_jet s_c) ^ (q_seq n) - X_jet s_c * (Y_jet r_c) ^ (q_seq n)) ^ k_pow) •
          ι_jet v_cut ∈ W_out) ∧
      Function.Injective ι_jet ∧
      -- Frobenius rows `T₁, T₂`
      T₁.Nonempty ∧ T₂.Nonempty ∧
      (∀ x ∈ T₁, s₁ x ≤ 0) ∧ (∀ x ∈ T₂, s₂ x ≤ 0) ∧
      0 < b₁ ∧ 0 < b₂ ∧ 0 < dur ∧
      -(2 * β + ε + 4 * ε / β) * D₁ * b₁ ≤ ((T₁.card : ℝ)⁻¹) * ∑ x ∈ T₁, s₁ x ∧
      -(2 * β + ε + 4 * ε / β) * D₁ * b₂ ≤ ((T₂.card : ℝ)⁻¹) * ∑ x ∈ T₂, s₂ x ∧
      -- Actual weighted ambient measure space `(Ω_amb, wt)` with subsets `E_low m, E_high m ⊆ Ω_amb`
      (∀ ω ∈ Ω_amb, 0 ≤ wt ω) ∧
      (∀ m, E_low m ⊆ Ω_amb) ∧ (∀ m, E_high m ⊆ Ω_amb) ∧
      0 < (∑ ω ∈ Ω_amb, wt ω) ∧ (∑ ω ∈ Ω_amb, wt ω) ≤ (1 + 5 * γ_p) * v ∧
      (∀ m, (1 - 2 * γ_p) * v ≤ ∑ ω ∈ E_low m, wt ω) ∧
      -- Whole-interval excess `≤ 2 * N_cut * D₁` divided by local place duration `(1 / n_B) * ρ * log q_n`!
      (∀ m, err_excess_whole m ≤ 2 * (N_cut : ℝ) * D₁) ∧
      (∀ m,
        (1 - γ_p) * (1 - 2 * γ_p) * v -
          err_excess_whole m / (((n_B : ℝ)⁻¹) * (ρ * Real.log (q_seq n : ℝ))) ≤
          ∑ ω ∈ E_high m, wt ω) ∧
      (∀ m, err_whole m ≤ α / (10 * (n_B : ℝ))) ∧
      -- Second local test on `E_low m ∩ E_high m` with `[OAIRH Cor. 5.55]` `1/n_B` place factor
      (∀ m,
        len_out_m m / (dur * ((T₁.card : ℝ) * (T₂.card : ℝ))) ≤
          1 - ((∑ ω ∈ E_low m ∩ E_high m, wt ω) - err_whole m / ((n_B : ℝ)⁻¹)) /
            (∑ ω ∈ Ω_amb, wt ω)) ∧
      len_out_T ≤ ∑ m : Fin l₀ × Fin l₀, len_out_m m ∧
      0 ≤ len_out_S ∧ len_out_S ≤ len_out_T ∧
      let S₁ := T₁.filter (fun x => -(4 * β * D₁ * b₁) ≤ s₁ x)
      let S₂ := T₂.filter (fun x => -(4 * β * D₁ * b₂) ≤ s₂ x)
      Module.finrank (k_seq n) V_cut = S₁.card * S₂.card ∧
      dur * (Module.finrank (k_seq n) W_out : ℝ) ≤ len_out_S

/-! ### 3. Section 6.4 Field-of-Definition & Descent Outside Data (Explicit `phiQ`, Actual Fibers, Split Primes) -/

/-- Explicit prime-field shortening polynomial `Φ_q(y₀, y₁) = y₀ * y₁ ^ q - y₁ * y₀ ^ q` (`TeX 3794`). -/
def phiQ {R : Type*} [CommRing R] (q : ℕ) (y₀ y₁ : R) : R :=
  y₀ * y₁ ^ q - y₁ * y₀ ^ q

/-- Outside inputs for Proposition 6.4 Field of Definition & Descent (`TeX 3518–3559, 3773–3848`):
- Explicit split prime supply (`∀ n q, q ∈ Q_dr_seq n → Nat.Prime q`),
- Actual Galois fiber `(Places_P x).filter (fun w' => below_P w' = w)` (NO unlinked `W_above`!),
- Actual characteristic-`q` thick-point local jet ring `R_jet_v` over `AdjoinRoot (g_fac w w' v)`
  on which the explicit shortening operator `phiQ q_w Y_j_v Y_j0_v ^ m_pow` acts (unitness and
  `ker = 0` for `1 < deg g_v` PROVED in `Step2c2`!). -/
structure OutsideDescentData
    {E H W_mw : Type} [Field E] [Group H]
    [AddCommGroup W_mw] [Module E W_mw]
    (ρE : Representation E H W_mw)
    (Idx : Type) where
  W_alg : Type
  [instAddWalg : AddCommGroup W_alg]
  [instModWalg : Module E W_alg]
  ρ_alg : Representation E H W_alg
  embedMW : W_mw →ₗ[E] W_alg
  hembed_inj : Function.Injective embedMW
  hembed_equiv : ∀ (a : H) (q : W_mw), embedMW (ρE a q) = ρ_alg a (embedMW q)
  l₀ : ℕ
  hl₀ : 0 < l₀
  P_base : Type
  K_alg : Type
  [instFieldP : Field P_base]
  [instFieldK : Field K_alg]
  [instAlgPK : Algebra P_base K_alg]
  𝒪_P : Subring P_base
  Y_coord_alg : W_alg → (Fin l₀ → K_alg)
  hY_nz : ∀ x : W_alg, Y_coord_alg x ≠ 0
  hY_sep : ∀ x y : W_alg, x ≠ y → ∀ c : K_alg, Y_coord_alg x ≠ c • Y_coord_alg y
  hclosed_descent : ∀ x : W_alg,
    (∃ j₀ : Fin l₀, Y_coord_alg x j₀ ≠ 0 ∧
      ∀ j : Fin l₀, ∃ c : P_base, algebraMap P_base K_alg c = Y_coord_alg x j / Y_coord_alg x j₀) →
    ∃ q : W_mw, embedMW q = x
  Q_bar : Idx → W_alg
  j₀ : Idx → Fin l₀
  hj₀ : ∀ p : Idx, Y_coord_alg (Q_bar p) (j₀ p) ≠ 0
  hfin_ratio : ∀ (p : Idx) (j : Fin l₀),
    FiniteDimensional P_base
      (IntermediateField.adjoin P_base ({Y_coord_alg (Q_bar p) j / Y_coord_alg (Q_bar p) (j₀ p)} : Set K_alg))
  c_den : Idx → Fin l₀ → 𝒪_P
  hc_den_ne : ∀ (p : Idx) (j : Fin l₀), ((c_den p j : 𝒪_P) : P_base) ≠ 0
  f_int : Idx → Fin l₀ → 𝒪_P[X]
  hf_int : ∀ (p : Idx) (j : Fin l₀),
    (f_int p j).map 𝒪_P.subtype =
      Polynomial.C ((c_den p j : 𝒪_P) : P_base) *
        minpoly P_base (Y_coord_alg (Q_bar p) j / Y_coord_alg (Q_bar p) (j₀ p))
  α_supp : Type
  T_supp : Finset α_supp
  hT_supp : T_supp.Nonempty
  s_supp : α_supp → ℝ
  hs_supp : ∀ x ∈ T_supp, s_supp x ≤ 0
  β_supp : ℝ
  D1_supp : ℝ
  b_supp : ℝ
  ε_supp : ℝ
  hβ_supp : 0 < β_supp
  hD1_supp : 0 < D1_supp
  hb_supp : 0 < b_supp
  hε_supp : 0 ≤ ε_supp
  hε_supp_small : ε_supp + 4 * ε_supp / β_supp ≤ β_supp / 4
  havg_supp : -(2 * β_supp + ε_supp + 4 * ε_supp / β_supp) * D1_supp * b_supp ≤
    ((T_supp.card : ℝ)⁻¹) * ∑ x ∈ T_supp, s_supp x
  a1_dr : ℝ
  N_dr : ℝ
  ρ_dr : ℝ
  ha1_dr : 0 < a1_dr
  hN_dr : 1 ≤ N_dr
  hρ_dr : 0 < ρ_dr
  /-- Explicit split prime supply (`∀ n q, q ∈ Q_dr_seq n → Nat.Prime q`) with Chebotarev divergence. -/
  Q_dr_seq : ℕ → Finset ℕ
  hq_dr_prime : ∀ (n : ℕ), ∀ q ∈ Q_dr_seq n, Nat.Prime q
  hQ_dr_top : Filter.Tendsto (fun n : ℕ => ∑ q ∈ Q_dr_seq n, Real.log (q : ℝ) / (q : ℝ))
    Filter.atTop Filter.atTop
  h_deg : ℕ
  hh_deg : 1 ≤ h_deg
  γ_B : Type
  α_P : Type
  β_Pa : Type
  [instDecB : DecidableEq γ_B]
  [instDecP : DecidableEq α_P]
  [instDecPa : DecidableEq β_Pa]
  /-- Explicit restriction map of places from `P` down to `B`; fibers are `(Places_P x).filter (below_P · = w)`. -/
  below_P : α_P → γ_B
  Places_P : ℝ → Finset α_P
  Places_Pa : Idx → Fin l₀ → ℝ → Finset β_Pa
  hPlaces_P_top : Filter.Tendsto (fun x : ℝ => ((Places_P x).card : ℝ)) Filter.atTop Filter.atTop
  hPlaces_ratio : ∀ (p : Idx) (j : Fin l₀),
    Filter.Tendsto (fun x : ℝ => ((Places_Pa p j x).card : ℝ) / ((Places_P x).card : ℝ))
      Filter.atTop (nhds 1)
  S_excl : Idx → Fin l₀ → Finset γ_B
  hgood_local : ∀ (p : Idx) (j : Fin l₀), j ≠ j₀ p →
    let S_pref := T_supp.filter (fun x => -(4 * β_supp * D1_supp * b_supp) ≤ s_supp x)
    let b' : ℝ := (Nat.ceil (10 * N_dr / ρ_dr) : ℝ)
    let drift : ℝ := (98 / 100 : ℝ) * ρ_dr / (a1_dr * b' * N_dr) - 2 / (a1_dr * b' ^ 2)
    ((7 / 16 : ℝ) * (T_supp.card : ℝ) ≤ (S_pref.card : ℝ) ∧
     0 < drift ∧
     (∀ Thr : ℝ, ∃ n : ℕ, Thr < drift * ∑ q ∈ Q_dr_seq n, Real.log (q : ℝ) / (q : ℝ))) →
    ∀ᶠ x : ℝ in Filter.atTop,
      ∃ (W_all : Finset γ_B)
        (q_w : γ_B → ℕ)
        (k_w : γ_B → Type) (_ : ∀ w, Field (k_w w)) (_ : ∀ w, Fintype (k_w w))
        (_ : ∀ w, CharP (k_w w) (q_w w))
        (red_P : ∀ w, α_P → (𝒪_P →+* k_w w))
        (Fac : γ_B → α_P → Finset β_Pa)
        (g_fac : ∀ w, α_P → β_Pa → (k_w w)[X]),
        -- Actual fiber of `below_P` in `Places_P x` (no separate unlinked `W_above`!)
        (∀ w' ∈ Places_P x, below_P w' ∈ W_all) ∧
        (∀ w ∈ W_all, ((Places_P x).filter (fun w' => below_P w' = w)).card ≤ h_deg) ∧
        (∀ w ∈ W_all \ S_excl p j,
          Nat.Prime (q_w w) ∧
          Fintype.card (k_w w) = q_w w ∧
          let fiber_w := (Places_P x).filter (fun w' => below_P w' = w)
          fiber_w.card = h_deg ∧
          (∀ w' ∈ fiber_w,
            red_P w w' (c_den p j) ≠ 0 ∧
            (∀ v ∈ Fac w w', Irreducible (g_fac w w' v)) ∧
            (∀ v ∈ Fac w w', (g_fac w w' v).Monic) ∧
            (f_int p j).map (red_P w w') =
              Polynomial.C (red_P w w' (c_den p j)) * ∏ v ∈ Fac w w', g_fac w w' v) ∧
          -- `[ChandlerGL (9.15)]` `0.98` kernel fraction on the wide cut `V_wide` with CRT slot
          -- decomposition on which the EXPLICIT shortening `(phiQ (q_w w) Y_j_v Y_j0_v) ^ m_pow` acts!
          (∃ (V_wide M_wide : Type) (_ : AddCommGroup V_wide) (_ : Module (k_w w) V_wide)
            (_ : FiniteDimensional (k_w w) V_wide)
            (_ : AddCommGroup M_wide) (_ : Module (k_w w) M_wide)
            (Φ_wide : V_wide →ₗ[k_w w] M_wide) (r_slot m_pow : ℕ),
            0 < r_slot ∧
            (98 / 100 : ℝ) * (Module.finrank (k_w w) V_wide : ℝ) ≤
              (Module.finrank (k_w w) (LinearMap.ker Φ_wide) : ℝ) ∧
            (∃ (ker_loc : α_P → β_Pa → ℕ),
              (Module.finrank (k_w w) V_wide =
                ∑ w' ∈ fiber_w, ∑ v ∈ Fac w w', (g_fac w w' v).natDegree * r_slot) ∧
              (Module.finrank (k_w w) (LinearMap.ker Φ_wide) ≤
                ∑ w' ∈ fiber_w, ∑ v ∈ Fac w w', ker_loc w' v) ∧
              (∀ w' ∈ fiber_w, ∀ v ∈ Fac w w',
                ker_loc w' v ≤ (g_fac w w' v).natDegree * r_slot) ∧
              (∀ w' ∈ fiber_w, ∀ v ∈ Fac w w', 1 < (g_fac w w' v).natDegree →
                ∃ (hirr : Irreducible (g_fac w w' v)),
                  letI : Fact (Irreducible (g_fac w w' v)) := ⟨hirr⟩
                  let kv := AdjoinRoot (g_fac w w' v)
                  ∃ (R_jet_v V_loc M_v : Type)
                    (_ : CommRing R_jet_v) (_ : Algebra kv R_jet_v) (_ : CharP R_jet_v (q_w w))
                    (_ : AddCommGroup V_loc) (_ : Module kv V_loc) (_ : FiniteDimensional kv V_loc)
                    (_ : AddCommGroup M_v) (_ : Module kv M_v) (_ : Module R_jet_v M_v)
                    (_ : IsScalarTower kv R_jet_v M_v)
                    (Y_j_v Y_j0_v : R_jet_v)
                    (ι_v : V_loc →ₗ[kv] M_v),
                    IsUnit Y_j0_v ∧
                    IsNilpotent (Y_j_v - algebraMap kv R_jet_v (AdjoinRoot.root (g_fac w w' v)) * Y_j0_v) ∧
                    Module.finrank kv V_loc = r_slot ∧
                    Function.Injective ι_v ∧
                    ker_loc w' v =
                      (g_fac w w' v).natDegree *
                        Module.finrank kv
                          (LinearMap.ker
                            (((LinearMap.lsmul R_jet_v M_v ((phiQ (q_w w) Y_j_v Y_j0_v) ^ m_pow)).restrictScalars kv).comp ι_v)))))) ∧
        -- Actual pairwise-disjoint inclusion of degree-one factors into `Places_Pa p j x`!
        (∀ w ∈ W_all \ S_excl p j, ∀ w' ∈ (Places_P x).filter (fun w' => below_P w' = w),
          (Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1) ⊆ Places_Pa p j x) ∧
        (∀ w₁ ∈ W_all \ S_excl p j, ∀ w'₁ ∈ (Places_P x).filter (fun w' => below_P w' = w₁),
          ∀ w₂ ∈ W_all \ S_excl p j, ∀ w'₂ ∈ (Places_P x).filter (fun w' => below_P w' = w₂),
            (w₁, w'₁) ≠ (w₂, w'₂) →
            Disjoint ((Fac w₁ w'₁).filter (fun v => (g_fac w₁ w'₁ v).natDegree = 1))
                     ((Fac w₂ w'₂).filter (fun v => (g_fac w₂ w'₂ v).natDegree = 1)))

/-! ### 4. Section 6.4 Relations Outside Data (Unconditional Wide Cuts, `(9.19)` PosDef, Explicit Pullback) -/

/-- A concrete positive-rank Hermitian/Euclidean lattice represented by its positive-definite real
Gram matrix `G : Matrix (Fin rk) (Fin rk) ℝ` (`0 < rk`). -/
structure ConcreteGramLattice where
  rk : ℕ
  hrk : 0 < rk
  gram : Matrix (Fin rk) (Fin rk) ℝ
  hpos : gram.PosDef

/-- Normalized Arakelov slope `-(1 / (2 * rk)) * Real.log (det G)` of a concrete positive-definite
Gram lattice. Additive on Kronecker tensor products `tensorTwoGram` / `tensorGram`! -/
noncomputable def slopeGram (L : ConcreteGramLattice) : ℝ :=
  -(1 / (2 * (L.rk : ℝ))) * Real.log L.gram.det

/-- Rank-1 unit Gram lattice (`rk = 1`, `gram = 1`, `slopeGram = 0`). -/
noncomputable def oneGram : ConcreteGramLattice where
  rk := 1
  hrk := Nat.one_pos
  gram := 1
  hpos := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun x hx => ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 => hx (funext fun i => by fin_cases i; exact h0)
    simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, star_trivial, Fin.sum_univ_one]
    exact mul_self_pos.mpr hx0

private lemma posDef_kronecker {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.kroneckerMap (· * ·) A B).PosDef := by
  let U : Matrix m m ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix m m ℝ)
  let V : Matrix n n ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let D : Matrix m m ℝ := Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))
  let E : Matrix n n ℝ := Matrix.diagonal (fun j => Real.sqrt (hB.isHermitian.eigenvalues j))
  let M : Matrix m m ℝ := D * Uᴴ
  let N : Matrix n n ℝ := E * Vᴴ
  have hMM : Mᴴ * M = A := by
    have hD_herm : Dᴴ = D := by
      ext i j; by_cases h : i = j <;> simp [D, Matrix.conjTranspose_apply, h, eq_comm]
    have hDD : D * D = Matrix.diagonal (hA.isHermitian.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      exact Real.mul_self_sqrt (hA.eigenvalues_pos i).le
    have hspec := hA.isHermitian.spectral_theorem
    have hspec_eq : U * Matrix.diagonal (hA.isHermitian.eigenvalues) * Uᴴ = A := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using hspec.symm
    calc Mᴴ * M
        = (U * Dᴴ) * (D * Uᴴ) := by simp [M]
      _ = U * (D * D) * Uᴴ := by rw [hD_herm]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (hA.isHermitian.eigenvalues) * Uᴴ := by rw [hDD]
      _ = A := hspec_eq
  have hNN : Nᴴ * N = B := by
    have hE_herm : Eᴴ = E := by
      ext i j; by_cases h : i = j <;> simp [E, Matrix.conjTranspose_apply, h, eq_comm]
    have hEE : E * E = Matrix.diagonal (hB.isHermitian.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext j
      exact Real.mul_self_sqrt (hB.eigenvalues_pos j).le
    have hspec := hB.isHermitian.spectral_theorem
    have hspec_eq : V * Matrix.diagonal (hB.isHermitian.eigenvalues) * Vᴴ = B := by
      simpa [V, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using hspec.symm
    calc Nᴴ * N
        = (V * Eᴴ) * (E * Vᴴ) := by simp [N]
      _ = V * (E * E) * Vᴴ := by rw [hE_herm]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (hB.isHermitian.eigenvalues) * Vᴴ := by rw [hEE]
      _ = B := hspec_eq
  let K : Matrix (m × n) (m × n) ℝ := Matrix.kroneckerMap (· * ·) M N
  have hKK : Kᴴ * K = Matrix.kroneckerMap (· * ·) A B := by
    have hKh : Kᴴ = Matrix.kroneckerMap (· * ·) Mᴴ Nᴴ := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp [K, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    rw [hKh]
    dsimp only [K]
    rw [← Matrix.mul_kronecker_mul, hMM, hNN]
  have hM_det : M.det ≠ 0 := by
    intro h0
    have hA0 : A.det = 0 := by
      rw [← hMM, Matrix.det_mul, Matrix.det_conjTranspose, h0, mul_zero]
    exact hA.det_pos.ne' hA0
  have hN_det : N.det ≠ 0 := by
    intro h0
    have hB0 : B.det = 0 := by
      rw [← hNN, Matrix.det_mul, Matrix.det_conjTranspose, h0, mul_zero]
    exact hB.det_pos.ne' hB0
  have hK_det : K.det ≠ 0 := by
    dsimp only [K]
    rw [Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hM_det) (pow_ne_zero _ hN_det)
  rw [← hKK, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by show (Kᴴ * K)ᴴ = Kᴴ * K; simp, fun x hx => ?_⟩
  have hKx_ne : K.mulVec x ≠ 0 := by
    intro h0
    apply hx
    have hunit : IsUnit K.det := isUnit_iff_ne_zero.mpr hK_det
    have hKinv : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hunit
    calc x = (1 : Matrix (m × n) (m × n) ℝ).mulVec x := (Matrix.one_mulVec x).symm
      _ = (K⁻¹ * K).mulVec x := by rw [hKinv]
      _ = K⁻¹.mulVec (K.mulVec x) := by rw [Matrix.mulVec_mulVec]
      _ = K⁻¹.mulVec 0 := by rw [h0]
      _ = 0 := Matrix.mulVec_zero _
  have hdot : star x ⬝ᵥ (Kᴴ * K).mulVec x = ∑ p : m × n, (K.mulVec x p) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hvec : Matrix.vecMul (star x) Kᴴ = K.mulVec x := by
      ext p
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hvec]
    simp only [dotProduct, sq]
  rw [hdot]
  have hex : ∃ p : m × n, K.mulVec x p ≠ 0 := by
    by_contra hall; push Not at hall; exact hKx_ne (funext hall)
  obtain ⟨p₀, hp₀⟩ := hex
  exact Finset.sum_pos' (fun p _ => sq_nonneg _) ⟨p₀, Finset.mem_univ p₀, sq_pos_of_ne_zero hp₀⟩

/-- Genuine Kronecker tensor product `L₁ ⊗ L₂` of two `ConcreteGramLattice`s (rank `L₁.rk * L₂.rk`). -/
noncomputable def tensorTwoGram (L₁ L₂ : ConcreteGramLattice) : ConcreteGramLattice where
  rk := L₁.rk * L₂.rk
  hrk := Nat.mul_pos L₁.hrk L₂.hrk
  gram := Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) L₁.gram L₂.gram)
  hpos := by
    have hbd := posDef_kronecker L₁.hpos L₂.hpos
    let e := finProdFinEquiv (m := L₁.rk) (n := L₂.rk)
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hbd ⊢
    refine ⟨?_, fun y hy => ?_⟩
    · ext a b
      change (Matrix.kroneckerMap (· * ·) L₁.gram L₂.gram) (e.symm b) (e.symm a) =
        (Matrix.kroneckerMap (· * ·) L₁.gram L₂.gram) (e.symm a) (e.symm b)
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hbd.1.eq (e.symm a)) (e.symm b)
    · have hy' : y ∘ e ≠ 0 := fun h0 => hy (funext fun a => by
        have := congrFun h0 (e.symm a); simpa using this)
      have heq : star y ⬝ᵥ (Matrix.reindex e e (Matrix.kroneckerMap (· * ·) L₁.gram L₂.gram)).mulVec y =
          star (y ∘ e) ⬝ᵥ (Matrix.kroneckerMap (· * ·) L₁.gram L₂.gram).mulVec (y ∘ e) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
          Pi.star_apply, star_trivial, Function.comp_apply]
        refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
        simp only [Equiv.symm_apply_apply]
        congr 1
        exact Fintype.sum_equiv e _ _ fun b => by simp
      rw [heq]
      exact hbd.2 hy'

/-- Iterated Kronecker tensor product `⨂_{i : Fin s0} L i` of rank `∏ i, (L i).rk`. -/
noncomputable def tensorGram : ∀ {s0 : ℕ}, (Fin s0 → ConcreteGramLattice) → ConcreteGramLattice
  | 0, _ => oneGram
  | _ + 1, L => tensorTwoGram (L 0) (tensorGram (fun i => L i.succ))

/-- Induced Gram lattice of an injective integer sublattice `S_int : Matrix (Fin L_amb.rk) (Fin r) ℤ`
inside an ambient `ConcreteGramLattice` `L_amb` (Gram matrix `S_realᵀ * L_amb.gram * S_real`). -/
noncomputable def sublatticeGram (L_amb : ConcreteGramLattice) {r : ℕ} (hr : 0 < r)
    (S_int : Matrix (Fin L_amb.rk) (Fin r) ℤ)
    (hS_inj : Function.Injective (S_int.map (Int.cast : ℤ → ℝ)).mulVec) :
    ConcreteGramLattice where
  rk := r
  hrk := hr
  gram := (S_int.map (Int.cast : ℤ → ℝ))ᵀ * L_amb.gram * (S_int.map (Int.cast : ℤ → ℝ))
  hpos := by
    let S_real : Matrix (Fin L_amb.rk) (Fin r) ℝ := S_int.map (Int.cast : ℤ → ℝ)
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · show (S_realᵀ * L_amb.gram * S_real)ᴴ = S_realᵀ * L_amb.gram * S_real
      have hGT : L_amb.gramᵀ = L_amb.gram := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using L_amb.hpos.isHermitian.eq
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hGT, Matrix.mul_assoc]
    · have hSx_ne : S_real.mulVec x ≠ 0 := by
        intro h0
        apply hx
        exact hS_inj (h0.trans (Matrix.mulVec_zero S_real).symm)
      have hdot : star x ⬝ᵥ (S_realᵀ * L_amb.gram * S_real).mulVec x =
          star (S_real.mulVec x) ⬝ᵥ L_amb.gram.mulVec (S_real.mulVec x) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        have hvec : Matrix.vecMul (star x) S_realᵀ = star (S_real.mulVec x) := by
          ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
        rw [hvec]
      rw [hdot]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp L_amb.hpos).2 hSx_ne

/-- Explicit `[ChandlerGL (9.19)]` positive-definiteness matrix
`diag(m_cut) - (C0 * a2 * h_nat) * (τvᵀ τv)` at a real embedding `τ` (`ChandlerGL p. 169`). -/
def mat919 {s0 : ℕ} (m_cut : Fin s0 → ℝ) (C0 : ℕ) (a2 : ℝ) (h_nat : ℕ) (τv : Fin s0 → ℝ) :
    Matrix (Fin s0) (Fin s0) ℝ :=
  Matrix.diagonal m_cut - ((C0 : ℝ) * a2 * (h_nat : ℝ)) • Matrix.of (fun i j => τv i * τv j)

/-- Outside inputs for Proposition 6.4 Relations (`TeX 3561–3594, 3863–3888`, `[ChandlerGL §§9.15–9.16]`):
- Unconditional `B`-sections & monic homogeneous Gröbner division `W_mat * A_mat = M_mat` on `A/B`
  PRIOR to pullback,
- Unconditional wide cuts `B_cut : ℕ → Fin s0 → ConcreteGramLattice` with widths `M_seq n < m_cut n i ≤ 2 M_seq n`
  and slopes `≥ -R_star * m_cut n i` supplied ONCE for the fixed points `Q` (shared across ALL relations!),
- Actual `B`-rational pullback `pullback_s` along `s_v(z) = ∑ (k v_i) z_i` with pullback
  non-expansion `opNorm_prod (pullback_s T) ≤ opNorm_A T`,
- `[ChandlerGL §9.16, pp. 170–171]` guarded by the **PROVED** `(9.19)` positive-definiteness
  `∀ τ : E →+* ℝ, (mat919 ...).PosDef` and `4 * s0 * eN < h_nat`, returning `L_amb, S_int, T_int`
  with an **explicit commutative factorization diagram** binding `S_int * T_int` directly to
  `pullback_s (act_H H_int)`! -/
structure OutsideSlopeData
    {E : Type} [Field E] [NumberField E] (ν : E →+* ℝ)
    (s0 g : ℕ) (a2 R_star eN : ℝ)
    (isRel : (Fin s0 → E) → ℝ → Prop) where
  -- (A) Unconditional `[ChandlerGL §9.15]` `B`-sections & division on `A/B` (PRIOR to pullback!)
  ι_arch : Type
  [instFinArch : Fintype ι_arch]
  [instNonemptyArch : Nonempty ι_arch]
  C_arch : ι_arch → ℝ
  hC_arch_nn : ∀ σ : ι_arch, 0 ≤ C_arch σ
  S_bad : Finset ℕ
  hS_bad : ∀ p ∈ S_bad, 1 < p
  e_p : ℕ → ℕ
  R_div : Type
  [instCommRingDiv : CommRing R_div]
  𝒪_B : Subring R_div
  m_div : ℕ
  W_mat : ℕ → Matrix (Fin m_div) (Fin m_div) R_div
  A_mat : ℕ → Matrix (Fin m_div) (Fin m_div) R_div
  M_mat : ℕ → Matrix (Fin m_div) (Fin m_div) R_div
  hWA : ∀ h_rel : ℕ, W_mat h_rel * A_mat h_rel = M_mat h_rel
  hclear_int : ∀ (h_rel : ℕ) (r_i c_j : Fin m_div),
    (((∏ p ∈ S_bad, p ^ (e_p p * h_rel) : ℕ) : R_div) • W_mat h_rel) r_i c_j ∈ 𝒪_B
  /-- Realized section-evaluation space `Sec_A` on `A/B` with archimedean operator norm `opNorm_A`. -/
  Sec_A : ℕ → Type
  [instAddSecA : ∀ h : ℕ, AddCommGroup (Sec_A h)]
  [instModSecA : ∀ h : ℕ, Module ℝ (Sec_A h)]
  act_H : ∀ h : ℕ, Matrix (Fin m_div) (Fin m_div) R_div → (Sec_A h →ₗ[ℝ] Sec_A h)
  hact_smul : ∀ (h : ℕ) (d : ℕ) (W : Matrix (Fin m_div) (Fin m_div) R_div),
    act_H h ((d : R_div) • W) = (d : ℝ) • act_H h W
  opNorm_A : ∀ h : ℕ, ι_arch → (Sec_A h →ₗ[ℝ] Sec_A h) → ℝ
  hopNorm_A_pos : ∀ h σ T, 0 < opNorm_A h σ T
  hopNorm_A_smul : ∀ (h : ℕ) (σ : ι_arch) (d : ℕ) (T : Sec_A h →ₗ[ℝ] Sec_A h),
    0 < d → opNorm_A h σ ((d : ℝ) • T) ≤ (d : ℝ) * opNorm_A h σ T
  hopNorm_W : ∀ (h_rel : ℕ) (σ : ι_arch),
    Real.log (opNorm_A h_rel σ (act_H h_rel (W_mat h_rel))) ≤ C_arch σ * (h_rel : ℝ)
  -- (B) Unconditional wide cuts `B_cut n i` for the fixed points `Q` (shared across ALL relations!)
  M_seq : ℕ → ℝ
  hM_top : Filter.Tendsto M_seq Filter.atTop Filter.atTop
  B_cut : ℕ → Fin s0 → ConcreteGramLattice
  m_cut : ℕ → Fin s0 → ℝ
  hm_cut : ∀ (n : ℕ) (i : Fin s0), M_seq n < m_cut n i ∧ m_cut n i ≤ 2 * M_seq n
  hdeg_cut : ∀ (n : ℕ) (i : Fin s0), -(R_star * m_cut n i) ≤ slopeGram (B_cut n i)
  -- (C) `[ChandlerGL §9.16, pp. 169–171]` pullback along `s_v(z) = ∑ (k v_i) z_i` and factorization
  --     guarded by the PROVED `(9.19)` positive-definiteness at EVERY real embedding `τ`!
  hfactor_rel : ∀ (v : Fin s0 → E) (normSq : ℝ),
    isRel v normSq →
    0 < (∑ i : Fin s0, ∑ τ : E →+* ℝ, |τ (v i)| ^ 2) → 0 ≤ normSq →
    ∀ (k : ℕ), 1 ≤ k →
    ∀ (n : ℕ) (h_nat : ℕ),
      let C0 : ℕ := 4 * (g + 1) * (g + 2)
      let d_N : ℕ := ∏ p ∈ S_bad, p ^ (e_p p * h_nat)
      4 * (s0 : ℝ) * eN < (h_nat : ℝ) →
      (∀ τ : E →+* ℝ, (mat919 (m_cut n) C0 a2 h_nat (fun i => τ ((k : E) * v i))).PosDef) →
      ∀ H_int : Matrix (Fin m_div) (Fin m_div) R_div,
        (∀ r_i c_j, H_int r_i c_j ∈ 𝒪_B) →
        H_int * A_mat h_nat = M_mat h_nat * ((d_N : R_div) • 1) →
        ∃ (σ₀ : ι_arch) (L_amb : ConcreteGramLattice) (μ_max : ℝ)
          (Sec_prod : Type) (_ : AddCommGroup Sec_prod) (_ : Module ℝ Sec_prod)
          (pullback_s : (Sec_A h_nat →ₗ[ℝ] Sec_A h_nat) → (Sec_prod →ₗ[ℝ] Sec_prod))
          (opNorm_prod : (Sec_prod →ₗ[ℝ] Sec_prod) → ℝ)
          (eval_B : (Fin (tensorGram (B_cut n)).rk → ℝ) →ₗ[ℝ] Sec_prod)
          (eval_L : (Fin L_amb.rk → ℝ) →ₗ[ℝ] Sec_prod)
          (S_int : Matrix (Fin L_amb.rk) (Fin (tensorGram (B_cut n)).rk) ℤ)
          (_hS_inj : Function.Injective (S_int.map (Int.cast : ℤ → ℝ)).mulVec)
          (T_int : Matrix (Fin (tensorGram (B_cut n)).rk) (Fin (tensorGram (B_cut n)).rk) ℤ),
          -- Pullback does not increase archimedean operator norm (`TeX 3587`)
          0 < opNorm_prod (pullback_s (act_H h_nat H_int)) ∧
          opNorm_prod (pullback_s (act_H h_nat H_int)) ≤ opNorm_A h_nat σ₀ (act_H h_nat H_int) ∧
          -- Harder–Narasimhan maximal slope over ALL injective integer sublattices of `L_amb`
          (∀ (r_sub : ℕ) (hr_sub : 0 < r_sub) (S : Matrix (Fin L_amb.rk) (Fin r_sub) ℤ)
            (hS_inj : Function.Injective (S.map (Int.cast : ℤ → ℝ)).mulVec),
            slopeGram (sublatticeGram L_amb hr_sub S hS_inj) ≤ μ_max) ∧
          -- `[ChandlerGL p. 171]` energy minimum at designated embedding `ν`
          (let U_ν : ℝ := ∑ i : Fin s0, |ν ((k : E) * v i)| ^ 2 / m_cut n i
           μ_max ≤ -(a2 * (h_nat : ℝ) * ((k : ℝ) ^ 2 * normSq)) / (1 + a2 * (h_nat : ℝ) * U_ν)) ∧
          -- Generic injectivity `T_int.det ≠ 0`, EXPLICIT commutative factorization diagram binding
          -- `S_int * T_int` to `pullback_s (act_H h_nat H_int)`, and metric Loewner contraction!
          T_int.det ≠ 0 ∧
          (∀ x : Fin (tensorGram (B_cut n)).rk → ℝ,
            eval_L (((S_int * T_int).map (Int.cast : ℤ → ℝ)).mulVec x) =
              pullback_s (act_H h_nat H_int) (eval_B x)) ∧
          let Φ_real : Matrix (Fin L_amb.rk) (Fin (tensorGram (B_cut n)).rk) ℝ :=
            (S_int * T_int).map (Int.cast : ℤ → ℝ)
          let C : ℝ := opNorm_prod (pullback_s (act_H h_nat H_int))
          ((C ^ 2) • (tensorGram (B_cut n)).gram - Φ_realᵀ * L_amb.gram * Φ_real).PosSemidef

end BSDArtinCMRM.Inputs
