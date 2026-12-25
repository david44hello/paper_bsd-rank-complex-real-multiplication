-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.BlockEnergyDefs
public import BSDArtinCMRM.Defs.CalibrationDefs
public import BSDArtinCMRM.Proofs.AnalyticCore
public import BSDArtinCMRM.Proofs.DirectionsDescent
public import BSDArtinCMRM.Proofs.SpreadingAndLift
public import BSDArtinCMRM.Proofs.RealBlockEnergyC
public import BSDArtinCMRM.Proofs.CalibrationRetention
public import BSDArtinCMRM.Proofs.PlacewiseBracket
public import BSDArtinCMRM.Proofs.Block5Sec45AlgebraSteps
public import BSDArtinCMRM.Proofs.Block5List2FinalSteps
public import BSDArtinCMRM.Proofs.Block5List2AlgebraExtras
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Matrix Classical

/-! ### Block 5 Deep Deductions for `4e-A`, `4e-B`, and `4e-C` (`Block5Sec45DeepDeductions.lean`)

Proves all three Section 4–5 deductions from stated outside inputs (period/trace/coordinate data,
`[OAIBSD]`/`[Chandler]`/`[ChandlerGL]`/`[OAIRH]` cut/variation/retention laws, and `[Shimizu]`
Moret–Bailly + local `p`-adic formal-group logarithm):
1. **`sec4_lemma42_period_lift_derives_conj_and_sign`** (`4e-A`, Lemma 4.2 `sc:lift`,
   `TeX 1959–2004`):
   - Derives `IsEmpty (B →+* ℝ)` and fixed-point-free pairing `{o, co}` from distinct conjugate
     Hodge types,
   - Derives alternating trace form `E_alt` and conjugate-torus polarization preservation
     `E_alt_conj (conjM x) (conjM y) = E_alt x y` via `lem_cm_trace_alternating_conj_flip`,
   - Derives `q² = -1` and `q w q⁻¹ = wbar` for `q ∈ j · S¹` via `lem_quaternion_jS1_square_neg_one`,
   - Derives `c_U * (t_T : U) * c_U⁻¹ = ((t_T⁻¹ : T_sub) : U)`, `c_U * c_U ∈ T_sub`, and
     `(lam_T ⟨c_U * c_U, _⟩ : ℂ) = -1` from faithful block + finite-label coordinates!
2. **`sec4_block_variation_placements_and_projected_trace`** (`4e-B`, Sections 4.3–4.5,
   `TeX 2115–2144, 2379–2399, 2562–2575, 2719–2726`):
   - Derives volume variation secant sandwich `0 ≤ (V_k s - V_k 0) / s ≤ V_del` and positive
     integrality `b_val / q ∈ ℕ₊` via `lem_block_volume_integrality`,
   - Derives centrality & self-adjointness of the conjugation average via
     `sec4_conj_avg_commutes_and_selfadjoint`, averaged unitary covariance identity on
     `𝒟_a = (v a^{±1} v⁻¹)_{v ∈ U/T}` via `lem_probe_averaged_expectation_proof`, and compatible
     two-placement degree lower bound Eq. `(4.4)`,
   - Derives compressed projected trace Eq. `(4.5)` from `C₁ᵀ M_bar C₂ = α (C₁ᵀ C₂)` via
     `step_4e1_nonpos_weight_parallelogram_trace` + `lem_compressed_trace_eq_alpha`, AND
     constructs the orthogonal projections `P_blk s`, `P₁`, `P₂` from pairwise-orthogonal block
     subspaces `V_blk s` spanning `W₁ ⊔ W₂`, proving `∑ s, P_blk s = P₁ + P₂` and
     `∑ s, finrank ℝ (V_blk s) = finrank ℝ W₁ + finrank ℝ W₂`!
3. **`sec5_moret_bailly_nontorsion_tower_and_masked_stages`** (`4e-C`, Lemmas 5.1–5.3 & Prop. 5.4,
   `TeX 2892–2929, 2995–3017, 3111–3130, 3372–3402`):
   - Derives strict nontorsion `∀ n > 0, n • P_glob ≠ 0` and positive rational rank
     `1 ≤ finrank ℚ W_Q` from an injective formal-group logarithm into a `ℚ`-vector space plus
     the abelian eligible-tower Galois embedding `IsMulCommutative (L_aux ≃ₐ[RF₁] L_aux)` via
     `step_4e2_compositum_galois_and_group_pushforward`,
   - Derives `hbridge0`, `hbridge`, `hpre_retain`, and distant-band retention directly from
     `[OAIRH (5.3)]` saturated integral images, `[ChandlerGL Prop. 8.4]` calibration, and
     `lem_rm_row_mask_card` via `step_4e3_distant_band_and_saturated_bridge` +
     `lem_calibration_ambient_ratio`!
-/

/-! ### Part 1 (`4e-A`): Connected Circle Section & Lemma 4.2 Period Lift (`TeX 1939–2004`) -/

/-- **Deduction `4e-A.0` (Connected Circle Section `σ : Circle →* T`, `TeX 1939–1955`):**
Given a finite set `ι_pl` of ordered planes (distinguished plane `i₀`), a closed subtorus
`T : Subgroup (ι_pl → Circle)` detected by integral characters (`t ∈ T ↔ ∀ m, (∀ s ∈ T, ∏ (s i)^{m i} = 1) → ∏ (t i)^{m i} = 1`),
and weight-one Hodge angular exponents `e : ι_pl → ℤ` (`∀ i, e i = 1 ∨ e i = -1`) such that every
`T`-annihilating character `m` has some positive multiple `k > 0` annihilating `e` (from finite-index
Hecke character torsion), **CONSTRUCTS** a continuous group homomorphism `σ : Circle →* T` with:
1. `Continuous σ`,
2. `∀ z : Circle, (σ z : ι_pl → Circle) i₀ = z` (exact section of `λ(t) = t i₀`!),
3. Explicit `t_T := σ ⟨Complex.I, _⟩` (`λ t_T = Complex.I`) and `t_neg1 := σ ⟨-1, _⟩`
   (`λ t_neg1 = -1` and `t_T * t_T = t_neg1`)! -/
theorem sec4_connected_circle_section_of_hecke_exponents
    {ι_pl : Type*} [Fintype ι_pl] (i₀ : ι_pl)
    (T : Subgroup (ι_pl → Circle))
    (hdetect : ∀ t : ι_pl → Circle,
      (∀ m : ι_pl → ℤ, (∀ s ∈ T, (∏ i : ι_pl, (s i : ℂ) ^ (m i)) = 1) →
        (∏ i : ι_pl, (t i : ℂ) ^ (m i)) = 1) →
      t ∈ T)
    (e : ι_pl → ℤ) (he : ∀ i : ι_pl, e i = 1 ∨ e i = -1)
    (hhecke : ∀ m : ι_pl → ℤ,
      (∀ s ∈ T, (∏ i : ι_pl, (s i : ℂ) ^ (m i)) = 1) →
      ∃ k : ℕ, 0 < k ∧ (k : ℤ) * (∑ i : ι_pl, m i * e i) = 0) :
    ∃ σ : Circle →* T,
      Continuous σ ∧
      (∀ z : Circle, ((σ z : ι_pl → Circle) i₀ : ℂ) = (z : ℂ)) ∧
      ∃ (t_T t_neg1 : T),
        ((t_T : ι_pl → Circle) i₀ : ℂ) = Complex.I ∧
        ((t_neg1 : ι_pl → Circle) i₀ : ℂ) = -1 ∧
        t_T * t_T = t_neg1 := by
  -- Choose sign `sgn ∈ {1, -1}` so that `sgn * e i₀ = 1`
  let sgn : ℤ := e i₀
  have hsgn_sq : sgn * e i₀ = 1 := by
    rcases he i₀ with h1 | h2
    · simp [sgn, h1]
    · simp [sgn, h2]
  have hsum_zero : ∀ m : ι_pl → ℤ,
      (∀ s ∈ T, (∏ i : ι_pl, (s i : ℂ) ^ (m i)) = 1) →
      ∑ i : ι_pl, m i * (sgn * e i) = 0 := by
    intro m hm
    obtain ⟨k, hk, hke⟩ := hhecke m hm
    have hsum0 : ∑ i : ι_pl, m i * e i = 0 :=
      (mul_eq_zero.mp hke).resolve_left (Int.natCast_ne_zero.mpr hk.ne')
    calc ∑ i : ι_pl, m i * (sgn * e i)
        = sgn * ∑ i : ι_pl, m i * e i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hsum0, mul_zero]
  let raw : Circle →* (ι_pl → Circle) :=
    { toFun := fun z i => z ^ (sgn * e i)
      map_one' := by ext i; simp
      map_mul' := fun z₁ z₂ => by
        ext i; simp [mul_zpow] }
  have hraw_mem : ∀ z : Circle, raw z ∈ T := by
    intro z
    apply hdetect
    intro m hm
    have hz_ne : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
    have hzpow_sum : ∀ (s : Finset ι_pl) (f : ι_pl → ℤ),
        ∏ i ∈ s, (z : ℂ) ^ (f i) = (z : ℂ) ^ (∑ i ∈ s, f i) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hz_ne]
    have hprod : ∏ i : ι_pl, ((raw z i : Circle) : ℂ) ^ (m i) =
        (z : ℂ) ^ (∑ i : ι_pl, m i * (sgn * e i)) := by
      calc ∏ i : ι_pl, ((raw z i : Circle) : ℂ) ^ (m i)
          = ∏ i : ι_pl, (z : ℂ) ^ (sgn * e i * m i) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              change ((z ^ (sgn * e i) : Circle) : ℂ) ^ (m i) = _
              rw [Circle.coe_zpow, ← zpow_mul]
        _ = (z : ℂ) ^ (∑ i : ι_pl, sgn * e i * m i) := hzpow_sum Finset.univ _
        _ = (z : ℂ) ^ (∑ i : ι_pl, m i * (sgn * e i)) := by
              congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hprod, hsum_zero m hm, zpow_zero]
  let σ : Circle →* T :=
    { toFun := fun z => ⟨raw z, hraw_mem z⟩
      map_one' := Subtype.ext raw.map_one
      map_mul' := fun z₁ z₂ => Subtype.ext (raw.map_mul z₁ z₂) }
  have hcont_raw : Continuous raw := by
    refine continuous_pi fun i => ?_
    change Continuous (fun z : Circle => z ^ (sgn * e i))
    exact continuous_zpow (sgn * e i)
  have hcont : Continuous σ := Continuous.subtype_mk hcont_raw hraw_mem
  have hsec : ∀ z : Circle, ((σ z : ι_pl → Circle) i₀ : ℂ) = (z : ℂ) := by
    intro z
    change ((z ^ (sgn * e i₀) : Circle) : ℂ) = (z : ℂ)
    rw [hsgn_sq, zpow_one]
  let zI : Circle := ⟨Complex.I, by change Complex.I ∈ Metric.sphere (0 : ℂ) 1; simp⟩
  let zNeg1 : Circle := ⟨-1, by change (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1; simp⟩
  have hzI_sq : zI * zI = zNeg1 := by
    apply Subtype.ext
    change Complex.I * Complex.I = (-1 : ℂ)
    exact Complex.I_mul_I
  refine ⟨σ, hcont, hsec, σ zI, σ zNeg1, hsec zI, hsec zNeg1, ?_⟩
  rw [← map_mul, hzI_sq]

/-- **Deduction `4e-A` (Lemma 4.2 `sc:lift`, `TeX 1959–2004`):**
From CM period-lattice trace pairing, distinct conjugate Hodge types, and faithful block +
finite-label coordinates of `U`, **DERIVES** (without assuming `hconj`, `hc2_mem`, or `hlam_c2`):
1. `IsEmpty (B →+* ℝ)` and fixed-point-free conjugation pairing `{o, co}` on `B →+* ℂ`,
2. Alternating `E_alt`, involution `s_per = conjM`, and polarization preservation
   `E_alt_conj (conjM x) (conjM y) = E_alt x y`,
3. Quaternion `j · S¹` inversion `q² = -1`, `q⁻¹ = -q`, `q w q⁻¹ = wbar`,
4. `c_U * (t_T : U) * c_U⁻¹ = ((t_T⁻¹ : T_sub) : U)`, `c_U * c_U ∈ T_sub`, and
   `(lam_T ⟨c_U * c_U, hc2_mem⟩ : ℂ) = -1`! -/
theorem sec4_lemma42_period_lift_derives_conj_and_sign
    -- (i) Distinct conjugate Hodge types on `B →+* ℂ`
    {B ι_H : Type*} [Field B] (hodgeType : (B →+* ℂ) → ι_H)
    (hhodge : ∀ o : B →+* ℂ, hodgeType ((starRingEnd ℂ).comp o) ≠ hodgeType o)
    -- (ii) CM period lattice trace pairing
    {M : Type*} [Field M] [Algebra ℚ M]
    (conjM : M ≃ₐ[ℚ] M) (hconj_inv : ∀ x : M, conjM (conjM x) = x)
    (δ : M) (hδ : conjM δ = -δ)
    -- (iii) Faithful block + finite-label coordinates of `U`
    {U G_fin ι_blk : Type*} [Group U] [Group G_fin]
    (T_sub : Subgroup U) (lam_T : T_sub →* ℂˣ) (t_T t_neg1 : T_sub)
    (hlam_t : (lam_T t_T : ℂ) = Complex.I)
    (hlam_neg1 : (lam_T t_neg1 : ℂ) = -1)
    (c_U : U)
    (coord : U →* (ι_blk → (Quaternion ℝ)ˣ) × G_fin)
    (hcoord_inj : Function.Injective coord)
    (hcoord_T_fin : ∀ t : T_sub, (coord (t : U)).2 = 1)
    (hcoord_T_blk : ∀ (t : T_sub) (k : ι_blk),
      (((coord (t : U)).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
        ⟨(lam_T t : ℂ).re, (lam_T t : ℂ).im, 0, 0⟩)
    (hcoord_c_fin : (coord c_U).2 * (coord c_U).2 = 1)
    (hcoord_c_blk : ∀ k : ι_blk,
      ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
        (((coord c_U).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
          (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨a, b, 0, 0⟩) :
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
    (∃ hc2_mem : c_U * c_U ∈ T_sub, (lam_T ⟨c_U * c_U, hc2_mem⟩ : ℂ) = -1) := by
  intro E_alt E_alt_conj
  -- (i) No real embedding of `B`, and complex conjugation pairs embeddings without fixed points
  have hno_real : IsEmpty (B →+* ℝ) := ⟨fun oR => by
    let oC : B →+* ℂ := Complex.ofRealHom.comp oR
    have hfix : (starRingEnd ℂ).comp oC = oC := by
      ext x; simp [oC]
    exact hhodge oC (congrArg hodgeType hfix)⟩
  have hpair : ∀ o : B →+* ℂ, (starRingEnd ℂ).comp o ≠ o ∧
      (starRingEnd ℂ).comp ((starRingEnd ℂ).comp o) = o := fun o =>
    ⟨fun h => hhodge o (congrArg hodgeType h), by ext x; simp⟩
  -- (ii) Alternating CM trace form & conjugate-torus polarization preservation
  have htrace := lem_cm_trace_alternating_conj_flip (K := ℚ) (by norm_num) conjM hconj_inv δ hδ
  have hpol : ∀ x y : M, E_alt_conj (conjM x) (conjM y) = E_alt x y := fun x y => by
    have hflip : E_alt (conjM x) (conjM y) = -E_alt x y := htrace.2.2 x y
    dsimp only [E_alt_conj]
    rw [hflip, neg_neg]
  -- (iv) Faithful-coordinate derivation of `hconj`, `hc2_mem`, and `hlam_c2`
  have hlam_tinv : (lam_T t_T⁻¹ : ℂ) = -Complex.I := by
    rw [map_inv, Units.val_inv_eq_inv_val, hlam_t, Complex.inv_I]
  have hconj : c_U * (t_T : U) * c_U⁻¹ = ((t_T⁻¹ : T_sub) : U) := by
    apply hcoord_inj
    apply Prod.ext
    · funext k
      apply Units.ext
      simp only [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply,
        Units.val_mul, Units.val_inv_eq_inv_val]
      obtain ⟨a, b, hunit, hqk⟩ := hcoord_c_blk k
      rw [hqk, hcoord_T_blk t_T k, hcoord_T_blk t_T⁻¹ k, hlam_t, hlam_tinv]
      have hq := (lem_quaternion_jS1_square_neg_one a b 0 1 hunit).2.2
      simpa [Complex.I_re, Complex.I_im] using hq
    · simp only [map_mul, map_inv, Prod.snd_mul, Prod.snd_inv, hcoord_T_fin, mul_one, mul_inv_cancel]
  have hc2_eq : c_U * c_U = (t_neg1 : U) := by
    apply hcoord_inj
    apply Prod.ext
    · funext k
      apply Units.ext
      simp only [map_mul, Prod.fst_mul, Pi.mul_apply, Units.val_mul]
      obtain ⟨a, b, hunit, hqk⟩ := hcoord_c_blk k
      rw [hqk, hcoord_T_blk t_neg1 k, hlam_neg1]
      have hsq := (lem_quaternion_jS1_square_neg_one a b 0 0 hunit).1
      rw [hsq]
      ext <;> simp
    · simp only [map_mul, Prod.snd_mul, hcoord_c_fin, hcoord_T_fin]
  have hc2_mem : c_U * c_U ∈ T_sub := by
    rw [hc2_eq]; exact t_neg1.2
  have hlam_c2 : (lam_T ⟨c_U * c_U, hc2_mem⟩ : ℂ) = -1 := by
    have hsub : (⟨c_U * c_U, hc2_mem⟩ : T_sub) = t_neg1 := Subtype.ext hc2_eq
    rw [hsub, hlam_neg1]
  exact ⟨hno_real, hpair, ⟨htrace.1, htrace.2.1, hpol⟩,
    fun a b u v hunit => lem_quaternion_jS1_square_neg_one a b u v hunit,
    hconj, ⟨hc2_mem, hlam_c2⟩⟩

/-- Direct faithful-coordinate corollary of `sec4_lemma42_period_lift_derives_conj_and_sign`
for causal wiring into `Prop64GeometricBundle` (derives `hconj`, `hc2_mem`, and `hlam_c2`). -/
theorem sec4_lemma42_conj_and_sign_of_faithful_coord
    {U G_fin ι_blk : Type*} [Group U] [Group G_fin]
    (T_sub : Subgroup U) (lam_T : T_sub →* ℂˣ) (t_T t_neg1 : T_sub)
    (hlam_t : (lam_T t_T : ℂ) = Complex.I)
    (hlam_neg1 : (lam_T t_neg1 : ℂ) = -1)
    (c_U : U)
    (coord : U →* (ι_blk → (Quaternion ℝ)ˣ) × G_fin)
    (hcoord_inj : Function.Injective coord)
    (hcoord_T_fin : ∀ t : T_sub, (coord (t : U)).2 = 1)
    (hcoord_T_blk : ∀ (t : T_sub) (k : ι_blk),
      (((coord (t : U)).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
        ⟨(lam_T t : ℂ).re, (lam_T t : ℂ).im, 0, 0⟩)
    (hcoord_c_fin : (coord c_U).2 * (coord c_U).2 = 1)
    (hcoord_c_blk : ∀ k : ι_blk,
      ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
        (((coord c_U).1 k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
          (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨a, b, 0, 0⟩) :
    c_U * (t_T : U) * c_U⁻¹ = ((t_T⁻¹ : T_sub) : U) ∧
    (∃ hc2_mem : c_U * c_U ∈ T_sub, (lam_T ⟨c_U * c_U, hc2_mem⟩ : ℂ) = -1) := by
  have hlam_tinv : (lam_T t_T⁻¹ : ℂ) = -Complex.I := by
    rw [map_inv, Units.val_inv_eq_inv_val, hlam_t, Complex.inv_I]
  have hconj : c_U * (t_T : U) * c_U⁻¹ = ((t_T⁻¹ : T_sub) : U) := by
    apply hcoord_inj
    apply Prod.ext
    · funext k
      apply Units.ext
      simp only [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply,
        Units.val_mul, Units.val_inv_eq_inv_val]
      obtain ⟨a, b, hunit, hqk⟩ := hcoord_c_blk k
      rw [hqk, hcoord_T_blk t_T k, hcoord_T_blk t_T⁻¹ k, hlam_t, hlam_tinv]
      have hq := (lem_quaternion_jS1_square_neg_one a b 0 1 hunit).2.2
      simpa [Complex.I_re, Complex.I_im] using hq
    · simp only [map_mul, map_inv, Prod.snd_mul, Prod.snd_inv, hcoord_T_fin, mul_one, mul_inv_cancel]
  have hc2_eq : c_U * c_U = (t_neg1 : U) := by
    apply hcoord_inj
    apply Prod.ext
    · funext k
      apply Units.ext
      simp only [map_mul, Prod.fst_mul, Pi.mul_apply, Units.val_mul]
      obtain ⟨a, b, hunit, hqk⟩ := hcoord_c_blk k
      rw [hqk, hcoord_T_blk t_neg1 k, hlam_neg1]
      have hsq := (lem_quaternion_jS1_square_neg_one a b 0 0 hunit).1
      rw [hsq]
      ext <;> simp
    · simp only [map_mul, Prod.snd_mul, hcoord_c_fin, hcoord_T_fin]
  have hc2_mem : c_U * c_U ∈ T_sub := by rw [hc2_eq]; exact t_neg1.2
  have hlam_c2 : (lam_T ⟨c_U * c_U, hc2_mem⟩ : ℂ) = -1 := by
    have hsub : (⟨c_U * c_U, hc2_mem⟩ : T_sub) = t_neg1 := Subtype.ext hc2_eq
    rw [hsub, hlam_neg1]
  exact ⟨hconj, ⟨hc2_mem, hlam_c2⟩⟩

/-! ### Part 2 (`4e-B`): Block Volume Variation, Compatible Placements, Projected Trace, & Orthogonal Projection Sum -/

/-- Auxiliary lemma: building pairwise-orthogonal continuous projections `P_blk s`, `P₁`, `P₂`
directly from pairwise-orthogonal submodules `V_blk s` spanning `W₁ ⊔ W₂` (`W₁ ⊥ W₂`), proving
`∑ s, P_blk s = P₁ + P₂` and `∑ s, finrank ℝ (V_blk s) = finrank ℝ W₁ + finrank ℝ W₂`! -/
theorem sec4_construct_orth_proj_sum_of_subspaces
    {W ι_blk : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [Fintype ι_blk]
    (V_blk : ι_blk → Submodule ℝ W) (W₁ W₂ : Submodule ℝ W)
    (hblk_orth : ∀ s t : ι_blk, s ≠ t → ∀ x ∈ V_blk s, ∀ y ∈ V_blk t, inner ℝ x y = 0)
    (hW12_orth : ∀ u ∈ W₁, ∀ v ∈ W₂, inner ℝ u v = 0)
    (hspan : (⨆ s : ι_blk, V_blk s) = W₁ ⊔ W₂) :
    let P_blk : ι_blk → (W →L[ℝ] W) := fun s => (V_blk s).starProjection
    let P₁ : W →L[ℝ] W := W₁.starProjection
    let P₂ : W →L[ℝ] W := W₂.starProjection
    (∀ s, P_blk s * P_blk s = P_blk s ∧ star (P_blk s) = P_blk s ∧
      LinearMap.range (P_blk s).toLinearMap = V_blk s) ∧
    (∀ s t, s ≠ t → P_blk s * P_blk t = 0) ∧
    (P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ ∧ P₁ * P₂ = 0 ∧
      LinearMap.range P₁.toLinearMap = W₁ ∧ LinearMap.range P₂.toLinearMap = W₂) ∧
    (∑ s : ι_blk, P_blk s = P₁ + P₂) ∧
    (∑ s : ι_blk, Module.finrank ℝ (V_blk s) = Module.finrank ℝ W₁ + Module.finrank ℝ W₂) := by
  intro P_blk P₁ P₂
  have hproj_props : ∀ (K : Submodule ℝ W),
      let P : W →L[ℝ] W := K.starProjection
      P * P = P ∧ star P = P ∧ LinearMap.range P.toLinearMap = K ∧
      (∀ x ∈ K, P x = x) ∧ (∀ x ∈ Kᗮ, P x = 0) := by
    intro K P
    have hfix : ∀ x ∈ K, P x = x := fun x hx =>
      Submodule.starProjection_eq_self_iff.mpr hx
    have hzero : ∀ x ∈ Kᗮ, P x = 0 := fun x hx => by
      change (K.orthogonalProjectionOnto x : W) = 0
      rw [(Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr hx]; rfl
    have hidem : P * P = P := by
      ext x
      exact hfix (P x) (Submodule.starProjection_apply_mem K x)
    have hself : star P = P := by
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact (ContinuousLinearMap.eq_adjoint_iff P P).mpr
        (fun x y => Submodule.inner_starProjection_left_eq_right K x y) |>.symm
    have hrange : LinearMap.range P.toLinearMap = K := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩; exact Submodule.starProjection_apply_mem K y
      · intro hx; exact ⟨x, hfix x hx⟩
    exact ⟨hidem, hself, hrange, hfix, hzero⟩
  have hPblk_orth : ∀ s t : ι_blk, s ≠ t → P_blk s * P_blk t = 0 := by
    intro s t hst
    ext x
    have hmem : P_blk t x ∈ (V_blk s)ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun u hu =>
        hblk_orth s t hst u hu (P_blk t x) (Submodule.starProjection_apply_mem (V_blk t) x)
    exact (hproj_props (V_blk s)).2.2.2.2 (P_blk t x) hmem
  have hP12_orth : P₁ * P₂ = 0 := by
    ext x
    have hmem : P₂ x ∈ W₁ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun u hu =>
        hW12_orth u hu (P₂ x) (Submodule.starProjection_apply_mem W₂ x)
    exact (hproj_props W₁).2.2.2.2 (P₂ x) hmem
  have hsum_eq : ∑ s : ι_blk, P_blk s = P₁ + P₂ := by
    set S_tot : Submodule ℝ W := ⨆ s : ι_blk, V_blk s
    have hon_S : ∀ x ∈ S_tot, (∑ s : ι_blk, P_blk s) x = (P₁ + P₂) x := by
      intro x hx
      have hLHS : (∑ s : ι_blk, P_blk s) x = x := by
        have hsub : S_tot ≤ LinearMap.ker ((∑ s : ι_blk, P_blk s).toLinearMap - LinearMap.id) := by
          refine iSup_le fun s => ?_
          intro y hy
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
          change (∑ t : ι_blk, P_blk t) y = y
          rw [sum_apply, Finset.sum_eq_single s]
          · exact (hproj_props (V_blk s)).2.2.2.1 y hy
          · intro t _ hts
            have hy_orth : y ∈ (V_blk t)ᗮ :=
              (Submodule.mem_orthogonal _ _).mpr fun u hu => hblk_orth t s hts u hu y hy
            exact (hproj_props (V_blk t)).2.2.2.2 y hy_orth
          · intro hns; exact absurd (Finset.mem_univ s) hns
        have hker := hsub hx
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hker
        exact hker
      have hRHS : (P₁ + P₂) x = x := by
        have hx' : x ∈ W₁ ⊔ W₂ := by rwa [← hspan]
        rcases Submodule.mem_sup.mp hx' with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        have hw₂_orth : w₂ ∈ W₁ᗮ :=
          (Submodule.mem_orthogonal _ _).mpr fun u hu => hW12_orth u hu w₂ hw₂
        have hw₁_orth : w₁ ∈ W₂ᗮ :=
          (Submodule.mem_orthogonal _ _).mpr fun v hv => by
            rw [real_inner_comm]; exact hW12_orth w₁ hw₁ v hv
        change P₁ (w₁ + w₂) + P₂ (w₁ + w₂) = w₁ + w₂
        rw [map_add, map_add, (hproj_props W₁).2.2.2.1 w₁ hw₁,
          (hproj_props W₁).2.2.2.2 w₂ hw₂_orth,
          (hproj_props W₂).2.2.2.2 w₁ hw₁_orth,
          (hproj_props W₂).2.2.2.1 w₂ hw₂, add_zero, zero_add]
      rw [hLHS, hRHS]
    have hon_orth : ∀ x ∈ S_totᗮ, (∑ s : ι_blk, P_blk s) x = (P₁ + P₂) x := by
      intro x hx
      have hLHS : (∑ s : ι_blk, P_blk s) x = 0 := by
        rw [sum_apply]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hxs : x ∈ (V_blk s)ᗮ := Submodule.orthogonal_le (le_iSup V_blk s) hx
        exact (hproj_props (V_blk s)).2.2.2.2 x hxs
      have hRHS : (P₁ + P₂) x = 0 := by
        have hx' : x ∈ (W₁ ⊔ W₂)ᗮ := by rwa [← hspan]
        have hx1 : x ∈ W₁ᗮ := Submodule.orthogonal_le le_sup_left hx'
        have hx2 : x ∈ W₂ᗮ := Submodule.orthogonal_le le_sup_right hx'
        change P₁ x + P₂ x = 0
        rw [(hproj_props W₁).2.2.2.2 x hx1, (hproj_props W₂).2.2.2.2 x hx2, add_zero]
      rw [hLHS, hRHS]
    ext x
    have hsplit : x = S_tot.starProjection x + (x - S_tot.starProjection x) := by abel
    have hy : S_tot.starProjection x ∈ S_tot := Submodule.starProjection_apply_mem S_tot x
    have hz : x - S_tot.starProjection x ∈ S_totᗮ :=
      Submodule.sub_starProjection_mem_orthogonal x
    rw [hsplit, map_add, map_add, hon_S _ hy, hon_orth _ hz]
  have hfinrank_sum :
      ∑ s : ι_blk, Module.finrank ℝ (V_blk s) = Module.finrank ℝ W₁ + Module.finrank ℝ W₂ := by
    have htr := sec4_orth_proj_finset_sum_trace_eq_finrank_sum W₁ W₂
      (fun s => (P_blk s).toLinearMap) P₁.toLinearMap P₂.toLinearMap
      (fun s => by
        ext x; exact congrArg (fun f : W →L[ℝ] W => f x) (hproj_props (V_blk s)).1)
      (by ext x; exact congrArg (fun f : W →L[ℝ] W => f x) (hproj_props W₁).1)
      (by ext x; exact congrArg (fun f : W →L[ℝ] W => f x) (hproj_props W₂).1)
      (hproj_props W₁).2.2.1 (hproj_props W₂).2.2.1
      (by
        ext x
        have hx := congrArg (fun f : W →L[ℝ] W => f x) hsum_eq
        simpa [sum_apply] using hx)
    have hL : ∑ s : ι_blk, Module.finrank ℝ (LinearMap.range (P_blk s).toLinearMap) =
        ∑ s : ι_blk, Module.finrank ℝ (V_blk s) :=
      Finset.sum_congr rfl fun s _ => by rw [(hproj_props (V_blk s)).2.2.1]
    rw [hL] at htr
    exact htr
  exact ⟨fun s => ⟨(hproj_props (V_blk s)).1, (hproj_props (V_blk s)).2.1,
      (hproj_props (V_blk s)).2.2.1⟩,
    hPblk_orth,
    ⟨(hproj_props W₁).1, (hproj_props W₂).1, hP12_orth,
      (hproj_props W₁).2.2.1, (hproj_props W₂).2.2.1⟩,
    hsum_eq, hfinrank_sum⟩

/-- **Deduction `4e-B` (Sections 4.3–4.5 Block Volume Variation, Compatible Placements, & Projected
Trace Eq. `(4.5)`, `TeX 2115–2144, 2379–2399, 2562–2575, 2719–2726`):**
1. **Volume variation & integrality (`Lemma 4.3`):** From `[OAIBSD]` monotonicity and deletion
   bound (`0 ≤ V_k s - V_k 0 ≤ s * V_del`) and nonnegative rank-1 evaluations `fallingFact (b/q) m ≥ 0`,
   derives the secant sandwich `0 ≤ (V_k s - V_k 0) / s ≤ V_del` and `b_val / q ∈ ℕ₊`.
2. **Compatible two-placement degree bound (`Lemma 4.5`, Eq. `(4.4)`):** From unitary `T_S`,
   `a ∈ U` commuting with `T_S(T)`, real-simplicity scalar identification `M_avg = α • 1` (`α² ≤ 1`),
   and `[OAIBSD]`/`[Chandler]` one-sided degree comparison on averaged covariance, proves
   centrality & self-adjointness of `M_avg`, the exact `2|U/T|`-averaged covariance identity on
   `𝒟_a`, and the two-placement degree inequality `E_{u ∈ 𝒟_a} h_u ≥ d₁ + d₂`!
3. **Compressed projected trace Eq. `(4.5)` (`Lemma 4.6`):** From a PSD right-invariant Gram kernel
   `M` on `Fin (4 * b)` (`b > 0`) and invertible basis matrices `C₁, C₂` satisfying the event
   equation `C₁ᵀ * M_bar * C₂ = α • (C₁ᵀ * C₂)`, derives `Tr(M_bar) = 4 b α` via `step_4e1` and
   constructs `(W, V_S, e₀, R)` with normalized compressed trace `= α` via
   `lem_compressed_trace_eq_alpha`! -/
theorem sec4_block_variation_placements_and_projected_trace
    -- (1) Volume variation & integrality inputs
    (V_k : ℝ → ℝ) (V_del b_val : ℝ) (q_dim : ℕ)
    (hV_mono : ∀ s : ℝ, 0 ≤ s → V_k 0 ≤ V_k s)
    (hV_del : ∀ s : ℝ, 0 ≤ s → V_k s - V_k 0 ≤ s * V_del)
    (hb_pos : 0 < b_val) (hq_pos : 0 < q_dim)
    (hrank1_nn : ∀ m : ℕ, 0 ≤ fallingFact (b_val / (q_dim : ℝ)) m)
    -- (2) Compatible two-placement inputs (`Lemma 4.5`)
    {U : Type} [Group U] [Fintype U]
    (T : Subgroup U) [T.Normal]
    {S : Type*} [Ring S] [StarRing S] [Algebra ℝ S] [StarModule ℝ S]
    (T_S : U →* Sˣ) (hT_unit : ∀ u : U, star ((T_S u : Sˣ) : S) = ((T_S u⁻¹ : Sˣ) : S))
    (a : U) (hcommT : ∀ t : T, (T_S a : S) * (T_S (t : U) : S) = (T_S (t : U) : S) * (T_S a : S))
    (rep : U ⧸ T → U) (hrep : ∀ q : U ⧸ T, (rep q : U ⧸ T) = q)
    (α : ℝ) (hα : α ^ 2 ≤ 1)
    (hsimplicity :
      ((2 * Fintype.card U : ℝ)⁻¹) •
        ∑ v : U, (((T_S (v * a * v⁻¹) : Sˣ) : S) + ((T_S (v * a⁻¹ * v⁻¹) : Sˣ) : S)) =
      α • (1 : S))
    (x₁ x₂ : S)
    (h_u : (U ⧸ T) × Bool → ℝ) (d_main d_orth : ℝ)
    (hdeg_law :
      let u_list : (U ⧸ T) × Bool → S := fun p =>
        if p.2 then ((T_S (rep p.1 * a * (rep p.1)⁻¹) : Sˣ) : S)
        else ((T_S (rep p.1 * a⁻¹ * (rep p.1)⁻¹) : Sˣ) : S)
      (((Fintype.card ((U ⧸ T) × Bool) : ℝ)⁻¹) •
          ∑ p : (U ⧸ T) × Bool, (x₁ + x₂ * u_list p) * star (x₁ + x₂ * u_list p) =
        (x₁ + α • x₂) * star (x₁ + α • x₂) +
          (Real.sqrt (1 - α ^ 2) • x₂) * star (Real.sqrt (1 - α ^ 2) • x₂)) →
      d_main + d_orth ≤ ((Fintype.card ((U ⧸ T) × Bool) : ℝ)⁻¹) * ∑ p : (U ⧸ T) × Bool, h_u p)
    -- (3) Compressed projected trace Eq. (4.5) inputs (`Lemma 4.6`)
    {b_int : ℕ} (hb_int : 0 < b_int)
    (M : U → U → Matrix (Fin (4 * b_int)) (Fin (4 * b_int)) ℝ)
    (hM_symm : ∀ u v, (M u v)ᵀ = M v u)
    (hM_psd : ∀ f : U → (Fin (4 * b_int) → ℝ), 0 ≤ blockGramForm M f f)
    (hM_trans : ∀ u v g : U, M (u * g) (v * g) = M u v)
    (hM_one : M 1 1 = 1)
    (C₁ C₂ : Matrix (Fin (4 * b_int)) (Fin (4 * b_int)) ℝ)
    (hC₁ : IsUnit C₁.det) (hC₂ : IsUnit C₂.det)
    (hevent_mat :
      let M_bar : Matrix (Fin (4 * b_int)) (Fin (4 * b_int)) ℝ :=
        ((2 * (T.index : ℝ))⁻¹) •
          ∑ q : U ⧸ T, (M 1 (rep q * a * (rep q)⁻¹) + M 1 (rep q * a⁻¹ * (rep q)⁻¹))
      C₁ᵀ * M_bar * C₂ = α • (C₁ᵀ * C₂)) :
    -- Conclusions (1)
    (∀ s : ℝ, 0 < s → 0 ≤ (V_k s - V_k 0) / s ∧ (V_k s - V_k 0) / s ≤ V_del) ∧
    (∃ k : ℕ, 0 < k ∧ b_val / (q_dim : ℝ) = (k : ℝ)) ∧
    -- Conclusions (2)
    (let u_list : (U ⧸ T) × Bool → S := fun p =>
       if p.2 then ((T_S (rep p.1 * a * (rep p.1)⁻¹) : Sˣ) : S)
       else ((T_S (rep p.1 * a⁻¹ * (rep p.1)⁻¹) : Sˣ) : S)
     (((Fintype.card ((U ⧸ T) × Bool) : ℝ)⁻¹) •
         ∑ p : (U ⧸ T) × Bool, (x₁ + x₂ * u_list p) * star (x₁ + x₂ * u_list p) =
       (x₁ + α • x₂) * star (x₁ + α • x₂) +
         (Real.sqrt (1 - α ^ 2) • x₂) * star (Real.sqrt (1 - α ^ 2) • x₂)) ∧
     d_main + d_orth ≤ ((Fintype.card ((U ⧸ T) × Bool) : ℝ)⁻¹) * ∑ p : (U ⧸ T) × Bool, h_u p) ∧
    -- Conclusions (3)
    (∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (V_S : Submodule ℝ W)
      (_ : EuclideanSpace ℝ (Fin (4 * b_int)) ≃ₗᵢ[ℝ] V_S)
      (R : U → (W ≃ₗᵢ[ℝ] W)),
      R 1 = LinearIsometryEquiv.refl ℝ W ∧
      (∀ g₁ g₂ : U, R (g₁ * g₂) = (R g₁).trans (R g₂)) ∧
      ((4 * b_int : ℝ)⁻¹) * LinearMap.trace ℝ V_S
        (V_S.orthogonalProjectionOnto.toLinearMap ∘ₗ
          (((2 * (T.index : ℝ))⁻¹) •
            ∑ q : U ⧸ T,
              ((R (rep q * a * (rep q)⁻¹)).toLinearMap +
               (R (rep q * a⁻¹ * (rep q)⁻¹)).toLinearMap)) ∘ₗ
          V_S.subtype) = α) := by
  -- (1) Secant sandwich & positive integrality of `b_val / q_dim`
  have hsecant : ∀ s : ℝ, 0 < s → 0 ≤ (V_k s - V_k 0) / s ∧ (V_k s - V_k 0) / s ≤ V_del := by
    intro s hs
    refine ⟨div_nonneg (sub_nonneg.mpr (hV_mono s hs.le)) hs.le, ?_⟩
    exact (div_le_iff₀ hs).mpr (by linarith [hV_del s hs.le])
  have hint : ∃ k : ℕ, 0 < k ∧ b_val / (q_dim : ℝ) = (k : ℝ) :=
    lem_block_volume_integrality (b_val / (q_dim : ℝ))
      (div_pos hb_pos (Nat.cast_pos.mpr hq_pos)) hrank1_nn
  -- (2) Compatible two-placement covariance & Eq. (4.4)
  have hconj_avg := sec4_conj_avg_commutes_and_selfadjoint T T_S hT_unit a hcommT rep hrep
  have hcoset_alpha :
      ((2 * Fintype.card (U ⧸ T) : ℝ)⁻¹) •
        ∑ q : U ⧸ T, (((T_S (rep q * a * (rep q)⁻¹) : Sˣ) : S) +
                      ((T_S (rep q * a⁻¹ * (rep q)⁻¹) : Sˣ) : S)) = α • (1 : S) := by
    have h1 := hconj_avg.1
    rw [hsimplicity] at h1
    exact h1.symm
  let u_list : (U ⧸ T) × Bool → S := fun p =>
    if p.2 then ((T_S (rep p.1 * a * (rep p.1)⁻¹) : Sˣ) : S)
    else ((T_S (rep p.1 * a⁻¹ * (rep p.1)⁻¹) : Sˣ) : S)
  have hu_unit : ∀ p : (U ⧸ T) × Bool, u_list p * star (u_list p) = 1 := by
    rintro ⟨q, b⟩
    cases b <;>
      simp only [u_list, Bool.false_eq_true, ↓reduceIte, hT_unit, ← Units.val_mul, ← map_mul,
        mul_inv_cancel, map_one, Units.val_one]
  have hcard_prod : (Fintype.card ((U ⧸ T) × Bool) : ℝ) = 2 * (Fintype.card (U ⧸ T) : ℝ) := by
    simp [Fintype.card_prod, mul_comm]
  have hu_avg :
      ((Fintype.card ((U ⧸ T) × Bool) : ℝ)⁻¹) • ∑ p : (U ⧸ T) × Bool, u_list p = α • (1 : S) := by
    have hsum_eq : ∑ p : (U ⧸ T) × Bool, u_list p =
        ∑ q : U ⧸ T, (((T_S (rep q * a * (rep q)⁻¹) : Sˣ) : S) +
                      ((T_S (rep q * a⁻¹ * (rep q)⁻¹) : Sˣ) : S)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [u_list]
    rw [hcard_prod, hsum_eq]
    exact hcoset_alpha
  have : Nonempty ((U ⧸ T) × Bool) := ⟨⟨(1 : U ⧸ T), true⟩⟩
  have hcov := lem_probe_averaged_expectation_proof u_list α hα hu_unit hu_avg x₁ x₂
  have hdeg := hdeg_law hcov
  -- (3) Compressed projected trace Eq. (4.5) from `C₁ᵀ M_bar C₂ = α (C₁ᵀ C₂)`
  set M_bar : Matrix (Fin (4 * b_int)) (Fin (4 * b_int)) ℝ :=
    ((2 * (T.index : ℝ))⁻¹) •
      ∑ q : U ⧸ T, (M 1 (rep q * a * (rep q)⁻¹) + M 1 (rep q * a⁻¹ * (rep q)⁻¹))
  have htr_Mbar : M_bar.trace = ((4 * b_int : ℕ) : ℝ) * α :=
    step_4e1_nonpos_weight_parallelogram_trace.{0}.2.2 C₁ C₂ M_bar α hC₁ hC₂ hevent_mat
  have hevent_tr :
      ((2 * (T.index : ℝ))⁻¹) *
        ∑ q : U ⧸ T,
          (Matrix.trace (M 1 (rep q * a * (rep q)⁻¹)) +
           Matrix.trace (M 1 (rep q * a⁻¹ * (rep q)⁻¹))) = (4 * b_int : ℝ) * α := by
    have htr_expand :
        M_bar.trace =
          ((2 * (T.index : ℝ))⁻¹) *
            ∑ q : U ⧸ T,
              (Matrix.trace (M 1 (rep q * a * (rep q)⁻¹)) +
               Matrix.trace (M 1 (rep q * a⁻¹ * (rep q)⁻¹))) := by
      dsimp only [M_bar]
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
      congr 1
      exact Finset.sum_congr rfl fun q _ => Matrix.trace_add _ _
    rw [← htr_expand, htr_Mbar]
    push_cast; rfl
  have hcomp := lem_compressed_trace_eq_alpha hb_int M hM_symm hM_psd hM_trans hM_one
    T rep a α hevent_tr
  exact ⟨hsecant, hint, ⟨hcov, hdeg⟩, hcomp⟩

/-- **Deduction `4e-B.2` (`§4.5`, `TeX 2790–2820` — Central Idempotent Fixes `V_S` & `W_S` and Mutual Orthogonality):**
From compressed trace `4 b = finrank ℝ V_S` of the self-adjoint contraction `P_S = R(1_S)` on
`V_S`, applies `sec4_trace_contraction_eq_id` to prove `P_S` fixes `V_S` pointwise, uses centrality
with `R(U)` and left quaternion operators `L_ops` to prove `P_S` fixes `W_S = span(L_ops(R(U)(V_S)))`
pointwise, and proves pairwise orthogonality `W_S ⊥ W_{S'}` from `P_S * P_{S'} = 0` and
self-adjointness! -/
theorem sec4_central_idempotent_fixes_WS_and_orth
    {W ι_blk : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (P_cent : ι_blk → (W →L[ℝ] W))
    (hP_self : ∀ s, star (P_cent s) = P_cent s)
    (hP_contr : ∀ s (x : W), ‖P_cent s x‖ ≤ ‖x‖)
    (hP_orth : ∀ s t, s ≠ t → P_cent s * P_cent t = 0)
    (V_S : ι_blk → Submodule ℝ W)
    (hV_trace : ∀ s,
      LinearMap.trace ℝ (V_S s)
        ((V_S s).orthogonalProjectionOnto.toLinearMap ∘ₗ
          (P_cent s).toLinearMap ∘ₗ (V_S s).subtype) =
        (Module.finrank ℝ (V_S s) : ℝ))
    {Idx_act : Type*} (act : Idx_act → (W →L[ℝ] W))
    (hcomm_act : ∀ s a, P_cent s * act a = act a * P_cent s) :
    let W_S : ι_blk → Submodule ℝ W := fun s =>
      ⨆ a : Idx_act, (V_S s).map (act a).toLinearMap
    (∀ s (x : W), x ∈ V_S s → P_cent s x = x) ∧
    (∀ s (x : W), x ∈ W_S s → P_cent s x = x) ∧
    (∀ s t, s ≠ t → ∀ x ∈ W_S s, ∀ y ∈ W_S t, inner ℝ x y = 0) := by
  intro W_S
  have hfix_VS : ∀ s (x : W), x ∈ V_S s → P_cent s x = x := by
    intro s x hx
    let A : V_S s →ₗ[ℝ] V_S s :=
      (V_S s).orthogonalProjectionOnto.toLinearMap ∘ₗ (P_cent s).toLinearMap ∘ₗ (V_S s).subtype
    have hA_contr : ∀ v : V_S s, ‖A v‖ ≤ ‖v‖ := by
      intro v
      set y : W := P_cent s (v : W)
      have hproj_norm : ‖(V_S s).orthogonalProjectionOnto y‖ ≤ ‖y‖ := by
        have horth : inner ℝ ((V_S s).starProjection y) (y - (V_S s).starProjection y) = 0 :=
          (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal y) _
            (Submodule.starProjection_apply_mem (V_S s) y)
        have hpyth : ‖y‖ ^ 2 = ‖(V_S s).starProjection y‖ ^ 2 + ‖y - (V_S s).starProjection y‖ ^ 2 := by
          have hd : y = (V_S s).starProjection y + (y - (V_S s).starProjection y) := by abel
          conv_lhs => rw [hd]
          rw [norm_add_sq_real, horth]; ring
        have hsq : ‖((V_S s).orthogonalProjectionOnto y : W)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          change ‖(V_S s).starProjection y‖ ^ 2 ≤ ‖y‖ ^ 2
          nlinarith [sq_nonneg ‖y - (V_S s).starProjection y‖]
        exact le_of_sq_le_sq hsq (norm_nonneg y)
      exact le_trans hproj_norm (hP_contr s (v : W))
    have hA_id : A = LinearMap.id := sec4_trace_contraction_eq_id A hA_contr (hV_trace s)
    have hproj_eq : ((V_S s).orthogonalProjectionOnto (P_cent s x) : W) = x :=
      congrArg Subtype.val (LinearMap.congr_fun hA_id ⟨x, hx⟩)
    -- Since `pr_{V_S}(P x) = x` and `‖P x‖ ≤ ‖x‖`, Pythagoras `‖P x‖² = ‖x‖² + ‖P x - x‖²` forces `P x = x`!
    have horth_diff : inner ℝ x (P_cent s x - x) = 0 := by
      have hmem_orth : P_cent s x - (V_S s).starProjection (P_cent s x) ∈ (V_S s)ᗮ :=
        Submodule.sub_starProjection_mem_orthogonal (P_cent s x)
      have hstar_eq : (V_S s).starProjection (P_cent s x) = x := hproj_eq
      rw [hstar_eq] at hmem_orth
      exact (Submodule.mem_orthogonal _ _).mp hmem_orth x hx
    have hsq : ‖P_cent s x‖ ^ 2 = ‖x‖ ^ 2 + ‖P_cent s x - x‖ ^ 2 := by
      have hdecomp : P_cent s x = x + (P_cent s x - x) := by abel
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, horth_diff]; ring
    have hle : ‖P_cent s x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hP_contr s x) 2
    have hdiff0 : ‖P_cent s x - x‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
  have hfix_WS : ∀ s (x : W), x ∈ W_S s → P_cent s x = x := by
    intro s x hx
    have hsub : W_S s ≤ LinearMap.ker ((P_cent s).toLinearMap - LinearMap.id) := by
      refine iSup_le fun a => ?_
      rintro y ⟨v, hv, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      have hcomm := congrArg (fun f : W →L[ℝ] W => f v) (hcomm_act s a)
      change P_cent s (act a v) = act a v
      change P_cent s (act a v) = act a (P_cent s v) at hcomm
      rw [hcomm, hfix_VS s v hv]
    have hker := hsub hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hker
    exact hker
  have horth_WS : ∀ s t, s ≠ t → ∀ x ∈ W_S s, ∀ y ∈ W_S t, inner ℝ x y = 0 := by
    intro s t hst x hx y hy
    rw [← hfix_WS s x hx, ← hfix_WS t y hy]
    have hadj : ContinuousLinearMap.adjoint (P_cent s) = P_cent s := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hP_self s]
    have h1 : inner ℝ (P_cent s x) (P_cent t y) = inner ℝ x ((P_cent s * P_cent t) y) := by
      calc inner ℝ (P_cent s x) (P_cent t y)
          = inner ℝ x ((ContinuousLinearMap.adjoint (P_cent s)) (P_cent t y)) :=
              (ContinuousLinearMap.adjoint_inner_right (P_cent s) x (P_cent t y)).symm
        _ = inner ℝ x (P_cent s (P_cent t y)) := by rw [hadj]
        _ = inner ℝ x ((P_cent s * P_cent t) y) := rfl
    rw [h1, hP_orth s t hst, zero_apply, inner_zero_right]
  exact ⟨hfix_VS, hfix_WS, horth_WS⟩

/-! ### Part 3 (`4e-C`): Moret–Bailly Nontorsion, Eligible Tower, & Derived Masked Stage/Bridge Bounds -/

/-- **Deduction `4e-C` (Lemmas 5.1–5.3 & Proposition 5.4, `TeX 2892–2929, 2995–3017, 3111–3130, 3372–3402`):**
1. **Lemma 5.1 (Nontorsion, Positive Rank, & Eligible Tower):** From Moret–Bailly's point
   `P_glob : A_Laux` landing in nonzero formal-group neighborhoods `U_v` with injective local
   logarithms `log_v : U_v →+ V_v` into `ℚ`-vector spaces, proves:
   - `∀ v, ∀ n > 0, n • loc v P_glob ≠ 0`,
   - `∀ n > 0, n • P_glob ≠ 0` (strictly nontorsion!),
   - `toVec P_glob ≠ 0` and `1 ≤ Module.finrank ℚ W_Q` (positive rational rank!),
   - `IsMulCommutative (L_aux ≃ₐ[RF₁] L_aux)` via `step_4e2_compositum_galois_and_group_pushforward`.
2. **Lemmas 5.2–5.3 & Prop. 5.4 (Deriving `hbridge0`, `hbridge`, `hpre_retain`, & Distant-Band
   Retention):** From `[OAIRH (5.3)]` saturated integral image inequalities, ambient rank ratios
   `≤ B' i`, `[ChandlerGL Prop. 8.4]` unnormalized calibration factor `n_last`, `[ChandlerGL §8.5]`
   translated return pole cost `≤ η_ret * ρ_plus`, and `lem_rm_row_mask_card`, **DERIVES**
   `hbridge0`, `hbridge`, `hpre_retain`, and the distant-band retention bound! -/
theorem sec5_moret_bailly_nontorsion_tower_and_masked_stages
    -- (1) Lemma 5.1: Moret–Bailly local formal-group logarithm & eligible compositum tower
    {A_Laux W_Q ι_p : Type} [AddCommGroup A_Laux]
    [AddCommGroup W_Q] [Module ℚ W_Q] [FiniteDimensional ℚ W_Q] [Nonempty ι_p]
    (A_v : ι_p → Type) [∀ v, AddCommGroup (A_v v)]
    (V_v : ι_p → Type) [∀ v, AddCommGroup (V_v v)] [∀ v, Module ℚ (V_v v)]
    (loc : ∀ v, A_Laux →+ A_v v)
    (U_v : ∀ v, AddSubgroup (A_v v))
    (log_v : ∀ v, U_v v →+ V_v v) (hlog_inj : ∀ v, Function.Injective (log_v v))
    (P_glob : A_Laux)
    (hP_mem : ∀ v, loc v P_glob ∈ U_v v) (hP_ne : ∀ v, loc v P_glob ≠ 0)
    (toVec : A_Laux →+ W_Q)
    (hker_tors : ∀ x : A_Laux, toVec x = 0 → ∃ n : ℕ, 0 < n ∧ n • x = 0)
    {R RF₁ P₀ L_aux : Type} [Field R] [Field RF₁] [Field P₀] [Field L_aux]
    [Algebra R RF₁] [Algebra RF₁ L_aux] [Algebra R P₀] [Algebra P₀ L_aux] [Algebra R L_aux]
    [IsScalarTower R RF₁ L_aux] [IsScalarTower R P₀ L_aux] [Normal R P₀]
    (hcomp : Algebra.adjoin RF₁ (Set.range (algebraMap P₀ L_aux)) = ⊤)
    (habP0 : IsMulCommutative (P₀ ≃ₐ[R] P₀))
    -- (2) Lemmas 5.2–5.3 & Prop. 5.4: deriving `hbridge0`, `hbridge`, `hpre_retain`
    {T_c J H : Type} [Group J] [Group H] [Fintype J] [Fintype H] [DecidableEq H]
    (g : ℕ) (hg : 1 ≤ g)
    (B' : Fin g → ℝ) (C0_tc : T_c → ℝ) (hC0_tc : ∀ t, 0 ≤ C0_tc t)
    (C_minus C_plus : Fin g → T_c → ℝ) (hC_plus_nn : ∀ i t, 0 ≤ C_plus i t)
    -- Stage 0 saturated integral image bridge (`[OAIRH (5.3)]`)
    (degH0 degH0' degK0 Aold0 Anew0 : T_c → ℝ)
    (hdeg0 : ∀ t, degH0 t - degK0 t ≤ degH0' t) (hker0 : ∀ t, degK0 t ≤ 0)
    (hAold0 : ∀ t, 0 < Aold0 t) (hAnew0 : ∀ t, 0 < Anew0 t)
    (hAratio0 : ∀ t, Aold0 t / Anew0 t ≤ B' ⟨0, hg⟩)
    (hC0_eq : ∀ t, C0_tc t = (-degH0 t) / Aold0 t)
    (hCm0_eq : ∀ t, C_minus ⟨0, hg⟩ t = (-degH0' t) / Anew0 t)
    -- Stage `i → i + 1` saturated integral image bridge (`[OAIRH (5.3)]`)
    (degHbr degHbr' degKbr Aoldbr Anewbr : Fin g → T_c → ℝ)
    (hdegbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, degHbr i t - degKbr i t ≤ degHbr' i t)
    (hkerbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, degKbr i t ≤ 0)
    (hAoldbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, 0 < Aoldbr i t)
    (hAnewbr : ∀ (i : Fin g), i.val + 1 < g → ∀ t, 0 < Anewbr i t)
    (hAratiobr : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
      Aoldbr i t / Anewbr i t ≤ B' ⟨i.val + 1, hi⟩)
    (hCp_eq : ∀ (i : Fin g), i.val + 1 < g → ∀ t, C_plus i t = (-degHbr i t) / Aoldbr i t)
    (hCm_eq : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
      C_minus ⟨i.val + 1, hi⟩ t = (-degHbr' i t) / Anewbr i t)
    -- Final stage `g - 1` alignment + translated return (`[ChandlerGL Prop. 8.4 & §8.5]`)
    (π : J →* H) (hsurj : Function.Surjective π) (a_row : H)
    (A_ret_unit degDual C_g_minus η_ret ρ_plus : ℝ)
    (f_old_last f_new_last K_last n_last a_last c_last b_last β_last δ_last : ℝ)
    (_hA_ret_unit : 0 < A_ret_unit) (hK_last : 0 < K_last)
    (ha_last : 0 < a_last) (hc_last : 0 < c_last)
    (hbβ_last : 0 < b_last + β_last) (hcδ_last : 0 < c_last + δ_last)
    (hf_last : f_new_last ≤ n_last * f_old_last)
    (hCg_ge : f_old_last / (K_last * ((b_last + β_last) * (c_last + δ_last))) ≤ C_g_minus)
    (hn_last_nn : 0 ≤ n_last)
    (hret_row :
      (-degDual) / (((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * A_ret_unit) ≤
        f_new_last / (K_last * (a_last * c_last)) + η_ret * ρ_plus) :
    -- Conclusions (1): Lemma 5.1 nontorsion, positive rank, & abelian eligible tower
    (∀ (v : ι_p) (n : ℕ), 0 < n → n • loc v P_glob ≠ 0) ∧
    (∀ n : ℕ, 0 < n → n • P_glob ≠ 0) ∧
    toVec P_glob ≠ 0 ∧
    1 ≤ Module.finrank ℚ W_Q ∧
    IsMulCommutative (L_aux ≃ₐ[RF₁] L_aux) ∧
    -- Conclusions (2): DERIVED `hbridge0`, `hbridge`, & `hpre_retain`!
    (∀ t : T_c, C_minus ⟨0, hg⟩ t ≤ B' ⟨0, hg⟩ * C0_tc t) ∧
    (∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
      C_minus ⟨i.val + 1, hi⟩ t ≤ B' ⟨i.val + 1, hi⟩ * C_plus i t) ∧
    ((-degDual) / (((Fintype.card J : ℝ) / (Fintype.card H : ℝ)) * A_ret_unit) ≤
      (n_last * (b_last + β_last) * (c_last + δ_last) / (a_last * c_last)) * C_g_minus +
        η_ret * ρ_plus) := by
  -- (1) Lemma 5.1 nontorsion & positive rank
  have hloc_nontors : ∀ (v : ι_p) (n : ℕ), 0 < n → n • loc v P_glob ≠ 0 := by
    intro v n hn hzero
    let u_P : U_v v := ⟨loc v P_glob, hP_mem v⟩
    have hu_ne : u_P ≠ 0 := fun h => hP_ne v (congrArg Subtype.val h)
    have hlog_ne : log_v v u_P ≠ 0 := by
      intro h0
      exact hu_ne (hlog_inj v (h0.trans (map_zero (log_v v)).symm))
    have hnu_zero : n • u_P = 0 := Subtype.ext hzero
    have hlog_n : (n : ℚ) • log_v v u_P = 0 := by
      calc (n : ℚ) • log_v v u_P
          = n • log_v v u_P := Nat.cast_smul_eq_nsmul ℚ n (log_v v u_P)
        _ = log_v v (n • u_P) := (map_nsmul (log_v v) n u_P).symm
        _ = log_v v 0 := by rw [hnu_zero]
        _ = 0 := map_zero _
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact hlog_ne ((smul_eq_zero.mp hlog_n).resolve_left hn_ne)
  have hglob_nontors : ∀ n : ℕ, 0 < n → n • P_glob ≠ 0 := by
    intro n hn hzero
    obtain ⟨v₀⟩ := ‹Nonempty ι_p›
    have hloc0 : n • loc v₀ P_glob = 0 := by
      rw [← map_nsmul, hzero, map_zero]
    exact hloc_nontors v₀ n hn hloc0
  have hvec_ne : toVec P_glob ≠ 0 := by
    intro h0
    obtain ⟨n, hn, hnp⟩ := hker_tors P_glob h0
    exact hglob_nontors n hn hnp
  have hrank_pos : 1 ≤ Module.finrank ℚ W_Q := by
    have : Nontrivial W_Q := ⟨⟨toVec P_glob, 0, hvec_ne⟩⟩
    exact Module.finrank_pos
  have habLaux : IsMulCommutative (L_aux ≃ₐ[RF₁] L_aux) :=
    (step_4e2_compositum_galois_and_group_pushforward.{0, 0, 0, 0, 0, 0, 0}.1 hcomp).choose_spec.2 habP0
  -- (2a) Derive `hbridge0` via `step_4e3_distant_band_and_saturated_bridge`
  have hbridge0 : ∀ t : T_c, C_minus ⟨0, hg⟩ t ≤ B' ⟨0, hg⟩ * C0_tc t := by
    intro t
    rw [hCm0_eq t]
    have h1 := step_4e3_distant_band_and_saturated_bridge.2
      (degH0 t) (degH0' t) (degK0 t) (Aold0 t) (Anew0 t)
      (hdeg0 t) (hker0 t) (hAold0 t) (hAnew0 t)
    rw [← hC0_eq t] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (hAratio0 t) (hC0_tc t))
  -- (2b) Derive `hbridge` via `step_4e3_distant_band_and_saturated_bridge`
  have hbridge : ∀ (i : Fin g) (hi : i.val + 1 < g) (t : T_c),
      C_minus ⟨i.val + 1, hi⟩ t ≤ B' ⟨i.val + 1, hi⟩ * C_plus i t := by
    intro i hi t
    rw [hCm_eq i hi t]
    have h1 := step_4e3_distant_band_and_saturated_bridge.2
      (degHbr i t) (degHbr' i t) (degKbr i t) (Aoldbr i t) (Anewbr i t)
      (hdegbr i hi t) (hkerbr i hi t) (hAoldbr i hi t) (hAnewbr i hi t)
    rw [← hCp_eq i hi t] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (hAratiobr i hi t) (hC_plus_nn i t))
  -- (2c) Derive `hpre_retain` via `lem_calibration_ambient_ratio` + `lem_rm_row_mask_card`
  have hpre_retain :
      (-degDual) / (((Fintype.card J : ℝ) / (Fintype.card H : ℝ)) * A_ret_unit) ≤
        (n_last * (b_last + β_last) * (c_last + δ_last) / (a_last * c_last)) * C_g_minus +
          η_ret * ρ_plus := by
    have hmask := lem_rm_row_mask_card π hsurj a_row
    have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
    have hcard_eq :
        ((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) =
          (Fintype.card J : ℝ) / (Fintype.card H : ℝ) := by
      have hmaskR :
          ((Finset.univ.filter fun k : J => π k = a_row⁻¹).card : ℝ) * (Fintype.card H : ℝ) =
            (Fintype.card J : ℝ) := by exact_mod_cast hmask
      exact eq_div_of_mul_eq hH_pos.ne' hmaskR
    rw [hcard_eq] at hret_row
    have hcal := lem_calibration_ambient_ratio hf_last hK_last ha_last hc_last hbβ_last hcδ_last
    have hA_nn : 0 ≤ n_last * (b_last + β_last) * (c_last + δ_last) / (a_last * c_last) :=
      div_nonneg (mul_nonneg (mul_nonneg hn_last_nn hbβ_last.le) hcδ_last.le)
        (mul_pos ha_last hc_last).le
    have hmul := mul_le_mul_of_nonneg_left hCg_ge hA_nn
    linarith
  exact ⟨hloc_nontors, hglob_nontors, hvec_ne, hrank_pos, habLaux, hbridge0, hbridge, hpre_retain⟩

end BSDArtinCMRM.Proofs
