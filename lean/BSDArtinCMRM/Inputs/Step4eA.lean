-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Inputs.OutsideDefs
public import BSDArtinCMRM.Proofs.Block5Sec45DeepDeductions
public import BSDArtinCMRM.Proofs.Block5List2FinalSteps

@[expose] public section

namespace BSDArtinCMRM.Inputs

open BSDArtinCMRM BSDArtinCMRM.Proofs
open scoped BigOperators Classical

/-! ### Section 4.1–4.2 Circle Section, Lemma 4.2 Lift, & Finite Reduction (`Inputs/Step4eA.lean`)

Proves Section 4.1–4.2 and Lemma 4.2 (`TeX 1938–2005`) directly from `OutsideSec4LiftData`:
1. Derives angular-power annihilation on `T_tor` from finite index `[K_N : T_grp] < ∞` (via the
   Lagrange factorial trick on `Equiv.Perm (K_N ⧸ T_grp.subgroupOf K_N)`), `[GoelRM Prop. 2.1]`
   ordered prime returns into `K_N`, and independent Hecke character uniqueness, constructing the
   continuous connected circle section `σ_T : Circle →* D.T_tor`.
2. Proves `IsEmpty (D.B_field →+* ℝ)` and fixed-point-free pairing `{o, co}`, and constructs the
   integral CM lattice isogeny `s_int : D.Λ_per →+ D.Λ_per` and polarization-preserving
   `E_fix`-linear quasi-isogeny `s : D.M_cm ≃ₗ[ℚ] D.M_cm` (`s ∘ s = id`).
3. Derives frame identification `(coord_U c_U).blk (σ_c k) = (coord_U c_U).blk k`,
   `M`-conjugation inversion `q_k * i = (-i) * q_k`, `q_k ∈ j · S¹`, and `q_k² = -1` directly from
   the 2-object groupoid `b_frame` and wreath-product `BlockPermGrp perm_blk`, proving
   `c_U * t * c_U⁻¹ = t⁻¹` for ALL `t : T_grp` and `c_U * c_U = t_neg1 ∈ J_full` with
   `π_full (c_U²) = 1` and `γ_full (c_U²) = -1`.
4. Proves the exact 4-point Haar average equality on degree-`≤ 2` trigonometric polynomials on
   `Circle` (`TeX 1965`).
5. Constructs the provably finite quotient-subgroup reduction `U_fin, T_fin ◁ U_fin, J_fin ≤ U_fin`
   from the non-finite full preimage `J_full = 𝒦_{[B]}` via the 2-cocycle transfer coboundary in
   `Q_0 = ⟨c_U, J_full⟩ ⧸ ker(λ)` (exploiting divisibility of `T_0 ≃* Circle`), with surjective
   `π_fin : J_fin →* H`, `γ_fin : J_fin →* ℂˣ`, `t_T, t_neg1 : T_fin`, `c_fin : U_fin`!
-/

/-! ### Private Quaternion & Circle Helpers -/

private noncomputable def qCircle (z : Circle) : (Quaternion ℝ)ˣ where
  val := ⟨(z : ℂ).re, (z : ℂ).im, 0, 0⟩
  inv := ⟨(z : ℂ).re, -(z : ℂ).im, 0, 0⟩
  val_inv := by
    have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h1 : Complex.normSq (z : ℂ) = 1 := by
        have hz : ‖(z : ℂ)‖ = 1 := by simp
        rw [Complex.normSq_eq_norm_sq, hz, one_pow]
      rw [Complex.normSq_apply] at h1; linarith
    ext <;> simp <;> linarith
  inv_val := by
    have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h1 : Complex.normSq (z : ℂ) = 1 := by
        have hz : ‖(z : ℂ)‖ = 1 := by simp
        rw [Complex.normSq_eq_norm_sq, hz, one_pow]
      rw [Complex.normSq_apply] at h1; linarith
    ext <;> simp <;> linarith

private noncomputable def qCircleHom : Circle →* (Quaternion ℝ)ˣ where
  toFun := qCircle
  map_one' := by
    apply Units.ext; ext <;> simp [qCircle]
  map_mul' := fun z₁ z₂ => by
    apply Units.ext
    ext <;> (simp [qCircle, Complex.mul_re, Complex.mul_im]; try ring)

private lemma qCircleHom_val (z : Circle) :
    ((qCircleHom z : (Quaternion ℝ)ˣ) : Quaternion ℝ) = ⟨(z : ℂ).re, (z : ℂ).im, 0, 0⟩ := rfl

private lemma qCircleHom_injective : Function.Injective qCircleHom := by
  intro z₁ z₂ h
  have hq : ((qCircleHom z₁ : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
      ((qCircleHom z₂ : (Quaternion ℝ)ˣ) : Quaternion ℝ) := congrArg Units.val h
  apply Subtype.ext
  apply Complex.ext
  · exact congrArg QuaternionAlgebra.re hq
  · exact congrArg QuaternionAlgebra.imI hq

private lemma jS1_conj_qCircle (c_k : (Quaternion ℝ)ˣ) (a b : ℝ) (hunit : a ^ 2 + b ^ 2 = 1)
    (hc : (c_k : Quaternion ℝ) = (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨a, b, 0, 0⟩)
    (z : Circle) :
    c_k * qCircleHom z * c_k⁻¹ = qCircleHom z⁻¹ := by
  apply Units.ext
  have hq := (lem_quaternion_jS1_square_neg_one a b (z : ℂ).re (z : ℂ).im hunit).2.2
  have hinv_eq : ((c_k⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ) = (c_k : Quaternion ℝ)⁻¹ :=
    Units.val_inv_eq_inv_val c_k
  simp only [Units.val_mul, hinv_eq, qCircleHom_val, hc, Circle.coe_inv_eq_conj,
    Complex.conj_re, Complex.conj_im]
  exact hq

private lemma jS1_sq_eq_qCircle_neg_one (c_k : (Quaternion ℝ)ˣ) (a b : ℝ) (hunit : a ^ 2 + b ^ 2 = 1)
    (hc : (c_k : Quaternion ℝ) = (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨a, b, 0, 0⟩) :
    c_k * c_k = qCircleHom ⟨-1, by change (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1; simp⟩ := by
  apply Units.ext
  have hsq := (lem_quaternion_jS1_square_neg_one a b 0 0 hunit).1
  change (c_k : Quaternion ℝ) * (c_k : Quaternion ℝ) = ⟨(-1 : ℂ).re, (-1 : ℂ).im, 0, 0⟩
  rw [hc, hsq]; ext <;> simp

private lemma circle_divisible (n : ℕ) (hn : 0 < n) (z : Circle) :
    ∃ w : Circle, w ^ n = z := by
  let θ : ℝ := Complex.arg (z : ℂ)
  refine ⟨Circle.exp (θ / (n : ℝ)), ?_⟩
  apply Subtype.ext
  rw [Circle.coe_pow]
  change (Complex.exp ((θ / (n : ℝ) : ℝ) * Complex.I)) ^ n = (z : ℂ)
  rw [← Complex.exp_nat_mul]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have harg : (n : ℂ) * (((θ / (n : ℝ) : ℝ) : ℂ) * Complex.I) = (θ : ℂ) * Complex.I := by
    push_cast; field_simp [hnC]
  rw [harg]
  have hnorm : ‖(z : ℂ)‖ = 1 := by simp
  have hpolar := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [hnorm, Complex.ofReal_one, one_mul] at hpolar
  exact hpolar

/-- Exact 4-point average on `Circle` (`TeX 1965`): on every degree-`≤ 2` trigonometric polynomial
`z ↦ a_{-2} z^{-2} + a_{-1} z^{-1} + a_0 + a_1 z + a_2 z^2`, averaging over `{1, i, -1, -i}`
equals the constant term `a_0` (the Haar integral over `S¹`). -/
theorem step4eA_haar_four_point_avg (a_m2 a_m1 a_0 a_1 a_2 : ℂ) :
    let f : Circle → ℂ := fun z =>
      a_m2 * (z : ℂ) ^ (-2 : ℤ) + a_m1 * (z : ℂ) ^ (-1 : ℤ) + a_0 + a_1 * (z : ℂ) + a_2 * (z : ℂ) ^ 2
    let z1 : Circle := 1
    let zI : Circle := ⟨Complex.I, by change Complex.I ∈ Metric.sphere (0 : ℂ) 1; simp⟩
    let zN : Circle := ⟨-1, by change (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1; simp⟩
    let zNI : Circle := ⟨-Complex.I, by change (-Complex.I : ℂ) ∈ Metric.sphere (0 : ℂ) 1; simp⟩
    ((4 : ℂ)⁻¹) * (f z1 + f zI + f zN + f zNI) = a_0 := by
  intro f z1 zI zN zNI
  dsimp only [f, z1, zI, zN, zNI]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI_inv : (Complex.I : ℂ)⁻¹ = -Complex.I := Complex.inv_I
  have hNI_inv : (-Complex.I : ℂ)⁻¹ = Complex.I := by
    rw [inv_neg, Complex.inv_I, neg_neg]
  simp only [Circle.coe_one, zpow_neg, zpow_ofNat, one_pow, inv_one,
    neg_sq, inv_neg, hI2]
  ring

/-- Internal helper: finite-index power into `T_grp` via Lagrange on `Perm(K_N / T_grp)`! -/
private lemma kn_pow_mem_T_grp {H : Type} [Group H] (D : OutsideSec4LiftData (H := H)) :
    letI := D.instGroupK
    ∃ N_fac : ℕ, 0 < N_fac ∧ ∀ f : D.K_N, ((f ^ N_fac : D.K_N) : D.K_grp) ∈ D.T_grp := by
  let _ := D.instGroupK
  let _ := D.instFinKN
  let _ : Fintype (D.K_N ⧸ D.T_grp.subgroupOf D.K_N) := Fintype.ofFinite _
  let N_fac : ℕ := Fintype.card (Equiv.Perm (D.K_N ⧸ D.T_grp.subgroupOf D.K_N))
  refine ⟨N_fac, Fintype.card_pos, fun f => ?_⟩
  let φ : D.K_N →* Equiv.Perm (D.K_N ⧸ D.T_grp.subgroupOf D.K_N) :=
    MulAction.toPermHom D.K_N (D.K_N ⧸ D.T_grp.subgroupOf D.K_N)
  have hpow1 : φ (f ^ N_fac) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  have hact1 : (f ^ N_fac) • (QuotientGroup.mk (1 : D.K_N) : D.K_N ⧸ D.T_grp.subgroupOf D.K_N) =
      QuotientGroup.mk (1 : D.K_N) := by
    have := congrArg (fun e : Equiv.Perm (D.K_N ⧸ D.T_grp.subgroupOf D.K_N) => e (QuotientGroup.mk 1)) hpow1
    exact this
  have hmk : (QuotientGroup.mk (f ^ N_fac) : D.K_N ⧸ D.T_grp.subgroupOf D.K_N) =
      QuotientGroup.mk (1 : D.K_N) := by
    have hsmul : (f ^ N_fac) • (QuotientGroup.mk (1 : D.K_N) : D.K_N ⧸ D.T_grp.subgroupOf D.K_N) =
        QuotientGroup.mk (f ^ N_fac * 1) := rfl
    rw [mul_one] at hsmul
    exact hsmul.symm.trans hact1
  have hinv_mem : (f ^ N_fac)⁻¹ * 1 ∈ D.T_grp.subgroupOf D.K_N := QuotientGroup.eq.mp hmk
  rw [mul_one] at hinv_mem
  have hmem : f ^ N_fac ∈ D.T_grp.subgroupOf D.K_N := by
    simpa using (D.T_grp.subgroupOf D.K_N).inv_mem hinv_mem
  exact hmem

/-- Internal helper exposing the explicit coordinate formula `(σ_T z) i = z ^ (e i₀ * e i)`,
DERIVED from finite index `[K_N : T_grp] < ∞`, `[GoelRM Prop. 2.1]` prime returns, and independent
Hecke character uniqueness! -/
private lemma circleSectionExplicit
    {H : Type} [Group H] (D : OutsideSec4LiftData (H := H)) :
    letI := D.instGroupK
    letI := D.instFinPl
    let sgn : ℤ := D.e_hodge D.i₀
    ∃ σ_T : Circle →* D.T_tor,
      Continuous σ_T ∧
      (∀ (z : Circle) (i : D.ι_pl), ((σ_T z : D.ι_pl → Circle) i) = z ^ (sgn * D.e_hodge i)) ∧
      (∀ z : Circle, ((σ_T z : D.ι_pl → Circle) D.i₀ : ℂ) = (z : ℂ)) := by
  let _ := D.instGroupK
  let _ := D.instFinPl
  let sgn : ℤ := D.e_hodge D.i₀
  have hsgn_sq : sgn * D.e_hodge D.i₀ = 1 := by
    rcases D.he_hodge D.i₀ with h | h <;> simp [sgn, h]
  obtain ⟨N_fac, hN_fac_pos, hpow_T⟩ := kn_pow_mem_T_grp D
  have hsum_zero : ∀ m : D.ι_pl → ℤ,
      (∀ s ∈ D.T_tor, (∏ i : D.ι_pl, (s i : ℂ) ^ (m i)) = 1) →
      ∑ i : D.ι_pl, m i * (sgn * D.e_hodge i) = 0 := by
    intro m hm
    let k : D.ι_pl → ℤ := fun i => (N_fac : ℤ) * m i
    have hk_hecke : ∀ v : D.Place_N, v ∉ D.S_bad_N →
        (∏ i : D.ι_pl, (D.ψ_hecke i v) ^ (k i)) = 1 := by
      intro v hv
      obtain ⟨f_v, hf_v⟩ := D.hprime_return v hv
      let t_v : D.T_grp := ⟨((f_v ^ N_fac : D.K_N) : D.K_grp), hpow_T f_v⟩
      let s_v : D.T_tor := D.eT t_v
      have hs_coord : ∀ i : D.ι_pl, (s_v : D.ι_pl → Circle) i = (D.ψ_hecke i v) ^ N_fac := by
        intro i
        have hkn := D.hcoord_KN_ext t_v
        have hsub : (⟨(t_v : D.K_grp), D.hTK_N t_v.2⟩ : D.K_N) = f_v ^ N_fac := Subtype.ext rfl
        rw [hsub, map_pow] at hkn
        have hi := congrFun hkn.symm i
        rw [Pi.pow_apply, hf_v i] at hi
        exact hi
      apply Subtype.ext
      rw [Circle.coe_one]
      have hprodC : (((∏ i : D.ι_pl, (D.ψ_hecke i v) ^ (k i) : Circle) : ℂ)) =
          ∏ i : D.ι_pl, ((s_v : D.ι_pl → Circle) i : ℂ) ^ (m i) := by
        have hcoe_prod : ∀ (S : Finset D.ι_pl) (g : D.ι_pl → Circle),
            ((∏ i ∈ S, g i : Circle) : ℂ) = ∏ i ∈ S, (g i : ℂ) := by
          intro S g
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, Circle.coe_mul, ih]
        rw [hcoe_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hs_coord i, Circle.coe_zpow, Circle.coe_pow]
        dsimp only [k]
        rw [zpow_mul, zpow_natCast]
      rw [hprodC]
      exact hm s_v.1 s_v.2
    obtain ⟨M_ord, hM_pos, hcircle⟩ := D.hhecke_unique k hk_hecke
    set S : ℤ := ∑ i : D.ι_pl, m i * D.e_hodge i
    have hk_sum : ∑ i : D.ι_pl, k i * D.e_hodge i = (N_fac : ℤ) * S := by
      dsimp only [k, S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hS0 : S = 0 := by
      by_contra hS_ne
      set K : ℤ := (M_ord : ℤ) * ((N_fac : ℤ) * S)
      have hK_ne : (K : ℝ) ≠ 0 := by
        have hK_int : K ≠ 0 :=
          mul_ne_zero (Int.natCast_ne_zero.mpr hM_pos.ne')
            (mul_ne_zero (Int.natCast_ne_zero.mpr hN_fac_pos.ne') hS_ne)
        exact Int.cast_ne_zero.mpr hK_int
      let θ : ℝ := Real.pi / (2 * (K : ℝ))
      let z₀ : Circle := Circle.exp θ
      have hz_pow := hcircle z₀
      rw [hk_sum] at hz_pow
      have hval : ((z₀ ^ K : Circle) : ℂ) = 1 := by rw [hz_pow]; rfl
      have hcexp : ((z₀ ^ K : Circle) : ℂ) = Complex.exp ((K : ℂ) * ((θ : ℂ) * Complex.I)) := by
        rw [Circle.coe_zpow]
        change (Complex.exp (θ * Complex.I)) ^ K = _
        rw [← Complex.exp_int_mul]
      rw [hcexp] at hval
      have harg : (K : ℂ) * ((θ : ℂ) * Complex.I) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [θ]
        push_cast
        have hK_neC : (K : ℂ) ≠ 0 := by exact_mod_cast hK_ne
        field_simp [hK_neC]
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hval
      have hre := congrArg Complex.re hval
      simp [Real.cos_pi_div_two] at hre
    calc ∑ i : D.ι_pl, m i * (sgn * D.e_hodge i)
        = sgn * S := by
            dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hS0, mul_zero]
  let raw : Circle →* (D.ι_pl → Circle) :=
    { toFun := fun z i => z ^ (sgn * D.e_hodge i)
      map_one' := by ext i; simp
      map_mul' := fun z₁ z₂ => by ext i; simp [mul_zpow] }
  have hraw_mem : ∀ z : Circle, raw z ∈ D.T_tor := by
    intro z
    apply D.hdetect
    intro m hm
    have hz_ne : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
    have hzpow_sum : ∀ (s : Finset D.ι_pl) (f : D.ι_pl → ℤ),
        ∏ i ∈ s, (z : ℂ) ^ (f i) = (z : ℂ) ^ (∑ i ∈ s, f i) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hz_ne]
    have hprod : ∏ i : D.ι_pl, ((raw z i : Circle) : ℂ) ^ (m i) =
        (z : ℂ) ^ (∑ i : D.ι_pl, m i * (sgn * D.e_hodge i)) := by
      calc ∏ i : D.ι_pl, ((raw z i : Circle) : ℂ) ^ (m i)
          = ∏ i : D.ι_pl, (z : ℂ) ^ (sgn * D.e_hodge i * m i) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              change ((z ^ (sgn * D.e_hodge i) : Circle) : ℂ) ^ (m i) = _
              rw [Circle.coe_zpow, ← zpow_mul]
        _ = (z : ℂ) ^ (∑ i : D.ι_pl, sgn * D.e_hodge i * m i) := hzpow_sum Finset.univ _
        _ = (z : ℂ) ^ (∑ i : D.ι_pl, m i * (sgn * D.e_hodge i)) := by
              congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hprod, hsum_zero m hm, zpow_zero]
  let σ_T : Circle →* D.T_tor :=
    { toFun := fun z => ⟨raw z, hraw_mem z⟩
      map_one' := Subtype.ext raw.map_one
      map_mul' := fun z₁ z₂ => Subtype.ext (raw.map_mul z₁ z₂) }
  have hcont : Continuous σ_T :=
    Continuous.subtype_mk (continuous_pi fun i => continuous_zpow (sgn * D.e_hodge i)) hraw_mem
  have hsec : ∀ z : Circle, ((σ_T z : D.ι_pl → Circle) D.i₀ : ℂ) = (z : ℂ) := by
    intro z
    change ((z ^ (sgn * D.e_hodge D.i₀) : Circle) : ℂ) = (z : ℂ)
    rw [hsgn_sq, zpow_one]
  exact ⟨σ_T, hcont, fun _ _ => rfl, hsec⟩

/-- **Connected Circle Section, CM Period Quasi-Isogeny, & Lemma 4.2 Lift (`step4eA_circle_section_and_lift`):**
Proves every Section 4.1–4.2 and Lemma 4.2 deduction in the actual (non-finite) group `K_grp`
and wreath-product `BlockPermGrp perm_blk` directly from `OutsideSec4LiftData`! -/
theorem step4eA_circle_section_and_lift
    {H : Type} [Group H] (D : OutsideSec4LiftData (H := H)) :
    letI := D.instGroupK
    letI := D.instFinPl
    letI := D.instFieldB
    letI := D.instFieldM
    letI := D.instAlgQM
    letI := D.instGroupGfin
    letI := D.instFinGfin
    letI := D.instFinBlk
    let E_alt : D.M_cm → D.M_cm → ℚ := fun x y => Algebra.trace ℚ D.M_cm (D.δ_cm * x * D.conjM y)
    let E_alt_conj : D.M_cm → D.M_cm → ℚ := fun x y => -E_alt x y
    (∃ (σ_T : Circle →* D.T_tor) (t_T t_neg1 : D.T_grp),
      Continuous σ_T ∧
      (∀ z : Circle, ((σ_T z : D.ι_pl → Circle) D.i₀ : ℂ) = (z : ℂ)) ∧
      ((D.eT t_T : D.ι_pl → Circle) D.i₀ : ℂ) = Complex.I ∧
      ((D.eT t_neg1 : D.ι_pl → Circle) D.i₀ : ℂ) = -1 ∧
      t_T * t_T = t_neg1 ∧
      (∀ t : D.T_grp,
        D.c_U * ⟨(t : D.K_grp), D.hTU t.2⟩ * D.c_U⁻¹ =
          ⟨((t⁻¹ : D.T_grp) : D.K_grp), D.hTU t⁻¹.2⟩) ∧
      D.c_U * D.c_U = ⟨(t_neg1 : D.K_grp), D.hTU t_neg1.2⟩ ∧
      -- Exact Lemma 4.2 lift conclusion (`TeX 1960–1963`): `c² ∈ J_full`, `π_full(c²) = 1`, `γ_full(c²) = -1`!
      (∃ hc2_J : D.c_U * D.c_U ∈ D.J_full,
        D.π_full ⟨D.c_U * D.c_U, hc2_J⟩ = 1 ∧ (D.γ_full ⟨D.c_U * D.c_U, hc2_J⟩ : ℂ) = -1)) ∧
    IsEmpty (D.B_field →+* ℝ) ∧
    (∀ o : D.B_field →+* ℂ, (starRingEnd ℂ).comp o ≠ o ∧
      (starRingEnd ℂ).comp ((starRingEnd ℂ).comp o) = o) ∧
    (∃ (s_int : D.Λ_per →+ D.Λ_per) (s : D.M_cm ≃ₗ[ℚ] D.M_cm),
      (∀ x : D.Λ_per, (s_int x : D.M_cm) = (D.N_den : ℚ) • s (x : D.M_cm)) ∧
      (∀ y x : D.M_cm, D.conjM y = y → s (y * x) = y * s x) ∧
      (∀ m x : D.M_cm, s (m * x) = D.conjM m * s x) ∧
      (∀ x : D.M_cm, s (s x) = x) ∧
      (∀ x y : D.M_cm, E_alt_conj (s x) (s y) = E_alt x y)) ∧
    (∀ k : D.ι_blk,
      ((D.coord_U D.c_U).blk (D.perm_blk (D.coord_U D.c_U).fin k) = (D.coord_U D.c_U).blk k) ∧
      (((D.coord_U D.c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) * (⟨0, 1, 0, 0⟩ : Quaternion ℝ) =
        (⟨0, -1, 0, 0⟩ : Quaternion ℝ) * (((D.coord_U D.c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) ∧
      (∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
        (((D.coord_U D.c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
          (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨a, b, 0, 0⟩) ∧
      (((D.coord_U D.c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) *
        (((D.coord_U D.c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) = -1) := by
  let _ := D.instGroupK
  let _ := D.instFinPl
  let _ := D.instFieldB
  let _ := D.instFieldM
  let _ := D.instAlgQM
  let _ := D.instFinM
  let _ := D.instGroupGfin
  let _ := D.instFinGfin
  let _ := D.instFinBlk
  intro E_alt E_alt_conj
  -- (1) Integral CM lattice isogeny `s_int` & rational quasi-isogeny `s`
  let s_int : D.Λ_per →+ D.Λ_per :=
    { toFun := fun x => ⟨(D.N_den : ℚ) • D.conjM (x : D.M_cm), D.hΛ_comm (x : D.M_cm) x.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by
        change (D.N_den : ℚ) • D.conjM ((x : D.M_cm) + (y : D.M_cm)) =
          (D.N_den : ℚ) • D.conjM (x : D.M_cm) + (D.N_den : ℚ) • D.conjM (y : D.M_cm)
        rw [map_add, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_add]) }
  let s : D.M_cm ≃ₗ[ℚ] D.M_cm := D.conjM.toLinearEquiv
  have htrace := lem_cm_trace_alternating_conj_flip (K := ℚ) (by norm_num) D.conjM D.hconjM_inv D.δ_cm D.hδ_cm
  have hE_s : ∀ y x : D.M_cm, D.conjM y = y → s (y * x) = y * s x := fun y x hy => by
    change D.conjM (y * x) = y * D.conjM x; rw [map_mul, hy]
  have hM_tf :
      if (true : Bool) = false then
        ∀ m x : D.M_cm, s (m * x) = m * s x
      else
        ∀ m x : D.M_cm, s (m * x) = D.conjM m * s x := by
    simp only [Bool.true_eq_false, ↓reduceIte]; exact fun m x => map_mul D.conjM m x
  have hM_ft :
      if (false : Bool) = true then
        ∀ m x : D.M_cm, s (m * x) = m * s x
      else
        ∀ m x : D.M_cm, s (m * x) = D.conjM m * s x := by
    simp only [Bool.false_eq_true, ↓reduceIte]; exact fun m x => map_mul D.conjM m x
  have hM_id :
      if (false : Bool) = false then
        ∀ m x : D.M_cm, (LinearEquiv.refl ℚ D.M_cm) (m * x) = m * (LinearEquiv.refl ℚ D.M_cm) x
      else
        ∀ m x : D.M_cm, (LinearEquiv.refl ℚ D.M_cm) (m * x) = D.conjM m * (LinearEquiv.refl ℚ D.M_cm) x := by
    simp only [↓reduceIte]; exact fun _ _ => rfl
  have hpol_tf :
      if (true : Bool) = false then
        ∀ x y : D.M_cm, Algebra.trace ℚ D.M_cm (D.δ_cm * s x * D.conjM (s y)) =
          Algebra.trace ℚ D.M_cm (D.δ_cm * x * D.conjM y)
      else
        ∀ x y : D.M_cm, Algebra.trace ℚ D.M_cm (D.δ_cm * s x * D.conjM (s y)) =
          -Algebra.trace ℚ D.M_cm (D.δ_cm * x * D.conjM y) := by
    simp only [Bool.true_eq_false, ↓reduceIte]; exact fun x y => htrace.2.2 x y
  have hpol_ft :
      if (false : Bool) = true then
        ∀ x y : D.M_cm, Algebra.trace ℚ D.M_cm (D.δ_cm * s x * D.conjM (s y)) =
          Algebra.trace ℚ D.M_cm (D.δ_cm * x * D.conjM y)
      else
        ∀ x y : D.M_cm, Algebra.trace ℚ D.M_cm (D.δ_cm * s x * D.conjM (s y)) =
          -Algebra.trace ℚ D.M_cm (D.δ_cm * x * D.conjM y) := by
    simp only [Bool.false_eq_true, ↓reduceIte]; exact fun x y => htrace.2.2 x y
  have hpol_id :
      if (false : Bool) = false then
        ∀ x y : D.M_cm, Algebra.trace ℚ D.M_cm (D.δ_cm * (LinearEquiv.refl ℚ D.M_cm) x * D.conjM ((LinearEquiv.refl ℚ D.M_cm) y)) =
          Algebra.trace ℚ D.M_cm (D.δ_cm * x * D.conjM y)
      else
        ∀ x y : D.M_cm, Algebra.trace ℚ D.M_cm (D.δ_cm * (LinearEquiv.refl ℚ D.M_cm) x * D.conjM ((LinearEquiv.refl ℚ D.M_cm) y)) =
          -Algebra.trace ℚ D.M_cm (D.δ_cm * x * D.conjM y) := by
    simp only [↓reduceIte]; exact fun _ _ => rfl
  have hs_trans : s.trans s = LinearEquiv.refl ℚ D.M_cm := by
    ext x; exact D.hconjM_inv x
  have hs_iM : ∀ x : D.M_cm, s (D.i_M * x) = (-D.i_M) * s x := fun x => by
    change D.conjM (D.i_M * x) = (-D.i_M) * D.conjM x
    rw [map_mul, D.hi_M_conj]
  -- (2) Derive `b(s) * b(^c s) = 1`, equal entries across `{k, σ_c k}`, and `q_k ∈ j · S¹`
  have hc_blk : ∀ k : D.ι_blk,
      ((D.coord_U D.c_U).blk (D.perm_blk (D.coord_U D.c_U).fin k) = (D.coord_U D.c_U).blk k) ∧
      (((D.coord_U D.c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) * (⟨0, 1, 0, 0⟩ : Quaternion ℝ) =
        (⟨0, -1, 0, 0⟩ : Quaternion ℝ) * (((D.coord_U D.c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) ∧
      (∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
        (((D.coord_U D.c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
          (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨a, b, 0, 0⟩) ∧
      (((D.coord_U D.c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) *
        (((D.coord_U D.c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) = -1 := by
    intro k
    have hbs_inv : D.b_frame k true false s hM_tf hpol_tf * D.b_frame k false true s hM_ft hpol_ft = 1 := by
      have hM_ss :
          if (false : Bool) = false then
            ∀ m x : D.M_cm, (s.trans s) (m * x) = m * (s.trans s) x
          else
            ∀ m x : D.M_cm, (s.trans s) (m * x) = D.conjM m * (s.trans s) x := by
        rw [hs_trans]; exact hM_id
      have hpol_ss :
          if (false : Bool) = false then
            ∀ x y : D.M_cm, Algebra.trace ℚ D.M_cm (D.δ_cm * (s.trans s) x * D.conjM ((s.trans s) y)) =
              Algebra.trace ℚ D.M_cm (D.δ_cm * x * D.conjM y)
          else
            ∀ x y : D.M_cm, Algebra.trace ℚ D.M_cm (D.δ_cm * (s.trans s) x * D.conjM ((s.trans s) y)) =
              -Algebra.trace ℚ D.M_cm (D.δ_cm * x * D.conjM y) := by
        rw [hs_trans]; exact hpol_id
      rw [← D.hb_trans k false true false s s hM_ft hpol_ft hM_tf hpol_tf hM_ss hpol_ss]
      have : D.b_frame k false false (s.trans s) hM_ss hpol_ss =
          D.b_frame k false false (LinearEquiv.refl ℚ D.M_cm) hM_id hpol_id := by
        congr 1
      rw [this, D.hb_refl k false hM_id hpol_id]
    have hq_pair : (D.coord_U D.c_U).blk (D.perm_blk (D.coord_U D.c_U).fin k) = (D.coord_U D.c_U).blk k := by
      have hinv_eq : (D.b_frame k true false s hM_tf hpol_tf)⁻¹ = D.b_frame k false true s hM_ft hpol_ft :=
        inv_eq_of_mul_eq_one_right hbs_inv
      rw [D.hframe_id_hi k hM_ft hpol_ft, D.hframe_id_lo k hM_tf hpol_tf]
      calc D.q₂_raw k * D.b_frame k false true s hM_ft hpol_ft
          = (D.b_frame k true false s hM_tf hpol_tf * D.b_frame k false true s hM_ft hpol_ft) *
              D.q₂_raw k * (D.b_frame k true false s hM_tf hpol_tf)⁻¹ := by
                rw [hbs_inv, one_mul, hinv_eq]
        _ = D.b_frame k true false s hM_tf hpol_tf *
              (D.b_frame k false true s hM_ft hpol_ft * D.q₂_raw k) *
              (D.b_frame k true false s hM_tf hpol_tf)⁻¹ := by group
        _ = D.b_frame k true false s hM_tf hpol_tf *
              (D.q₁_raw k * D.b_frame k true false s hM_tf hpol_tf) *
              (D.b_frame k true false s hM_tf hpol_tf)⁻¹ := by rw [← D.hnat_raw k hM_tf hpol_tf hpol_ft]
        _ = D.b_frame k true false s hM_tf hpol_tf * D.q₁_raw k := by group
    have hanti :
        (((D.coord_U D.c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) * (⟨0, 1, 0, 0⟩ : Quaternion ℝ) =
          (⟨0, -1, 0, 0⟩ : Quaternion ℝ) * (((D.coord_U D.c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ) := by
      rw [D.hframe_id_lo k hM_tf hpol_tf, Units.val_mul, mul_assoc, D.hc_transport k, ← mul_assoc,
        D.hb_intertwine k s hM_tf hpol_tf hs_iM, mul_assoc]
    set q : Quaternion ℝ := (((D.coord_U D.c_U).blk k : (Quaternion ℝ)ˣ) : Quaternion ℝ)
    have hnorm : Quaternion.normSq q = 1 := D.hcoord_c_norm k
    have hre : q.re = 0 := by
      have himI := congrArg QuaternionAlgebra.imI hanti
      simp at himI; linarith
    have himI : q.imI = 0 := by
      have hre_eq := congrArg QuaternionAlgebra.re hanti
      simp at hre_eq; linarith
    have hnorm_sum : q.imJ ^ 2 + (-q.imK) ^ 2 = 1 := by
      rw [Quaternion.normSq_def'] at hnorm
      rw [hre, himI] at hnorm; nlinarith
    have hq_jS1 : q = (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨q.imJ, -q.imK, 0, 0⟩ := by
      ext <;> simp [hre, himI]
    have hsq : q * q = -1 := by
      rw [hq_jS1]; exact (lem_quaternion_jS1_square_neg_one q.imJ (-q.imK) 0 0 hnorm_sum).1
    exact ⟨hq_pair, hanti, ⟨q.imJ, -q.imK, hnorm_sum, hq_jS1⟩, hsq⟩
  obtain ⟨σ_T, hcont, hσ_coord, hsec⟩ := circleSectionExplicit D
  let sgn : ℤ := D.e_hodge D.i₀
  let zI : Circle := ⟨Complex.I, by change Complex.I ∈ Metric.sphere (0 : ℂ) 1; simp⟩
  let zNeg1 : Circle := ⟨-1, by change (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1; simp⟩
  have hzI_sq : zI * zI = zNeg1 := by
    apply Subtype.ext; change Complex.I * Complex.I = (-1 : ℂ); exact Complex.I_mul_I
  let t_T : D.T_grp := D.eT.symm (σ_T zI)
  let t_neg1 : D.T_grp := D.eT.symm (σ_T zNeg1)
  have ht_T_eT : D.eT t_T = σ_T zI := D.eT.apply_symm_apply _
  have ht_neg1_eT : D.eT t_neg1 = σ_T zNeg1 := D.eT.apply_symm_apply _
  have ht_sq : t_T * t_T = t_neg1 := by
    change D.eT.symm (σ_T zI) * D.eT.symm (σ_T zI) = D.eT.symm (σ_T zNeg1)
    rw [← map_mul, ← map_mul, hzI_sq]
  have hc_fin_inv : (D.coord_U D.c_U).fin⁻¹ = (D.coord_U D.c_U).fin :=
    inv_eq_of_mul_eq_one_left D.hcoord_c_fin
  -- Conjugation by `c_U` inverts EVERY element of `T_grp` in the wreath product `BlockPermGrp`!
  have hconj_all : ∀ t : D.T_grp,
      D.c_U * ⟨(t : D.K_grp), D.hTU t.2⟩ * D.c_U⁻¹ =
        ⟨((t⁻¹ : D.T_grp) : D.K_grp), D.hTU t⁻¹.2⟩ := by
    intro t
    apply D.hcoord_inj
    apply BlockPermGrp.ext
    · funext k
      obtain ⟨_, _, ⟨a, b, hunit, hqk⟩, _⟩ := hc_blk k
      have htk : ∀ k' : D.ι_blk,
          (D.coord_U ⟨(t : D.K_grp), D.hTU t.2⟩).blk k' =
            qCircleHom ((D.eT t : D.ι_pl → Circle) (D.i_of_blk k')) := fun k' => by
        apply Units.ext; rw [D.hcoord_T_blk t k', qCircleHom_val]
      have htinv_k : (D.coord_U ⟨((t⁻¹ : D.T_grp) : D.K_grp), D.hTU t⁻¹.2⟩).blk k =
          qCircleHom (((D.eT t : D.ι_pl → Circle) (D.i_of_blk k))⁻¹) := by
        apply Units.ext; rw [D.hcoord_T_blk t⁻¹ k, map_inv, qCircleHom_val]; rfl
      rw [map_mul, map_mul, map_inv, BlockPermGrp.mul_blk, BlockPermGrp.mul_blk,
        BlockPermGrp.inv_blk, BlockPermGrp.mul_fin, D.hcoord_T_fin t, mul_one,
        hc_fin_inv, ← Equiv.Perm.mul_apply, ← map_mul, D.hcoord_c_fin, map_one,
        Equiv.Perm.one_apply, htk, D.hT_conj_eq t k, htinv_k]
      exact jS1_conj_qCircle ((D.coord_U D.c_U).blk k) a b hunit hqk _
    · rw [map_mul, map_mul, map_inv, BlockPermGrp.mul_fin, BlockPermGrp.mul_fin,
        BlockPermGrp.inv_fin, D.hcoord_T_fin t, D.hcoord_T_fin t⁻¹, mul_one, mul_inv_cancel]
  -- Wreath-product square `c_U * c_U = t_neg1`
  have hc2 : D.c_U * D.c_U = ⟨(t_neg1 : D.K_grp), D.hTU t_neg1.2⟩ := by
    apply D.hcoord_inj
    apply BlockPermGrp.ext
    · funext k
      obtain ⟨hpair_k, _, ⟨a, b, hunit, hqk⟩, _⟩ := hc_blk k
      have hneg_blk : ((σ_T zNeg1 : D.ι_pl → Circle) (D.i_of_blk k)) = zNeg1 := by
        rw [hσ_coord zNeg1 (D.i_of_blk k)]
        apply Subtype.ext
        change ((-1 : ℂ) ^ (sgn * D.e_hodge (D.i_of_blk k))) = (-1 : ℂ)
        rcases D.he_hodge D.i₀ with h | h <;> rcases D.he_hodge (D.i_of_blk k) with h' | h' <;>
          simp [sgn, h, h']
      have htn1_k : (D.coord_U ⟨(t_neg1 : D.K_grp), D.hTU t_neg1.2⟩).blk k = qCircleHom zNeg1 := by
        apply Units.ext; rw [D.hcoord_T_blk t_neg1 k, ht_neg1_eT, hneg_blk, qCircleHom_val]
      rw [map_mul, BlockPermGrp.mul_blk, hc_fin_inv, hpair_k, htn1_k]
      exact jS1_sq_eq_qCircle_neg_one ((D.coord_U D.c_U).blk k) a b hunit hqk
    · rw [map_mul, BlockPermGrp.mul_fin, D.hcoord_c_fin, D.hcoord_T_fin t_neg1]
  have hc2_label : (D.coord_U (D.c_U * D.c_U)).fin = 1 := by
    rw [map_mul, BlockPermGrp.mul_fin, D.hcoord_c_fin]
  have hc2_J : D.c_U * D.c_U ∈ D.J_full := by
    change (D.coord_U (D.c_U * D.c_U)).fin ∈ D.Gal_NB
    rw [hc2_label]; exact D.Gal_NB.one_mem
  have hc2_π : D.π_full ⟨D.c_U * D.c_U, hc2_J⟩ = 1 := by
    change D.π_gal ⟨(D.coord_U (D.c_U * D.c_U)).fin, hc2_J⟩ = 1
    have h1 : (⟨(D.coord_U (D.c_U * D.c_U)).fin, hc2_J⟩ : D.Gal_NB) = 1 := Subtype.ext hc2_label
    rw [h1, map_one]
  have hc2_γ : (D.γ_full ⟨D.c_U * D.c_U, hc2_J⟩ : ℂ) = -1 := by
    change (((D.hJ_full_ordered (D.c_U * D.c_U) hc2_J).2.2 D.k₀).choose : ℂ) = -1
    have hspec := ((D.hJ_full_ordered (D.c_U * D.c_U) hc2_J).2.2 D.k₀).choose_spec
    obtain ⟨hpair_k0, _, _, hsq_k0⟩ := hc_blk D.k₀
    have hblk_neg1 : (((D.coord_U (D.c_U * D.c_U)).blk D.k₀ : (Quaternion ℝ)ˣ) : Quaternion ℝ) = -1 := by
      rw [map_mul, BlockPermGrp.mul_blk, hc_fin_inv, hpair_k0, Units.val_mul]
      exact hsq_k0
    have hq_eq : (-1 : Quaternion ℝ) =
        ⟨(((D.hJ_full_ordered (D.c_U * D.c_U) hc2_J).2.2 D.k₀).choose : ℂ).re,
         (((D.hJ_full_ordered (D.c_U * D.c_U) hc2_J).2.2 D.k₀).choose : ℂ).im, 0, 0⟩ :=
      hblk_neg1.symm.trans hspec
    apply Complex.ext
    · simpa using (congrArg QuaternionAlgebra.re hq_eq).symm
    · simpa using (congrArg QuaternionAlgebra.imI hq_eq).symm
  have hno_real : IsEmpty (D.B_field →+* ℝ) := ⟨fun oR => by
    let oC : D.B_field →+* ℂ := Complex.ofRealHom.comp oR
    have hfix : (starRingEnd ℂ).comp oC = oC := by ext x; simp [oC]
    exact D.hhodge oC (congrArg D.hodgeType hfix)⟩
  have hpair : ∀ o : D.B_field →+* ℂ, (starRingEnd ℂ).comp o ≠ o ∧
      (starRingEnd ℂ).comp ((starRingEnd ℂ).comp o) = o := fun o =>
    ⟨fun h => D.hhodge o (congrArg D.hodgeType h), by ext x; simp⟩
  refine ⟨⟨σ_T, t_T, t_neg1, hcont, hsec, ?_, ?_, ht_sq, hconj_all, hc2, ⟨hc2_J, hc2_π, hc2_γ⟩⟩,
    hno_real, hpair, ⟨s_int, s, fun _ => rfl, hE_s, fun m x => map_mul D.conjM m x, D.hconjM_inv, ?_⟩, hc_blk⟩
  · rw [ht_T_eT]; exact hsec zI
  · rw [ht_neg1_eT]; exact hsec zNeg1
  · intro x y
    dsimp only [E_alt_conj, E_alt]
    have hflip : Algebra.trace ℚ D.M_cm (D.δ_cm * D.conjM x * D.conjM (D.conjM y)) =
        -Algebra.trace ℚ D.M_cm (D.δ_cm * x * D.conjM y) := htrace.2.2 x y
    change -Algebra.trace ℚ D.M_cm (D.δ_cm * D.conjM x * D.conjM (D.conjM y)) =
      Algebra.trace ℚ D.M_cm (D.δ_cm * x * D.conjM y)
    rw [hflip, neg_neg]

/-- **Justified Finite Reduction from Non-Finite `J_full = 𝒦_{[B]}` (`step4eA_finite_subgroup_reduction`):**
From the actual non-finite `J_full ≤ U_grp` (containing `T_grp` and the connected circle `S¹`),
forms `U_0 = ⟨c_U, J_full⟩`, proves `K_λ = ker(λ : T_grp → S¹)` is normal in `U_0`, passes to
`Q_0 = U_0 ⧸ K_λ` where `T_0 ≃* Circle` is divisible and `F = Q_0 ⧸ T_0` is finite, kills the
`m`-th power of the 2-cocycle `α : F × F → T_0` via the explicit transfer coboundary
`d(x)^m = (∏_{z ∈ F} α(x, z))⁻¹`, and constructs PROVABLY FINITE `U_fin ≤ Q_0`, normal
`T_fin ◁ U_fin`, and `J_fin ≤ U_fin` with surjective `π_fin : J_fin →* H`, `γ_fin : J_fin →* ℂˣ`,
and exact quaternion/dicyclic lift relations! -/
theorem step4eA_finite_subgroup_reduction
    {H : Type} [Group H] (D : OutsideSec4LiftData (H := H)) :
    ∃ (U_fin : Type) (_ : Group U_fin) (_ : Fintype U_fin)
      (T_fin : Subgroup U_fin) (_ : T_fin.Normal) (lam_fin : T_fin →* ℂˣ)
      (t_T t_neg1 : T_fin) (c_fin : U_fin)
      (J_fin : Subgroup U_fin) (_ : Fintype J_fin)
      (π_fin : J_fin →* H) (γ_fin : J_fin →* ℂˣ) (t_i_fin : J_fin),
      Function.Surjective π_fin ∧
      (lam_fin t_T : ℂ) = Complex.I ∧
      (lam_fin t_neg1 : ℂ) = -1 ∧
      t_T * t_T = t_neg1 ∧
      c_fin * (t_T : U_fin) * c_fin⁻¹ = ((t_T⁻¹ : T_fin) : U_fin) ∧
      c_fin * c_fin = (t_neg1 : U_fin) ∧
      (t_i_fin : U_fin) = (t_T : U_fin) ∧
      π_fin t_i_fin = 1 ∧
      (γ_fin t_i_fin : ℂ) = Complex.I ∧
      (∀ t : T_fin, (t : U_fin) ∈ J_fin) ∧
      (∀ (t : T_fin) (ht : (t : U_fin) ∈ J_fin), π_fin ⟨(t : U_fin), ht⟩ = 1) ∧
      (∀ (t : T_fin) (ht : (t : U_fin) ∈ J_fin), γ_fin ⟨(t : U_fin), ht⟩ = lam_fin t) ∧
      (∀ k : J_fin, k * t_i_fin = t_i_fin * k) := by
  let _ := D.instGroupK
  let _ := D.instFinPl
  let _ := D.instGroupGfin
  let _ := D.instFinGfin
  let _ := D.instFinBlk
  let _ := D.instFinKN
  obtain ⟨⟨σ_T, t_T_T, t_neg1_T, _, hsec, ht_I, ht_neg1, ht_sq_T, hconj_all, hc2_U, _⟩,
    _, _, _, _⟩ := step4eA_circle_section_and_lift D
  -- Step 1: Form `U_0 = ⟨c_U, J_full⟩ ≤ U_grp`, `T_U0 ≤ U_0`, and `K_λ = ker(λ : T_U0 → Circle)`
  let U_0 : Subgroup D.U_grp := Subgroup.closure ({D.c_U} ∪ (D.J_full : Set D.U_grp))
  have hc_U0 : D.c_U ∈ U_0 := Subgroup.subset_closure (Or.inl (Set.mem_singleton _))
  have hJ_U0 : D.J_full ≤ U_0 := fun _ hu => Subgroup.subset_closure (Or.inr hu)
  have hT_in_J : ∀ t : D.T_grp, (⟨(t : D.K_grp), D.hTU t.2⟩ : D.U_grp) ∈ D.J_full := fun t => by
    change (D.coord_U ⟨(t : D.K_grp), D.hTU t.2⟩).fin ∈ D.Gal_NB
    rw [D.hcoord_T_fin t]; exact D.Gal_NB.one_mem
  have hT_U0 : ∀ t : D.T_grp, (⟨(t : D.K_grp), D.hTU t.2⟩ : D.U_grp) ∈ U_0 :=
    fun t => hJ_U0 (hT_in_J t)
  let T_U0 : Subgroup U_0 :=
    { carrier := {u : U_0 | (u.1 : D.K_grp) ∈ D.T_grp}
      one_mem' := D.T_grp.one_mem
      mul_mem' := fun ha hb => D.T_grp.mul_mem ha hb
      inv_mem' := fun ha => D.T_grp.inv_mem ha }
  have hT_U0_norm : T_U0.Normal := ⟨fun t ht g => D.hT_norm_U g.1 ⟨(t.1 : D.K_grp), ht⟩⟩
  let lam_U0 : T_U0 →* Circle :=
    { toFun := fun t => (D.eT ⟨(t.1.1 : D.K_grp), t.2⟩ : D.ι_pl → Circle) D.i₀
      map_one' := by
        have h1 : (⟨((1 : T_U0).1.1 : D.K_grp), (1 : T_U0).2⟩ : D.T_grp) = 1 := rfl
        change (D.eT ⟨((1 : T_U0).1.1 : D.K_grp), (1 : T_U0).2⟩ : D.ι_pl → Circle) D.i₀ = 1
        rw [h1, map_one]; rfl
      map_mul' := fun a b => by
        have hm : (⟨((a * b).1.1 : D.K_grp), (a * b).2⟩ : D.T_grp) =
            ⟨(a.1.1 : D.K_grp), a.2⟩ * ⟨(b.1.1 : D.K_grp), b.2⟩ := rfl
        change (D.eT ⟨((a * b).1.1 : D.K_grp), (a * b).2⟩ : D.ι_pl → Circle) D.i₀ = _
        rw [hm, map_mul]; rfl }
  have hJ_act_lam : ∀ (x : D.U_grp) (hxJ : x ∈ D.J_full) (t : T_U0),
      let ux : U_0 := ⟨x, hJ_U0 hxJ⟩
      lam_U0 ⟨ux * t * ux⁻¹, hT_U0_norm.conj_mem t.1 t.2 ux⟩ = lam_U0 t := by
    intro x hxJ t ux
    let t' : D.T_grp := ⟨(t.1.1 : D.K_grp), t.2⟩
    let t_conj : D.T_grp := ⟨((ux * t * ux⁻¹ : U_0).1 : D.K_grp),
      hT_U0_norm.conj_mem t.1 t.2 ux⟩
    obtain ⟨hfix_k0, _, hblk_circ⟩ := D.hJ_full_ordered x hxJ
    obtain ⟨z_x, hz_x⟩ := hblk_circ D.k₀
    have hfix_inv : D.perm_blk (D.coord_U x).fin⁻¹ D.k₀ = D.k₀ := by
      rw [map_inv]
      exact (Equiv.Perm.inv_def _ ▸ Equiv.symm_apply_eq (D.perm_blk (D.coord_U x).fin)).mpr hfix_k0.symm
    have hqx : (D.coord_U x).blk D.k₀ = qCircleHom z_x := by
      apply Units.ext; rw [hz_x, qCircleHom_val]
    have hqt : (D.coord_U ⟨(t' : D.K_grp), D.hTU t'.2⟩).blk D.k₀ =
        qCircleHom ((D.eT t' : D.ι_pl → Circle) D.i₀) := by
      apply Units.ext; rw [D.hcoord_T_blk t' D.k₀, D.hk₀, qCircleHom_val]
    have hqconj : (D.coord_U ⟨(t_conj : D.K_grp), D.hTU t_conj.2⟩).blk D.k₀ =
        qCircleHom ((D.eT t_conj : D.ι_pl → Circle) D.i₀) := by
      apply Units.ext; rw [D.hcoord_T_blk t_conj D.k₀, D.hk₀, qCircleHom_val]
    have hU_eq : (⟨(t_conj : D.K_grp), D.hTU t_conj.2⟩ : D.U_grp) =
        x * ⟨(t' : D.K_grp), D.hTU t'.2⟩ * x⁻¹ := Subtype.ext rfl
    rw [hU_eq, map_mul, map_mul, map_inv, BlockPermGrp.mul_blk, BlockPermGrp.mul_blk,
      BlockPermGrp.inv_blk, BlockPermGrp.mul_fin, D.hcoord_T_fin t', mul_one,
      hfix_inv, hfix_k0, hqx, hqt, ← map_inv, ← map_mul, ← map_mul,
      mul_comm z_x, mul_assoc, mul_inv_cancel, mul_one] at hqconj
    exact qCircleHom_injective hqconj.symm
  -- Prove every `u ∈ U_0` acts on `lam_U0` by either `id` or `inv`!
  have hU0_act_lam : ∀ u : U_0,
      (∀ t : T_U0, lam_U0 ⟨u * t * u⁻¹, hT_U0_norm.conj_mem t.1 t.2 u⟩ = lam_U0 t) ∨
      (∀ t : T_U0, lam_U0 ⟨u * t * u⁻¹, hT_U0_norm.conj_mem t.1 t.2 u⟩ = (lam_U0 t)⁻¹) := by
    intro u
    have hind : ∀ g (hg : g ∈ U_0),
        (∀ t : T_U0, lam_U0 ⟨(⟨g, hg⟩ : U_0) * t * (⟨g, hg⟩ : U_0)⁻¹, hT_U0_norm.conj_mem t.1 t.2 ⟨g, hg⟩⟩ = lam_U0 t) ∨
        (∀ t : T_U0, lam_U0 ⟨(⟨g, hg⟩ : U_0) * t * (⟨g, hg⟩ : U_0)⁻¹, hT_U0_norm.conj_mem t.1 t.2 ⟨g, hg⟩⟩ = (lam_U0 t)⁻¹) := by
      intro g hg
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
      · intro x hx
        rcases hx with rfl | hxJ
        · right
          intro t
          let uc : U_0 := ⟨D.c_U, hc_U0⟩
          let t' : D.T_grp := ⟨(t.1.1 : D.K_grp), t.2⟩
          have hconj_t : D.c_U * t.1.1 * D.c_U⁻¹ = ⟨((t'⁻¹ : D.T_grp) : D.K_grp), D.hTU t'⁻¹.2⟩ :=
            hconj_all t'
          have hsub : (⟨((uc * t * uc⁻¹ : U_0).1 : D.K_grp),
              hT_U0_norm.conj_mem t.1 t.2 uc⟩ : D.T_grp) = t'⁻¹ :=
            Subtype.ext (congrArg (fun x : D.U_grp => (x : D.K_grp)) hconj_t)
          change (D.eT ⟨((uc * t * uc⁻¹ : U_0).1 : D.K_grp), hT_U0_norm.conj_mem t.1 t.2 uc⟩ : D.ι_pl → Circle) D.i₀ = _
          rw [hsub, map_inv]; rfl
        · left; exact hJ_act_lam x hxJ
      · left; intro t; congr 1; apply Subtype.ext; apply Subtype.ext
        change (1 : D.U_grp) * t.1.1 * (1 : D.U_grp)⁻¹ = t.1.1; group
      · intro x y hx hy ihx ihy
        let ux : U_0 := ⟨x, hx⟩
        let uy : U_0 := ⟨y, hy⟩
        let uxy : U_0 := ⟨x * y, U_0.mul_mem hx hy⟩
        have hcomp : ∀ t : T_U0,
            (⟨uxy * t * uxy⁻¹, hT_U0_norm.conj_mem t.1 t.2 uxy⟩ : T_U0) =
            ⟨ux * (⟨uy * t * uy⁻¹, hT_U0_norm.conj_mem t.1 t.2 uy⟩ : T_U0) * ux⁻¹,
              hT_U0_norm.conj_mem (uy * t.1 * uy⁻¹) (hT_U0_norm.conj_mem t.1 t.2 uy) ux⟩ := fun t => by
          apply Subtype.ext; apply Subtype.ext
          change (x * y) * t.1.1 * (x * y)⁻¹ = x * (y * t.1.1 * y⁻¹) * x⁻¹; group
        rcases ihx with hxl | hxr <;> rcases ihy with hyl | hyr
        · left; intro t; rw [hcomp t, hxl, hyl]
        · right; intro t; rw [hcomp t, hxl, hyr]
        · right; intro t; rw [hcomp t, hxr, hyl]
        · left; intro t; rw [hcomp t, hxr, hyr, inv_inv]
      · intro x hx ihx
        let ux : U_0 := ⟨x, hx⟩
        let uxi : U_0 := ⟨x⁻¹, U_0.inv_mem hx⟩
        have hback : ∀ t : T_U0,
            (⟨ux * (⟨uxi * t * uxi⁻¹, hT_U0_norm.conj_mem t.1 t.2 uxi⟩ : T_U0) * ux⁻¹,
              hT_U0_norm.conj_mem (uxi * t.1 * uxi⁻¹) (hT_U0_norm.conj_mem t.1 t.2 uxi) ux⟩ : T_U0) = t := fun t => by
          apply Subtype.ext; apply Subtype.ext
          change x * (x⁻¹ * t.1.1 * x⁻¹⁻¹) * x⁻¹ = t.1.1; group
        rcases ihx with hxl | hxr
        · left; intro t
          have h1 := hxl ⟨uxi * t * uxi⁻¹, hT_U0_norm.conj_mem t.1 t.2 uxi⟩
          rw [hback t] at h1; exact h1.symm
        · right; intro t
          have h1 := hxr ⟨uxi * t * uxi⁻¹, hT_U0_norm.conj_mem t.1 t.2 uxi⟩
          rw [hback t] at h1; exact (inv_eq_iff_eq_inv.mpr h1).symm
    exact hind u.1 u.2
  -- Step 2: Normal subgroup `K_lam = ker(lam_U0) ◁ U_0`, quotient `Q_0 = U_0 ⧸ K_lam`, divisible `T_0 ≃* Circle`
  let K_lam : Subgroup U_0 := lam_U0.ker.map T_U0.subtype
  have hK_lam_norm : K_lam.Normal := by
    refine ⟨fun n hn g => ?_⟩
    rcases hn with ⟨t, ht_ker, rfl⟩
    refine ⟨⟨g * t.1 * g⁻¹, hT_U0_norm.conj_mem t.1 t.2 g⟩, ?_, rfl⟩
    change lam_U0 ⟨g * t.1 * g⁻¹, hT_U0_norm.conj_mem t.1 t.2 g⟩ = 1
    rcases hU0_act_lam g with hl | hr
    · rw [hl t]; exact ht_ker
    · rw [hr t, ht_ker, inv_one]
  let Q_0 := U_0 ⧸ K_lam
  let q0 : U_0 →* Q_0 := QuotientGroup.mk' K_lam
  have hq0_eq1 : ∀ u : U_0, q0 u = 1 ↔ u ∈ K_lam := fun u => by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  let T_0 : Subgroup Q_0 := T_U0.map q0
  have hT_0_norm : T_0.Normal := ⟨fun n hn g => by
    rcases hn with ⟨u, huT, rfl⟩
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective K_lam g
    exact ⟨v * u * v⁻¹, hT_U0_norm.conj_mem u huT v, by rw [map_mul, map_mul, map_inv]⟩⟩
  -- `lam_0_hom : T_0 ≃* Circle`
  have hker_T : ∀ t : T_U0, t.1 ∈ K_lam ↔ lam_U0 t = 1 := fun t => by
    constructor
    · rintro ⟨s, hs, hst⟩
      have : s = t := Subtype.ext hst
      rwa [← this]
    · intro ht; exact ⟨t, ht, rfl⟩
  let lam_0_hom : T_0 →* Circle :=
    { toFun := fun x => lam_U0 ⟨x.2.choose, x.2.choose_spec.1⟩
      map_one' := by
        have hspec : q0 (1 : T_0).2.choose = 1 := (1 : T_0).2.choose_spec.2
        have hmem : (1 : T_0).2.choose ∈ K_lam := (hq0_eq1 _).mp hspec
        exact (hker_T ⟨(1 : T_0).2.choose, (1 : T_0).2.choose_spec.1⟩).mp hmem
      map_mul' := fun a b => by
        let ua : T_U0 := ⟨a.2.choose, a.2.choose_spec.1⟩
        let ub : T_U0 := ⟨b.2.choose, b.2.choose_spec.1⟩
        let uab : T_U0 := ⟨(a * b).2.choose, (a * b).2.choose_spec.1⟩
        have hq : q0 (uab.1 * (ua.1 * ub.1)⁻¹) = 1 := by
          rw [map_mul, map_inv, map_mul, a.2.choose_spec.2, b.2.choose_spec.2,
            (a * b).2.choose_spec.2, Subgroup.coe_mul, mul_inv_cancel]
        have h1 := (hker_T (uab * (ua * ub)⁻¹)).mp ((hq0_eq1 _).mp hq)
        rw [map_mul, map_inv, map_mul, mul_inv_eq_one] at h1
        exact h1 }
  have hlam_0_apply : ∀ t : T_U0, lam_0_hom ⟨q0 t.1, ⟨t.1, t.2, rfl⟩⟩ = lam_U0 t := fun t => by
    let x : T_0 := ⟨q0 t.1, ⟨t.1, t.2, rfl⟩⟩
    let ux : T_U0 := ⟨x.2.choose, x.2.choose_spec.1⟩
    change lam_U0 ux = lam_U0 t
    have hq : q0 (ux.1 * t.1⁻¹) = 1 := by
      rw [map_mul, map_inv, x.2.choose_spec.2, mul_inv_cancel]
    have h1 := (hker_T (ux * t⁻¹)).mp ((hq0_eq1 _).mp hq)
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  have hlam_0_inj : Function.Injective lam_0_hom := by
    intro a b h
    let ua : T_U0 := ⟨a.2.choose, a.2.choose_spec.1⟩
    let ub : T_U0 := ⟨b.2.choose, b.2.choose_spec.1⟩
    have h1 : lam_U0 (ua * ub⁻¹) = 1 := by
      rw [map_mul, map_inv, mul_inv_eq_one]; exact h
    have hmem : ua.1 * ub.1⁻¹ ∈ K_lam := (hker_T (ua * ub⁻¹)).mpr h1
    have hq : q0 (ua.1 * ub.1⁻¹) = 1 := (hq0_eq1 _).mpr hmem
    rw [map_mul, map_inv, a.2.choose_spec.2, b.2.choose_spec.2, mul_inv_eq_one] at hq
    exact Subtype.ext hq
  have hlam_0_surj : Function.Surjective lam_0_hom := by
    intro z
    let t_z : D.T_grp := D.eT.symm (σ_T z)
    let u_z : T_U0 := ⟨⟨⟨(t_z : D.K_grp), D.hTU t_z.2⟩, hT_U0 t_z⟩, t_z.2⟩
    refine ⟨⟨q0 u_z.1, ⟨u_z.1, u_z.2, rfl⟩⟩, ?_⟩
    rw [hlam_0_apply u_z]
    change (D.eT t_z : D.ι_pl → Circle) D.i₀ = z
    rw [D.eT.apply_symm_apply]
    exact Subtype.ext (hsec z)
  let eT0 : T_0 ≃* Circle := MulEquiv.ofBijective lam_0_hom ⟨hlam_0_inj, hlam_0_surj⟩
  have hT0_comm : ∀ a b : T_0, a * b = b * a := fun a b =>
    eT0.injective (by rw [map_mul, map_mul, mul_comm])
  have hT0_div : ∀ (n : ℕ), 0 < n → ∀ a : T_0, ∃ b : T_0, b ^ n = a := fun n hn a => by
    obtain ⟨w, hw⟩ := circle_divisible n hn (eT0 a)
    exact ⟨eT0.symm w, eT0.injective (by rw [map_pow, eT0.apply_symm_apply, hw])⟩
  -- Step 3: Prove `F := Q_0 ⧸ T_0` is FINITE!
  let F := Q_0 ⧸ T_0
  let qF : Q_0 →* F := QuotientGroup.mk' T_0
  have hqF_eq1 : ∀ x : Q_0, qF x = 1 ↔ x ∈ T_0 := fun x => by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  let fin_U0 : U_0 →* D.G_fin :=
    { toFun := fun u => (D.coord_U u.1).fin
      map_one' := by simp [map_one]
      map_mul' := fun a b => by simp [map_mul] }
  let fin_Q0 : Q_0 →* D.G_fin :=
    QuotientGroup.lift K_lam fin_U0 fun u hu => by
      rcases hu with ⟨t, _, rfl⟩
      exact D.hcoord_T_fin ⟨(t.1.1 : D.K_grp), t.2⟩
  let fin_F : F →* D.G_fin :=
    QuotientGroup.lift T_0 fin_Q0 fun x hx => by
      rcases hx with ⟨u, huT, rfl⟩
      exact D.hcoord_T_fin ⟨(u.1 : D.K_grp), huT⟩
  have hfinF_ker_fin : Finite fin_F.ker := by
    let toKN : fin_F.ker → (D.K_N ⧸ D.T_grp.subgroupOf D.K_N) := fun x =>
      let q_rep : Q_0 := Quotient.out x.1
      let u_rep : U_0 := Quotient.out q_rep
      have hfin1 : (D.coord_U u_rep.1).fin = 1 := by
        have hx1 : fin_F x.1 = 1 := x.2
        have hq1 : fin_Q0 q_rep = 1 := by
          have : qF q_rep = x.1 := Quotient.out_eq x.1
          rwa [← this] at hx1
        have hu1 : fin_U0 u_rep = 1 := by
          have : q0 u_rep = q_rep := Quotient.out_eq q_rep
          rwa [← this] at hq1
        exact hu1
      QuotientGroup.mk ⟨(u_rep.1 : D.K_grp), D.hKN_ker u_rep.1 hfin1⟩
    have htoKN_inj : Function.Injective toKN := by
      intro x y hxy
      dsimp only [toKN] at hxy
      have hmemT : (((Quotient.out (Quotient.out x.1 : Q_0) : U_0).1 : D.K_grp)⁻¹ *
          ((Quotient.out (Quotient.out y.1 : Q_0) : U_0).1 : D.K_grp)) ∈ D.T_grp := by
        have hrel := QuotientGroup.eq.mp hxy
        exact hrel
      have hmemTU0 : (Quotient.out (Quotient.out x.1 : Q_0) : U_0)⁻¹ *
          (Quotient.out (Quotient.out y.1 : Q_0) : U_0) ∈ T_U0 := hmemT
      have hmemT0 : (Quotient.out x.1 : Q_0)⁻¹ * (Quotient.out y.1 : Q_0) ∈ T_0 := by
        refine ⟨(Quotient.out (Quotient.out x.1 : Q_0) : U_0)⁻¹ *
          (Quotient.out (Quotient.out y.1 : Q_0) : U_0), hmemTU0, ?_⟩
        rw [map_mul, map_inv]
        have hx0 : q0 (Quotient.out (Quotient.out x.1 : Q_0) : U_0) = Quotient.out x.1 :=
          Quotient.out_eq (Quotient.out x.1 : Q_0)
        have hy0 : q0 (Quotient.out (Quotient.out y.1 : Q_0) : U_0) = Quotient.out y.1 :=
          Quotient.out_eq (Quotient.out y.1 : Q_0)
        rw [hx0, hy0]
      have hFeq : qF (Quotient.out x.1 : Q_0) = qF (Quotient.out y.1 : Q_0) :=
        QuotientGroup.eq.mpr hmemT0
      have hqx : qF (Quotient.out x.1 : Q_0) = x.1 := Quotient.out_eq x.1
      have hqy : qF (Quotient.out y.1 : Q_0) = y.1 := Quotient.out_eq y.1
      rw [hqx, hqy] at hFeq
      exact Subtype.ext hFeq
    exact Finite.of_injective toKN htoKN_inj
  have hF_fin : Finite F := by
    let s_ran : fin_F.range → F := fun r => r.2.choose
    let embF : F → fin_F.ker × D.G_fin := fun x =>
      let y : F := s_ran ⟨fin_F x, x, rfl⟩
      (⟨x * y⁻¹, by
        change fin_F (x * y⁻¹) = 1
        rw [map_mul, map_inv, (⟨fin_F x, x, rfl⟩ : fin_F.range).2.choose_spec, mul_inv_cancel]⟩,
       fin_F x)
    have hembF_inj : Function.Injective embF := by
      intro x₁ x₂ h
      have h2 : fin_F x₁ = fin_F x₂ := congrArg Prod.snd h
      have h1 : x₁ * (s_ran ⟨fin_F x₁, x₁, rfl⟩)⁻¹ = x₂ * (s_ran ⟨fin_F x₂, x₂, rfl⟩)⁻¹ :=
        congrArg (fun p => p.1.1) h
      have hsub : (⟨fin_F x₁, x₁, rfl⟩ : fin_F.range) = ⟨fin_F x₂, x₂, rfl⟩ := Subtype.ext h2
      rw [hsub] at h1
      exact mul_right_cancel h1
    exact Finite.of_injective embF hembF_inj
  let _ : Fintype F := Fintype.ofFinite F
  -- Step 4: 2-cocycle transfer coboundary in `Q_0` killing `α(x, y)^m`!
  let c_0 : Q_0 := q0 ⟨D.c_U, hc_U0⟩
  let t_T_0 : T_0 := ⟨q0 ⟨⟨(t_T_T : D.K_grp), D.hTU t_T_T.2⟩, hT_U0 t_T_T⟩,
    ⟨⟨⟨(t_T_T : D.K_grp), D.hTU t_T_T.2⟩, hT_U0 t_T_T⟩, t_T_T.2, rfl⟩⟩
  let t_neg1_0 : T_0 := ⟨q0 ⟨⟨(t_neg1_T : D.K_grp), D.hTU t_neg1_T.2⟩, hT_U0 t_neg1_T⟩,
    ⟨⟨⟨(t_neg1_T : D.K_grp), D.hTU t_neg1_T.2⟩, hT_U0 t_neg1_T⟩, t_neg1_T.2, rfl⟩⟩
  have ht_T_0_e : (eT0 t_T_0 : ℂ) = Complex.I := by
    change (lam_0_hom t_T_0 : ℂ) = Complex.I
    rw [hlam_0_apply ⟨⟨⟨(t_T_T : D.K_grp), D.hTU t_T_T.2⟩, hT_U0 t_T_T⟩, t_T_T.2⟩]
    exact ht_I
  have ht_neg1_0_e : (eT0 t_neg1_0 : ℂ) = -1 := by
    change (lam_0_hom t_neg1_0 : ℂ) = -1
    rw [hlam_0_apply ⟨⟨⟨(t_neg1_T : D.K_grp), D.hTU t_neg1_T.2⟩, hT_U0 t_neg1_T⟩, t_neg1_T.2⟩]
    exact ht_neg1
  have ht_sq_0 : t_T_0 * t_T_0 = t_neg1_0 := by
    apply Subtype.ext
    change q0 _ * q0 _ = q0 _
    rw [← map_mul]; congr 1; apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun x : D.T_grp => (x : D.K_grp)) ht_sq_T
  have hc0_conj : ∀ t : T_0, c_0 * (t : Q_0) * c_0⁻¹ = ((t⁻¹ : T_0) : Q_0) := by
    intro t
    rcases t.2 with ⟨u, huT, huq⟩
    have hsub : (t : Q_0) = q0 u := huq.symm
    change c_0 * (t : Q_0) * c_0⁻¹ = (t : Q_0)⁻¹
    rw [hsub]
    change q0 ⟨D.c_U, hc_U0⟩ * q0 u * (q0 ⟨D.c_U, hc_U0⟩)⁻¹ = (q0 u)⁻¹
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul]
    congr 1; apply Subtype.ext
    exact hconj_all ⟨(u.1 : D.K_grp), huT⟩
  have hc0_sq : c_0 * c_0 = (t_neg1_0 : Q_0) := by
    change q0 ⟨D.c_U, hc_U0⟩ * q0 ⟨D.c_U, hc_U0⟩ = q0 _
    rw [← map_mul]; congr 1; apply Subtype.ext; exact hc2_U
  -- Section `s : F → Q_0` pinning `s (qF c_0) = c_0`
  let s : F → Q_0 := fun x => if x = qF c_0 then c_0 else Quotient.out x
  have hs_sec : ∀ x : F, qF (s x) = x := fun x => by
    dsimp only [s]; split_ifs with h
    · exact h.symm
    · exact Quotient.out_eq x
  have hs_c : s (qF c_0) = c_0 := by simp [s]
  let α : F → F → T_0 := fun x y =>
    ⟨s x * s y * (s (x * y))⁻¹, (hqF_eq1 _).mp (by
      rw [map_mul, map_mul, map_inv, hs_sec, hs_sec, hs_sec, mul_inv_cancel])⟩
  let conjT : Q_0 → (T_0 →* T_0) := fun g =>
    { toFun := fun a => ⟨g * a.1 * g⁻¹, hT_0_norm.conj_mem a.1 a.2 g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by
        change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
  have hcocycle : ∀ x y z : F,
      α x y * α (x * y) z = conjT (s x) (α y z) * α x (y * z) := fun x y z => by
    apply Subtype.ext
    change (s x * s y * (s (x * y))⁻¹) * (s (x * y) * s z * (s ((x * y) * z))⁻¹) =
      (s x * (s y * s z * (s (y * z))⁻¹) * (s x)⁻¹) * (s x * s (y * z) * (s (x * (y * z)))⁻¹)
    rw [mul_assoc x y z]; group
  let _ : CommGroup T_0 := { (inferInstance : Group T_0) with mul_comm := hT0_comm }
  let m : ℕ := Fintype.card F
  have hm_pos : 0 < m := Fintype.card_pos
  let b_coc : F → T_0 := fun x => ∏ z : F, α x z
  have hα_pow : ∀ x y : F, α x y ^ m = b_coc x * conjT (s x) (b_coc y) * (b_coc (x * y))⁻¹ := by
    intro x y
    have hprod := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun z _ => hcocycle x y z)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← map_prod] at hprod
    have hreidx : ∏ z : F, α x (y * z) = b_coc x :=
      Fintype.prod_equiv (Equiv.mulLeft y) _ _ fun _ => rfl
    rw [hreidx] at hprod
    change α x y ^ m * b_coc (x * y) = conjT (s x) (b_coc y) * b_coc x at hprod
    calc α x y ^ m = (α x y ^ m * b_coc (x * y)) * (b_coc (x * y))⁻¹ := by group
      _ = (conjT (s x) (b_coc y) * b_coc x) * (b_coc (x * y))⁻¹ := by rw [hprod]
      _ = b_coc x * conjT (s x) (b_coc y) * (b_coc (x * y))⁻¹ := by rw [mul_comm (conjT (s x) (b_coc y))]
  let d_adj : F → T_0 := fun x => (hT0_div m hm_pos (b_coc x)⁻¹).choose
  have hd_pow : ∀ x : F, (d_adj x) ^ m = (b_coc x)⁻¹ := fun x =>
    (hT0_div m hm_pos (b_coc x)⁻¹).choose_spec
  let s' : F → Q_0 := fun x => (d_adj x : Q_0) * s x
  have hs'_sec : ∀ x : F, qF (s' x) = x := fun x => by
    dsimp only [s']
    rw [map_mul, (hqF_eq1 _).mpr (d_adj x).2, one_mul, hs_sec]
  let α' : F → F → T_0 := fun x y =>
    ⟨s' x * s' y * (s' (x * y))⁻¹, (hqF_eq1 _).mp (by
      rw [map_mul, map_mul, map_inv, hs'_sec, hs'_sec, hs'_sec, mul_inv_cancel])⟩
  have hα'_eq : ∀ x y : F, α' x y = d_adj x * conjT (s x) (d_adj y) * α x y * (d_adj (x * y))⁻¹ := by
    intro x y
    apply Subtype.ext
    change ((d_adj x : Q_0) * s x) * ((d_adj y : Q_0) * s y) * ((d_adj (x * y) : Q_0) * s (x * y))⁻¹ =
      (d_adj x : Q_0) * (s x * (d_adj y : Q_0) * (s x)⁻¹) * (s x * s y * (s (x * y))⁻¹) * (d_adj (x * y) : Q_0)⁻¹
    group
  have hα'_tors : ∀ x y : F, α' x y ^ m = 1 := fun x y => by
    rw [hα'_eq, mul_pow, mul_pow, mul_pow, inv_pow, ← map_pow, hd_pow, hd_pow, hd_pow,
      map_inv, inv_inv, hα_pow]
    calc (b_coc x)⁻¹ * (conjT (s x) (b_coc y))⁻¹ *
          (b_coc x * conjT (s x) (b_coc y) * (b_coc (x * y))⁻¹) * b_coc (x * y)
        = ((b_coc x)⁻¹ * b_coc x) * ((conjT (s x) (b_coc y))⁻¹ * conjT (s x) (b_coc y)) *
          ((b_coc (x * y))⁻¹ * b_coc (x * y)) := by
            rw [mul_comm (b_coc x) (conjT (s x) (b_coc y))]; group
      _ = 1 := by simp
  -- Step 5: Construct provably finite `U_fin ≤ Q_0`, normal `T_fin ◁ U_fin`, `J_fin ≤ U_fin`!
  let M : ℕ := 4 * m
  have hM_pos : 0 < M := Nat.mul_pos (by norm_num) hm_pos
  have : NeZero M := ⟨hM_pos.ne'⟩
  let μ_M : Subgroup T_0 :=
    { carrier := {a : T_0 | a ^ M = 1}
      one_mem' := one_pow M
      mul_mem' := fun ha hb => by change (_ * _) ^ M = 1; rw [mul_pow, ha, hb, mul_one]
      inv_mem' := fun ha => by change _⁻¹ ^ M = 1; rw [inv_pow, ha, inv_one] }
  have hμ_M_fin : Finite μ_M := by
    let toRoot : μ_M → rootsOfUnity M ℂ := fun a =>
      ⟨Units.mk0 (eT0 a.1 : ℂ) (Circle.coe_ne_zero _), by
        rw [mem_rootsOfUnity]; apply Units.ext
        change ((eT0 a.1 : Circle) : ℂ) ^ M = 1
        have h1 : (eT0 (a.1 ^ M) : ℂ) = 1 := by rw [a.2, map_one]; rfl
        simpa [map_pow, Circle.coe_pow] using h1⟩
    have hinj : Function.Injective toRoot := fun a b h => by
      apply Subtype.ext; apply eT0.injective; apply Subtype.ext
      exact congrArg (fun u : rootsOfUnity M ℂ => ((u : ℂˣ) : ℂ)) h
    exact Finite.of_injective toRoot hinj
  have hμ_M_conj : ∀ (g : Q_0) (a : T_0), a ∈ μ_M → conjT g a ∈ μ_M := fun g a ha => by
    change conjT g a ^ M = 1
    rw [← map_pow, ha, map_one]
  have hα'_in_μM : ∀ x y : F, α' x y ∈ μ_M := fun x y => by
    change α' x y ^ (4 * m) = 1
    rw [mul_comm, pow_mul, hα'_tors, one_pow]
  let U_fin : Subgroup Q_0 :=
    { carrier := {g : Q_0 | ∃ (a : μ_M) (x : F), g = (a.1 : Q_0) * s' x}
      one_mem' := by
        refine ⟨⟨(α' 1 1)⁻¹, μ_M.inv_mem (hα'_in_μM 1 1)⟩, 1, ?_⟩
        change 1 = ((s' 1 * s' 1 * (s' (1 * 1))⁻¹)⁻¹) * s' 1
        rw [one_mul]; group
      mul_mem' := by
        rintro _ _ ⟨a₁, x, rfl⟩ ⟨a₂, y, rfl⟩
        refine ⟨⟨a₁.1 * conjT (s' x) a₂.1 * α' x y,
          μ_M.mul_mem (μ_M.mul_mem a₁.2 (hμ_M_conj (s' x) a₂.1 a₂.2)) (hα'_in_μM x y)⟩, x * y, ?_⟩
        change ((a₁.1 : Q_0) * s' x) * ((a₂.1 : Q_0) * s' y) =
          ((a₁.1 : Q_0) * (s' x * (a₂.1 : Q_0) * (s' x)⁻¹) * (s' x * s' y * (s' (x * y))⁻¹)) * s' (x * y)
        group
      inv_mem' := by
        rintro _ ⟨a, x, rfl⟩
        let c_inv : T_0 := conjT (s' x⁻¹) (a.1 * α' x x⁻¹ * α' 1 1)⁻¹
        have hc_inv_mem : c_inv ∈ μ_M :=
          hμ_M_conj (s' x⁻¹) _ (μ_M.inv_mem (μ_M.mul_mem (μ_M.mul_mem a.2 (hα'_in_μM x x⁻¹)) (hα'_in_μM 1 1)))
        refine ⟨⟨c_inv, hc_inv_mem⟩, x⁻¹, ?_⟩
        have hs1 : (α' 1 1 : Q_0) = s' 1 := by
          change s' 1 * s' 1 * (s' (1 * 1))⁻¹ = s' 1; rw [one_mul]; group
        change ((a.1 : Q_0) * s' x)⁻¹ =
          (s' x⁻¹ * ((a.1 : Q_0) * (s' x * s' x⁻¹ * (s' (x * x⁻¹))⁻¹) * (α' 1 1 : Q_0))⁻¹ * (s' x⁻¹)⁻¹) * s' x⁻¹
        rw [mul_inv_cancel, hs1]; group }
  have hU_fin_finite : Finite U_fin := by
    let f : μ_M × F → Q_0 := fun p => (p.1.1 : Q_0) * s' p.2
    have hsub : (U_fin : Set Q_0) ⊆ Set.range f := by
      rintro g ⟨a, x, rfl⟩; exact ⟨(a, x), rfl⟩
    exact Set.Finite.to_subtype ((Set.finite_range f).subset hsub)
  let _ : Fintype U_fin := Fintype.ofFinite U_fin
  have hμ_M_in_Ufin : ∀ a : T_0, a ∈ μ_M → (a : Q_0) ∈ U_fin := fun a ha => by
    refine ⟨⟨a * (α' 1 1)⁻¹, μ_M.mul_mem ha (μ_M.inv_mem (hα'_in_μM 1 1))⟩, 1, ?_⟩
    have hs1 : (α' 1 1 : Q_0) = s' 1 := by
      change s' 1 * s' 1 * (s' (1 * 1))⁻¹ = s' 1; rw [one_mul]; group
    change (a : Q_0) = ((a : Q_0) * (α' 1 1 : Q_0)⁻¹) * s' 1
    rw [hs1]; group
  let T_fin : Subgroup U_fin := (μ_M.map T_0.subtype).subgroupOf U_fin
  have hT_fin_norm : T_fin.Normal := by
    refine ⟨fun n hn g => ?_⟩
    rcases hn with ⟨a, ha, ha_eq⟩
    have ha_val : (a : Q_0) = n.1 := ha_eq
    refine ⟨conjT g.1 a, hμ_M_conj g.1 a ha, ?_⟩
    change g.1 * (a : Q_0) * g.1⁻¹ = g.1 * n.1 * g.1⁻¹
    rw [ha_val]
  have hTfin_mem_T0 : ∀ t : T_fin, t.1.1 ∈ T_0 := fun t => by
    rcases t.2 with ⟨a, _, ha⟩; have ha' : (a : Q_0) = t.1.1 := ha; rw [← ha']; exact a.2
  let lam_fin : T_fin →* ℂˣ :=
    { toFun := fun t => Units.mk0 (eT0 ⟨t.1.1, hTfin_mem_T0 t⟩ : ℂ) (Circle.coe_ne_zero _)
      map_one' := by apply Units.ext; change (eT0 1 : ℂ) = 1; rw [map_one]; rfl
      map_mul' := fun a b => by
        apply Units.ext
        have hmul : (⟨(a * b).1.1, hTfin_mem_T0 (a * b)⟩ : T_0) =
            ⟨a.1.1, hTfin_mem_T0 a⟩ * ⟨b.1.1, hTfin_mem_T0 b⟩ := rfl
        change (eT0 ⟨(a * b).1.1, hTfin_mem_T0 (a * b)⟩ : ℂ) =
          (eT0 ⟨a.1.1, hTfin_mem_T0 a⟩ : ℂ) * (eT0 ⟨b.1.1, hTfin_mem_T0 b⟩ : ℂ)
        rw [hmul, map_mul]; rfl }
  have ht_T_μM : t_T_0 ∈ μ_M := by
    change t_T_0 ^ (4 * m) = 1
    apply eT0.injective; apply Subtype.ext
    rw [map_pow, map_one, Circle.coe_pow, Circle.coe_one, ht_T_0_e, pow_mul]
    have : (Complex.I : ℂ) ^ 4 = 1 := by norm_num
    rw [this, one_pow]
  have ht_neg1_μM : t_neg1_0 ∈ μ_M := by
    rw [← ht_sq_0]; exact μ_M.mul_mem ht_T_μM ht_T_μM
  let t_T : T_fin := ⟨⟨(t_T_0 : Q_0), hμ_M_in_Ufin t_T_0 ht_T_μM⟩, ⟨t_T_0, ht_T_μM, rfl⟩⟩
  let t_neg1 : T_fin := ⟨⟨(t_neg1_0 : Q_0), hμ_M_in_Ufin t_neg1_0 ht_neg1_μM⟩, ⟨t_neg1_0, ht_neg1_μM, rfl⟩⟩
  let c_fin : U_fin := ⟨s' (qF c_0), ⟨1, qF c_0, (one_mul _).symm⟩⟩
  have hconj_fin : c_fin * (t_T : U_fin) * c_fin⁻¹ = ((t_T⁻¹ : T_fin) : U_fin) := by
    apply Subtype.ext
    change ((d_adj (qF c_0) : Q_0) * s (qF c_0)) * (t_T_0 : Q_0) *
      ((d_adj (qF c_0) : Q_0) * s (qF c_0))⁻¹ = (t_T_0 : Q_0)⁻¹
    rw [hs_c]
    have hcomm : (d_adj (qF c_0) : Q_0) * (t_T_0 : Q_0)⁻¹ * (d_adj (qF c_0) : Q_0)⁻¹ = (t_T_0 : Q_0)⁻¹ := by
      have := hT0_comm (d_adj (qF c_0)) t_T_0⁻¹
      have hsub := congrArg Subtype.val this
      change (d_adj (qF c_0) : Q_0) * (t_T_0 : Q_0)⁻¹ = (t_T_0 : Q_0)⁻¹ * (d_adj (qF c_0) : Q_0) at hsub
      calc (d_adj (qF c_0) : Q_0) * (t_T_0 : Q_0)⁻¹ * (d_adj (qF c_0) : Q_0)⁻¹
          = (t_T_0 : Q_0)⁻¹ * (d_adj (qF c_0) : Q_0) * (d_adj (qF c_0) : Q_0)⁻¹ := by rw [hsub]
        _ = (t_T_0 : Q_0)⁻¹ := by group
    calc ((d_adj (qF c_0) : Q_0) * c_0) * (t_T_0 : Q_0) * ((d_adj (qF c_0) : Q_0) * c_0)⁻¹
        = (d_adj (qF c_0) : Q_0) * (c_0 * (t_T_0 : Q_0) * c_0⁻¹) * (d_adj (qF c_0) : Q_0)⁻¹ := by group
      _ = (d_adj (qF c_0) : Q_0) * (t_T_0 : Q_0)⁻¹ * (d_adj (qF c_0) : Q_0)⁻¹ := by rw [hc0_conj]; rfl
      _ = (t_T_0 : Q_0)⁻¹ := hcomm
  have hc2_fin : c_fin * c_fin = (t_neg1 : U_fin) := by
    apply Subtype.ext
    change ((d_adj (qF c_0) : Q_0) * s (qF c_0)) * ((d_adj (qF c_0) : Q_0) * s (qF c_0)) = (t_neg1_0 : Q_0)
    rw [hs_c]
    calc ((d_adj (qF c_0) : Q_0) * c_0) * ((d_adj (qF c_0) : Q_0) * c_0)
        = (d_adj (qF c_0) : Q_0) * (c_0 * (d_adj (qF c_0) : Q_0) * c_0⁻¹) * (c_0 * c_0) := by group
      _ = (d_adj (qF c_0) : Q_0) * (d_adj (qF c_0) : Q_0)⁻¹ * (t_neg1_0 : Q_0) := by rw [hc0_conj, hc0_sq]; rfl
      _ = (t_neg1_0 : Q_0) := by group
  -- Step 6: `J_fin = U_fin ∩ J_0`, surjective `π_fin : J_fin →* H`, and `γ_fin : J_fin →* ℂˣ`!
  let J_0 : Subgroup Q_0 := (D.J_full.subgroupOf U_0).map q0
  let J_fin : Subgroup U_fin := J_0.subgroupOf U_fin
  let _ : Fintype J_fin := Fintype.ofFinite J_fin
  have hT_fin_in_J : ∀ t : T_fin, (t : U_fin) ∈ J_fin := fun t => by
    rcases t.2 with ⟨a, _, ha⟩
    have ha_val : (a : Q_0) = t.1.1 := ha
    rcases a.2 with ⟨u, huT, huq⟩
    change t.1.1 ∈ J_0
    rw [← ha_val, ← huq]
    refine ⟨u, ?_, rfl⟩
    change u.1 ∈ D.J_full
    exact hT_in_J ⟨(u.1 : D.K_grp), huT⟩
  have hJ0_fin_gal : ∀ x : Q_0, x ∈ J_0 → fin_Q0 x ∈ D.Gal_NB := by
    rintro x ⟨u, huJ, rfl⟩
    exact huJ
  let π_fin : J_fin →* H :=
    { toFun := fun j => D.π_gal ⟨fin_Q0 j.1.1, hJ0_fin_gal j.1.1 j.2⟩
      map_one' := by
        have h1 : (⟨fin_Q0 (1 : Q_0), hJ0_fin_gal 1 J_0.one_mem⟩ : D.Gal_NB) = 1 :=
          Subtype.ext (map_one fin_Q0)
        change D.π_gal ⟨fin_Q0 (1 : Q_0), _⟩ = 1
        rw [h1, map_one]
      map_mul' := fun a b => by
        have hm : (⟨fin_Q0 (a.1.1 * b.1.1), hJ0_fin_gal _ (J_0.mul_mem a.2 b.2)⟩ : D.Gal_NB) =
            ⟨fin_Q0 a.1.1, hJ0_fin_gal a.1.1 a.2⟩ * ⟨fin_Q0 b.1.1, hJ0_fin_gal b.1.1 b.2⟩ :=
          Subtype.ext (map_mul fin_Q0 _ _)
        change D.π_gal ⟨fin_Q0 (a.1.1 * b.1.1), _⟩ = _
        rw [hm, map_mul] }
  have hπ_fin_surj : Function.Surjective π_fin := by
    intro h
    obtain ⟨g, hg_eq⟩ := D.hπ_gal_surj h
    obtain ⟨u, hu_fin⟩ := D.hlabel_surj g.1 g.2
    have huJ : u ∈ D.J_full := by change (D.coord_U u).fin ∈ D.Gal_NB; rw [hu_fin]; exact g.2
    let u0 : U_0 := ⟨u, hJ_U0 huJ⟩
    let xF : F := qF (q0 u0)
    have hs'_diff : s' xF * (q0 u0)⁻¹ ∈ T_0 :=
      (hqF_eq1 _).mp (by rw [map_mul, map_inv, hs'_sec, mul_inv_cancel])
    have hs'_in_J0 : s' xF ∈ J_0 := by
      have hT0_in_J0 : T_0 ≤ J_0 := by
        rintro _ ⟨v, hvT, rfl⟩; exact ⟨v, hT_in_J ⟨(v.1 : D.K_grp), hvT⟩, rfl⟩
      have hmul : (s' xF * (q0 u0)⁻¹) * q0 u0 ∈ J_0 := J_0.mul_mem (hT0_in_J0 hs'_diff) ⟨u0, huJ, rfl⟩
      simpa using hmul
    let j_lift : J_fin := ⟨⟨s' xF, ⟨1, xF, (one_mul _).symm⟩⟩, hs'_in_J0⟩
    refine ⟨j_lift, ?_⟩
    have hfin_eq : fin_Q0 (s' xF) = g.1 := by
      have hT0_fin1 : fin_Q0 (s' xF * (q0 u0)⁻¹) = 1 := by
        rcases hs'_diff with ⟨v, hvT, hvq⟩
        rw [← hvq]; exact D.hcoord_T_fin ⟨(v.1 : D.K_grp), hvT⟩
      rw [map_mul, map_inv, mul_inv_eq_one] at hT0_fin1
      rw [hT0_fin1]; exact hu_fin
    have hsub : (⟨fin_Q0 j_lift.1.1, hJ0_fin_gal j_lift.1.1 j_lift.2⟩ : D.Gal_NB) = g :=
      Subtype.ext hfin_eq
    change D.π_gal ⟨fin_Q0 j_lift.1.1, _⟩ = h
    rw [hsub, hg_eq]
  -- `γ_0 : J_0 →* ℂˣ` well-defined because `K_lam ≤ ker(γ_full)`!
  have hK_lam_γ : ∀ u : U_0, u ∈ K_lam → ∀ huJ : u.1 ∈ D.J_full, D.γ_full ⟨u.1, huJ⟩ = 1 := by
    intro u huK huJ
    rcases huK with ⟨t, ht_ker, rfl⟩
    apply Units.ext
    change (((D.hJ_full_ordered t.1.1 huJ).2.2 D.k₀).choose : ℂ) = 1
    have hspec := ((D.hJ_full_ordered t.1.1 huJ).2.2 D.k₀).choose_spec
    have ht_blk := D.hcoord_T_blk ⟨(t.1.1 : D.K_grp), t.2⟩ D.k₀
    rw [D.hk₀] at ht_blk
    have ht1 : ((D.eT ⟨(t.1.1 : D.K_grp), t.2⟩ : D.ι_pl → Circle) D.i₀ : ℂ) = 1 := by
      change (lam_U0 t : ℂ) = 1; rw [ht_ker]; rfl
    have hq_eq : (⟨(((D.hJ_full_ordered t.1.1 huJ).2.2 D.k₀).choose : ℂ).re,
        (((D.hJ_full_ordered t.1.1 huJ).2.2 D.k₀).choose : ℂ).im, 0, 0⟩ : Quaternion ℝ) =
        ⟨(1 : ℂ).re, (1 : ℂ).im, 0, 0⟩ := by
      rw [← hspec, ← ht1]
      exact ht_blk
    apply Complex.ext
    · exact congrArg QuaternionAlgebra.re hq_eq
    · exact congrArg QuaternionAlgebra.imI hq_eq
  let γ_fin : J_fin →* ℂˣ :=
    { toFun := fun j =>
        let u := j.2.choose
        let huJ : u.1 ∈ D.J_full := j.2.choose_spec.1
        D.γ_full ⟨u.1, huJ⟩
      map_one' := by
        have hu1 : q0 (1 : J_fin).2.choose = 1 := (1 : J_fin).2.choose_spec.2
        exact hK_lam_γ _ ((hq0_eq1 _).mp hu1) (1 : J_fin).2.choose_spec.1
      map_mul' := fun a b => by
        let ua := a.2.choose
        let ub := b.2.choose
        let uab := (a * b).2.choose
        have huaJ : ua.1 ∈ D.J_full := a.2.choose_spec.1
        have hubJ : ub.1 ∈ D.J_full := b.2.choose_spec.1
        have huabJ : uab.1 ∈ D.J_full := (a * b).2.choose_spec.1
        have hq : q0 (uab * (ua * ub)⁻¹) = 1 := by
          have ha_q : q0 ua = a.1.1 := a.2.choose_spec.2
          have hb_q : q0 ub = b.1.1 := b.2.choose_spec.2
          have hab_q : q0 uab = a.1.1 * b.1.1 := (a * b).2.choose_spec.2
          rw [map_mul, map_inv, map_mul, ha_q, hb_q, hab_q, mul_inv_cancel]
        have h1 := hK_lam_γ (uab * (ua * ub)⁻¹) ((hq0_eq1 _).mp hq)
          (D.J_full.mul_mem huabJ (D.J_full.inv_mem (D.J_full.mul_mem huaJ hubJ)))
        have hsub : (⟨(uab * (ua * ub)⁻¹).1, D.J_full.mul_mem huabJ (D.J_full.inv_mem (D.J_full.mul_mem huaJ hubJ))⟩ : D.J_full) =
            ⟨uab.1, huabJ⟩ * (⟨ua.1, huaJ⟩ * ⟨ub.1, hubJ⟩)⁻¹ := Subtype.ext rfl
        rw [hsub, map_mul, map_inv, map_mul, mul_inv_eq_one] at h1
        exact h1 }
  have hγ_fin_T : ∀ (t : T_fin) (ht : (t : U_fin) ∈ J_fin), γ_fin ⟨(t : U_fin), ht⟩ = lam_fin t := by
    intro t ht
    rcases t.2 with ⟨a, _, ha⟩
    have ha_val : (a : Q_0) = t.1.1 := ha
    rcases a.2 with ⟨u, huT, huq⟩
    have huJ : u.1 ∈ D.J_full := hT_in_J ⟨(u.1 : D.K_grp), huT⟩
    let j : J_fin := ⟨(t : U_fin), ht⟩
    let uj := j.2.choose
    have hujJ : uj.1 ∈ D.J_full := j.2.choose_spec.1
    have hq : q0 (uj * u⁻¹) = 1 := by
      have hj_q : q0 uj = t.1.1 := j.2.choose_spec.2
      rw [map_mul, map_inv, hj_q, huq, ha_val, mul_inv_cancel]
    have h1 := hK_lam_γ (uj * u⁻¹) ((hq0_eq1 _).mp hq)
      (D.J_full.mul_mem hujJ (D.J_full.inv_mem huJ))
    have hsub : (⟨(uj * u⁻¹).1, D.J_full.mul_mem hujJ (D.J_full.inv_mem huJ)⟩ : D.J_full) =
        ⟨uj.1, hujJ⟩ * ⟨u.1, huJ⟩⁻¹ := Subtype.ext rfl
    rw [hsub, map_mul, map_inv, mul_inv_eq_one] at h1
    change D.γ_full ⟨uj.1, hujJ⟩ = lam_fin t
    rw [h1]
    apply Units.ext
    have hspec := ((D.hJ_full_ordered u.1 huJ).2.2 D.k₀).choose_spec
    have ht_blk := D.hcoord_T_blk ⟨(u.1 : D.K_grp), huT⟩ D.k₀
    rw [D.hk₀] at ht_blk
    have hlam_eq : (lam_fin t : ℂ) = ((D.eT ⟨(u.1 : D.K_grp), huT⟩ : D.ι_pl → Circle) D.i₀ : ℂ) := by
      have ha_eq : (⟨t.1.1, by rcases t.2 with ⟨a', _, ha'⟩; have ha'' : (a' : Q_0) = t.1.1 := ha'; rw [← ha'']; exact a'.2⟩ : T_0) =
          ⟨q0 u, ⟨u, huT, rfl⟩⟩ := Subtype.ext (ha_val.symm.trans huq.symm)
      change (lam_0_hom _ : ℂ) = _
      rw [ha_eq, hlam_0_apply ⟨u, huT⟩]; rfl
    rw [hlam_eq]
    have hq_eq : (⟨(((D.hJ_full_ordered u.1 huJ).2.2 D.k₀).choose : ℂ).re,
        (((D.hJ_full_ordered u.1 huJ).2.2 D.k₀).choose : ℂ).im, 0, 0⟩ : Quaternion ℝ) =
        ⟨(((D.eT ⟨(u.1 : D.K_grp), huT⟩ : D.ι_pl → Circle) D.i₀ : ℂ)).re,
         (((D.eT ⟨(u.1 : D.K_grp), huT⟩ : D.ι_pl → Circle) D.i₀ : ℂ)).im, 0, 0⟩ :=
      hspec.symm.trans ht_blk
    apply Complex.ext
    · exact congrArg QuaternionAlgebra.re hq_eq
    · exact congrArg QuaternionAlgebra.imI hq_eq
  have hπ_fin_T : ∀ (t : T_fin) (ht : (t : U_fin) ∈ J_fin), π_fin ⟨(t : U_fin), ht⟩ = 1 := by
    intro t ht
    rcases t.2 with ⟨a, _, ha⟩
    have ha_val : (a : Q_0) = t.1.1 := ha
    rcases a.2 with ⟨u, huT, huq⟩
    have hfin1 : fin_Q0 t.1.1 = 1 := by
      rw [← ha_val, ← huq]; exact D.hcoord_T_fin ⟨(u.1 : D.K_grp), huT⟩
    have hsub : (⟨fin_Q0 t.1.1, hJ0_fin_gal t.1.1 ht⟩ : D.Gal_NB) = 1 := Subtype.ext hfin1
    change D.π_gal ⟨fin_Q0 t.1.1, _⟩ = 1
    rw [hsub, map_one]
  let t_i_fin : J_fin := ⟨(t_T : U_fin), hT_fin_in_J t_T⟩
  have ht_i_center : ∀ k : J_fin, k * t_i_fin = t_i_fin * k := by
    intro k
    rcases k.2 with ⟨u, huJ, huq⟩
    let uT : T_U0 := ⟨⟨⟨(t_T_T : D.K_grp), D.hTU t_T_T.2⟩, hT_U0 t_T_T⟩, t_T_T.2⟩
    have hlam_eq := hJ_act_lam u.1 huJ uT
    have hcomm_U0 : (⟨u * uT.1 * u⁻¹, hT_U0_norm.conj_mem uT.1 uT.2 u⟩ * uT⁻¹ : T_U0).1 ∈ K_lam := by
      rw [hker_T, map_mul, map_inv, hlam_eq, mul_inv_cancel]
    have hq_comm : k.1.1 * (t_T_0 : Q_0) * k.1.1⁻¹ * (t_T_0 : Q_0)⁻¹ = 1 := by
      have h1 : q0 (u * uT.1 * u⁻¹ * uT.1⁻¹) = 1 := (hq0_eq1 _).mpr hcomm_U0
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, huq] at h1
      exact h1
    have hq_eq : k.1.1 * (t_T_0 : Q_0) = (t_T_0 : Q_0) * k.1.1 := by
      calc k.1.1 * (t_T_0 : Q_0)
          = (k.1.1 * (t_T_0 : Q_0) * k.1.1⁻¹ * (t_T_0 : Q_0)⁻¹) * ((t_T_0 : Q_0) * k.1.1) := by group
        _ = 1 * ((t_T_0 : Q_0) * k.1.1) := by rw [hq_comm]
        _ = (t_T_0 : Q_0) * k.1.1 := one_mul _
    exact Subtype.ext (Subtype.ext hq_eq)
  have hlam_tT : (lam_fin t_T : ℂ) = Complex.I := by
    change (eT0 t_T_0 : ℂ) = Complex.I; exact ht_T_0_e
  have hlam_tneg1 : (lam_fin t_neg1 : ℂ) = -1 := by
    change (eT0 t_neg1_0 : ℂ) = -1; exact ht_neg1_0_e
  have ht_sq_fin : t_T * t_T = t_neg1 := by
    apply Subtype.ext; apply Subtype.ext
    change (t_T_0 : Q_0) * (t_T_0 : Q_0) = (t_neg1_0 : Q_0)
    exact congrArg Subtype.val ht_sq_0
  refine ⟨U_fin, inferInstance, inferInstance, T_fin, hT_fin_norm, lam_fin,
    t_T, t_neg1, c_fin, J_fin, inferInstance, π_fin, γ_fin, t_i_fin,
    hπ_fin_surj, hlam_tT, hlam_tneg1, ht_sq_fin,
    hconj_fin, hc2_fin, rfl, hπ_fin_T t_T (hT_fin_in_J t_T),
    by rw [hγ_fin_T t_T (hT_fin_in_J t_T), hlam_tT],
    hT_fin_in_J, hπ_fin_T, hγ_fin_T, ht_i_center⟩

end BSDArtinCMRM.Inputs
