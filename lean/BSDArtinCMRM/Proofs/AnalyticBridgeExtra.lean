-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Proofs.AnalyticCore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators

/-! ### Three Additional Pure-Mathlib Bridge Theorems (Propositions 3.6, 5.4, and 6.4) -/

/-- **Proposition 3.6 Step 4b (Full Frobenius Angle Irrationality)** (`prop:upper-rm`,
frozen `manuscript.tex` L1708 / public L1730): Let `E` be a totally real number field, `p ≥ 5`, and `a ∈ 𝒪_E`
nonzero with `|τ(a)| ≤ 2 √p` for every `τ : E →+* ℝ` and `(p : 𝒪_E) ∣ a^2 → (p : 𝒪_E) ∣ a`
(as when `p` is unramified in `E`). If `ν : E →+* ℝ` and `2 cos θ = ν(a) / √p`, then
`θ / π` is irrational (`∀ q : ℚ, θ ≠ q * π`). -/
theorem prop_upper_rm_angle_irrational
    {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    (p : ℕ) (hp : 5 ≤ p) (a : NumberField.RingOfIntegers E) (ha : a ≠ 0)
    (hweil : ∀ τ : E →+* ℝ, |τ (a : E)| ≤ 2 * Real.sqrt (p : ℝ))
    (hunram : ((p : NumberField.RingOfIntegers E) ∣ a ^ 2) →
      ((p : NumberField.RingOfIntegers E) ∣ a))
    (ν : E →+* ℝ) (θ : ℝ)
    (hcos : 2 * Real.cos θ = ν (a : E) / Real.sqrt (p : ℝ)) :
    ∀ q : ℚ, θ ≠ (q : ℝ) * Real.pi := by
  intro q hθ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hden_pos : 0 < 2 * q.den := by have := q.den_pos; omega
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let ζinv : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def]
  have hζ_pow : ζ ^ (2 * q.den) = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hexp : ((2 * q.den : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        (q.num : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hθ, hq_eq]
      have hden0 : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      push_cast
      field_simp [hden0]
    rw [hexp]
    exact Complex.exp_int_mul_two_pi_mul_I q.num
  have hζinv_pow : ζinv ^ (2 * q.den) = 1 := by
    dsimp only [ζinv]
    rw [← Complex.exp_nat_mul]
    have hexp : ((2 * q.den : ℕ) : ℂ) * (-(θ : ℂ) * Complex.I) =
        ((-q.num : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hθ, hq_eq]
      have hden0 : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      push_cast
      field_simp [hden0]
    rw [hexp]
    exact Complex.exp_int_mul_two_pi_mul_I (-q.num)
  have hint_root : ∀ z : ℂ, z ^ (2 * q.den) = 1 → IsIntegral ℤ z := by
    intro z hz
    refine ⟨Polynomial.X ^ (2 * q.den) - 1, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hden_pos)
    · simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, hz]
  have hsum_int : IsIntegral ℤ ((ζ + ζinv) ^ 2) :=
    ((hint_root ζ hζ_pow).add (hint_root ζinv hζinv_pow)).pow 2
  have hsum_cos : ζ + ζinv = ((2 * Real.cos θ : ℝ) : ℂ) := by
    dsimp only [ζ, ζinv]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    have hneg : -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := by ring
    rw [hneg]
    ring
  have hcos_sq_int : IsIntegral ℤ ((((2 * Real.cos θ) ^ 2 : ℝ) : ℂ)) := by
    have heq : (((2 * Real.cos θ) ^ 2 : ℝ) : ℂ) = (ζ + ζinv) ^ 2 := by
      rw [hsum_cos]; push_cast; rfl
    rwa [heq]
  -- Pull integrality back from ℂ to E along the injective embedding φ = ofReal ∘ ν
  let x : E := (a : E) ^ 2 / (p : E)
  let φ : E →+* ℂ := Complex.ofRealHom.comp ν
  have hφx : φ x = (((2 * Real.cos θ) ^ 2 : ℝ) : ℂ) := by
    have hsq : (2 * Real.cos θ) ^ 2 = (ν (a : E)) ^ 2 / (p : ℝ) := by
      rw [hcos, div_pow, Real.sq_sqrt (le_of_lt hp_pos)]
    dsimp only [φ, x]
    simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, map_div₀, map_pow, map_natCast, hsq]
    push_cast
    rfl
  have hx_int : IsIntegral ℤ x := by
    rcases hcos_sq_int with ⟨P, hP_monic, hP_eval⟩
    refine ⟨P, hP_monic, ?_⟩
    apply φ.injective
    rw [map_zero, ← hφx] at *
    have hcomp : φ (Polynomial.eval₂ (algebraMap ℤ E) x P) =
        Polynomial.eval₂ (algebraMap ℤ ℂ) (φ x) P := by
      rw [Polynomial.hom_eval₂]
      congr 1
      ext n
      simp
    rw [hcomp]
    exact hP_eval
  -- Since x = a² / p is integral over ℤ, x ∈ 𝒪_E, so p ∣ a² in 𝒪_E!
  let c : NumberField.RingOfIntegers E := ⟨x, hx_int⟩
  have hdvd : (p : NumberField.RingOfIntegers E) ∣ a ^ 2 := by
    refine ⟨c, ?_⟩
    apply Subtype.ext
    have hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change (a : E) ^ 2 = (p : E) * ((a : E) ^ 2 / (p : E))
    rw [mul_div_cancel₀ _ hpE]
  exact prop_upper_rm_frobenius_irrational p hp a ha hweil hunram hdvd

/-- **Proposition 5.4 (Full `g`-Stage Telescoping Induction Including `g = 1`)** (`sc:width`,
`manuscript.tex` L3350–3405): Given `1 ≤ g ≤ d`, stage multipliers `A', B' : Fin g → ℝ` bounded
by `(1 + 1/(2d))^d` and `(1 + 2/d)^(2gd)`, nonnegative raw coset costs `C0 : T → ℝ`, per-stage
start/end costs `C_minus, C_plus : Fin g → T → ℝ` satisfying the bridge inequalities
`C_minus 0 t ≤ B' 0 * C0 t`, `C_minus (i+1) t ≤ B' (i+1) * C_plus i t` and preliminary calibration
`C_plus i t ≤ A' i * C_minus i t` (`i < g - 1`), plus the final join `C_g_minus ≤ ∑ t, C_minus (g-1) t`
and final alignment `C_final ≤ A' (g-1) * C_g_minus + η_ret * ρ_plus`, one has
`C_final ≤ exp(g/2 + 4g²) * ∑ t, C0 t + η_ret * ρ_plus` (valid for all `g ≥ 1`, including `g = 1`). -/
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
    C_final ≤ Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * (∑ t : T, C0 t) + η_ret * ρ_plus := by
  have hstage : ∀ (k : ℕ) (hk : k < g) (t : T),
      C_minus ⟨k, hk⟩ t ≤
        (B' ⟨k, hk⟩ * ∏ j ∈ Finset.univ.filter (fun j : Fin g => j.val < k), (A' j * B' j)) *
          C0 t := by
    intro k
    induction k with
    | zero =>
      intro hk t
      have hempty : Finset.univ.filter (fun j : Fin g => j.val < 0) = ∅ := by
        ext j; simp
      rw [hempty, Finset.prod_empty, mul_one]
      exact hbridge0 t
    | succ m ih =>
      intro hsm t
      have hm : m < g := by omega
      have hfilt : Finset.univ.filter (fun j : Fin g => j.val < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin g => j.val < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m, hm⟩ : Fin g) ∉ Finset.univ.filter (fun j : Fin g => j.val < m) := by
        simp
      have h1 := hbridge ⟨m, hm⟩ hsm t
      have h2 := hcalib ⟨m, hm⟩ hsm t
      have h3 := ih hm t
      have hstep1 : C_minus ⟨m + 1, hsm⟩ t ≤ B' ⟨m + 1, hsm⟩ * (A' ⟨m, hm⟩ * C_minus ⟨m, hm⟩ t) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 (hB0 _))
      have hstep2 :
          B' ⟨m + 1, hsm⟩ * (A' ⟨m, hm⟩ * C_minus ⟨m, hm⟩ t) ≤
            B' ⟨m + 1, hsm⟩ * (A' ⟨m, hm⟩ *
              ((B' ⟨m, hm⟩ * ∏ j ∈ Finset.univ.filter (fun j : Fin g => j.val < m), (A' j * B' j)) *
                C0 t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (hA0 _)) (hB0 _)
      have hprod_eq :
          B' ⟨m + 1, hsm⟩ * (A' ⟨m, hm⟩ *
            ((B' ⟨m, hm⟩ * ∏ j ∈ Finset.univ.filter (fun j : Fin g => j.val < m), (A' j * B' j)) *
              C0 t)) =
          (B' ⟨m + 1, hsm⟩ *
            ∏ j ∈ Finset.univ.filter (fun j : Fin g => j.val < m + 1), (A' j * B' j)) * C0 t := by
        rw [hfilt, Finset.prod_insert hnotmem]
        ring
      exact le_trans hstep1 (hprod_eq ▸ hstep2)
  have hlast_lt : g - 1 < g := by omega
  have hprod_full :
      A' ⟨g - 1, hlast_lt⟩ *
        (B' ⟨g - 1, hlast_lt⟩ *
          ∏ j ∈ Finset.univ.filter (fun j : Fin g => j.val < g - 1), (A' j * B' j)) =
      ∏ j : Fin g, (A' j * B' j) := by
    have huniv : (Finset.univ : Finset (Fin g)) =
        insert ⟨g - 1, hlast_lt⟩ (Finset.univ.filter (fun j : Fin g => j.val < g - 1)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
        true_iff]
      omega
    have hnotmem : (⟨g - 1, hlast_lt⟩ : Fin g) ∉
        Finset.univ.filter (fun j : Fin g => j.val < g - 1) := by simp
    conv_rhs => rw [huniv, Finset.prod_insert hnotmem]
    ring
  have hC_g_bound :
      C_g_minus ≤
        (B' ⟨g - 1, hlast_lt⟩ *
          ∏ j ∈ Finset.univ.filter (fun j : Fin g => j.val < g - 1), (A' j * B' j)) *
        ∑ t : T, C0 t := by
    calc C_g_minus ≤ ∑ t : T, C_minus ⟨g - 1, hlast_lt⟩ t := hjoin
      _ ≤ ∑ t : T, (B' ⟨g - 1, hlast_lt⟩ *
            ∏ j ∈ Finset.univ.filter (fun j : Fin g => j.val < g - 1), (A' j * B' j)) * C0 t :=
          Finset.sum_le_sum fun t _ => hstage (g - 1) hlast_lt t
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hmulA : A' ⟨g - 1, hlast_lt⟩ * C_g_minus ≤
      (∏ j : Fin g, (A' j * B' j)) * ∑ t : T, C0 t := by
    calc A' ⟨g - 1, hlast_lt⟩ * C_g_minus
        ≤ A' ⟨g - 1, hlast_lt⟩ *
            ((B' ⟨g - 1, hlast_lt⟩ *
              ∏ j ∈ Finset.univ.filter (fun j : Fin g => j.val < g - 1), (A' j * B' j)) *
            ∑ t : T, C0 t) :=
          mul_le_mul_of_nonneg_left hC_g_bound (hA0 _)
      _ = (∏ j : Fin g, (A' j * B' j)) * ∑ t : T, C0 t := by rw [← mul_assoc, hprod_full]
  -- Bound ∏ j, A' j * B' j ≤ exp(g/2 + 4g²) directly via 1 + x ≤ exp x
  have hprod_exp : ∏ j : Fin g, (A' j * B' j) ≤ Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hterm : ∀ j : Fin g, A' j * B' j ≤ Real.exp (1 / 2 + 4 * (g : ℝ)) := by
      intro j
      have hA_exp : A' j ≤ Real.exp (1 / 2) := by
        calc A' j ≤ (1 + 1 / (2 * (d : ℝ))) ^ d := hA j
          _ ≤ (Real.exp (1 / (2 * (d : ℝ)))) ^ d :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (2 * (d : ℝ)))]) d
          _ = Real.exp ((d : ℝ) * (1 / (2 * (d : ℝ)))) := (Real.exp_nat_mul _ d).symm
          _ = Real.exp (1 / 2) := by congr 1; field_simp [hd_pos.ne']
      have hB_exp : B' j ≤ Real.exp (4 * (g : ℝ)) := by
        calc B' j ≤ (1 + 2 / (d : ℝ)) ^ (2 * g * d) := hB j
          _ ≤ (Real.exp (2 / (d : ℝ))) ^ (2 * g * d) :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 / (d : ℝ))]) _
          _ = Real.exp (((2 * g * d : ℕ) : ℝ) * (2 / (d : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (4 * (g : ℝ)) := by congr 1; push_cast; field_simp [hd_pos.ne']; ring
      calc A' j * B' j ≤ Real.exp (1 / 2) * Real.exp (4 * (g : ℝ)) :=
            mul_le_mul hA_exp hB_exp (hB0 j) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (1 / 2 + 4 * (g : ℝ)) := (Real.exp_add _ _).symm
    have hprod_le : ∀ S : Finset (Fin g),
        ∏ j ∈ S, (A' j * B' j) ≤ ∏ _ ∈ S, Real.exp (1 / 2 + 4 * (g : ℝ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm a) ih
          (Finset.prod_nonneg fun j _ => mul_nonneg (hA0 j) (hB0 j))
          (le_of_lt (Real.exp_pos _))
    calc ∏ j : Fin g, (A' j * B' j)
        ≤ ∏ _ : Fin g, Real.exp (1 / 2 + 4 * (g : ℝ)) := hprod_le Finset.univ
      _ = (Real.exp (1 / 2 + 4 * (g : ℝ))) ^ g := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = Real.exp ((g : ℝ) * (1 / 2 + 4 * (g : ℝ))) := (Real.exp_nat_mul _ g).symm
      _ = Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) := by congr 1; ring
  have hsum_nn : 0 ≤ ∑ t : T, C0 t := Finset.sum_nonneg fun t _ => hC0 t
  have hbound : A' ⟨g - 1, hlast_lt⟩ * C_g_minus ≤
      Real.exp ((g : ℝ) / 2 + 4 * (g : ℝ) ^ 2) * ∑ t : T, C0 t :=
    le_trans hmulA (mul_le_mul_of_nonneg_right hprod_exp hsum_nn)
  linarith

/-- **Proposition 6.4 (Equivariant `χ`-Isotypic Subspace Dimension Lower Bound)**
(`prop:rm-lower-bound`, `manuscript.tex` L3890–3900): Let `H` be a finite group, `χ : H →* ℂˣ` a
unitary character (`‖χ a‖ = 1`), `V` a finite-dimensional complex `H`-representation, and
`L : (Fin r × H → ℂ) →ₗ[ℂ] V` an `H`-equivariant `ℂ`-linear map (representing linear combinations
of equivariant points `Q_{i,a} = a Q_{i,1}`). If every `w ∈ ker L` satisfies the `χ`-projected
relation dominance bound
`∑ i, c_i² * (‖∑ a, χ(a) * w (i, a)‖² / |H|) ≤ M * ∑ i, ∑ a, ‖w (i, a)‖²` with `∀ i, M < c_i²`,
then the `χ`-eigenspace `V^χ = { x : V | ∀ a, ρ a x = χ(a) • x }` has `finrank ℂ V^χ ≥ r`. -/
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
        add_mem' := fun hx hy g => by rw [map_add, hx g, hy g, smul_add]
        zero_mem' := fun g => by rw [map_zero, smul_zero]
        smul_mem' := fun c x hx g => by rw [map_smul, hx g, smul_comm] }
    r ≤ Module.finrank ℂ Vχ := by
  intro Vχ
  -- Define the ℂ-linear map Φ : (Fin r → ℂ) →ₗ[ℂ] Vχ sending v ↦ L(fun (i, a) => v i * (χ a)⁻¹)
  let emb : (Fin r → ℂ) →ₗ[ℂ] (Fin r × H → ℂ) :=
    { toFun := fun v p => v p.1 * ((χ p.2 : ℂ)⁻¹)
      map_add' := fun u v => by ext ⟨i, a⟩; simp [add_mul]
      map_smul' := fun s v => by ext ⟨i, a⟩; simp [mul_assoc] }
  have hmem : ∀ v : Fin r → ℂ, L (emb v) ∈ Vχ := by
    intro v g
    rw [hequiv g (emb v)]
    have hshift : (fun p : Fin r × H => emb v (p.1, g⁻¹ * p.2)) = (χ g : ℂ) • emb v := by
      ext ⟨i, a⟩
      simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
      ring
    rw [hshift, map_smul]
  let Φ : (Fin r → ℂ) →ₗ[ℂ] Vχ := LinearMap.codRestrict Vχ (L.comp emb) hmem
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hLw : L (emb v) = 0 := congrArg Subtype.val hv
    have hbound := hrel (emb v) hLw
    have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨1⟩
    have hLHS : ∀ i : Fin r,
        ‖∑ a : H, (χ a : ℂ) * emb v (i, a)‖ ^ 2 / (Fintype.card H : ℝ) =
          (Fintype.card H : ℝ) * ‖v i‖ ^ 2 := by
      intro i
      have hsum : ∑ a : H, (χ a : ℂ) * emb v (i, a) = (Fintype.card H : ℂ) * v i := by
        have hterm : ∀ a : H, (χ a : ℂ) * emb v (i, a) = v i := by
          intro a
          simp only [emb, LinearMap.coe_mk, AddHom.coe_mk]
          have hne : (χ a : ℂ) ≠ 0 := (χ a).ne_zero
          field_simp [hne]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum, norm_mul, Complex.norm_natCast, mul_pow]
      field_simp [hcard_pos.ne']
    have hRHS : ∀ i : Fin r, ∑ a : H, ‖emb v (i, a)‖ ^ 2 = (Fintype.card H : ℝ) * ‖v i‖ ^ 2 := by
      intro i
      have hterm : ∀ a : H, ‖emb v (i, a)‖ ^ 2 = ‖v i‖ ^ 2 := by
        intro a
        simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, norm_mul, norm_inv, hunit a, inv_one,
          mul_one]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hLHS, hRHS] at hbound
    have hfactor : (Fintype.card H : ℝ) * ∑ i : Fin r, ((c i) ^ 2 - M) * ‖v i‖ ^ 2 ≤ 0 := by
      have hL_eq : ∑ i : Fin r, (c i) ^ 2 * ((Fintype.card H : ℝ) * ‖v i‖ ^ 2) =
          (Fintype.card H : ℝ) * ∑ i : Fin r, (c i) ^ 2 * ‖v i‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hR_eq : M * ∑ i : Fin r, (Fintype.card H : ℝ) * ‖v i‖ ^ 2 =
          (Fintype.card H : ℝ) * ∑ i : Fin r, M * ‖v i‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hL_eq, hR_eq] at hbound
      have hsub : ∑ i : Fin r, ((c i) ^ 2 - M) * ‖v i‖ ^ 2 =
          (∑ i : Fin r, (c i) ^ 2 * ‖v i‖ ^ 2) - (∑ i : Fin r, M * ‖v i‖ ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsub]
      nlinarith
    have hsum_le : ∑ i : Fin r, ((c i) ^ 2 - M) * ‖v i‖ ^ 2 ≤ 0 :=
      le_of_mul_le_mul_left (by simpa using hfactor) hcard_pos
    have hterm_nn : ∀ i : Fin r, 0 ≤ ((c i) ^ 2 - M) * ‖v i‖ ^ 2 := fun i =>
      mul_nonneg (by linarith [hc i]) (sq_nonneg _)
    have hsum_eq : ∑ i : Fin r, ((c i) ^ 2 - M) * ‖v i‖ ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun i _ => hterm_nn i)
    ext i
    have hi0 : ((c i) ^ 2 - M) * ‖v i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn j)).mp hsum_eq i (Finset.mem_univ i)
    have hpos : 0 < (c i) ^ 2 - M := by linarith [hc i]
    have hnorm0 : ‖v i‖ ^ 2 = 0 := (mul_eq_zero.mp hi0).resolve_left hpos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  simpa [Module.finrank_fin_fun] using hle

end BSDArtinCMRM.Proofs
