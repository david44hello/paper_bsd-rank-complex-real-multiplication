-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.Block5BundleDefs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators Classical
open Filter Topology

/-! ### Pure Definitions for Blocks 3–5 (`Blocks345Defs.lean`)

Zero `Proofs/` imports. Defines the pure statement-level objects wired directly into
`PaperInterfaces.lean` (`PotentiallyCMSystem`, `SelfAdjointRMSystem`, `thm_cm_cyclic_reduction`):
1. **Block 3 (`HasOrderAtMostOneOn`, `Prop31CompletedLFunData`):**
   Genuine Stirling-compatible order-at-most-one growth and the Proposition 3.1 virtual-quotient
   analytic-continuation & Lemma 3.2(i) Deligne gamma-factor completion witness (proving
   entireness, global order `≤ 1` via Mathlib's `PhragmenLindelof.vertical_strip`, and non-zero
   germ at `s = 1` in `VirtualQuotientAndStrip.lean`).
2. **Block 4 (`intervalPairWeight`, `shiftBitSign`, `RMUpperBoundHigherDimSample`, `RMUpperBoundClosureData`):**
   The four-interval-pair weight, fair random shift-bit sign, and converse-proof Proposition 3.6
   finite-sample averaging witness (`E_hi_s = o(1)` + load-bearing Section 3.4–3.5 local nefness,
   midpoint, and `f_w`-cycle stability inputs + explicit `g = 1` branch, proving `m ≤ r` in
   `Block4FullClosure.lean` + `FourIntervalGainAverage.lean` + `UpperBoundWiring.lean`).
3. **Block 5 (`cSmulOfIsom`, `pointMapNonreal`, `pointMapReal`, `Prop64GeometricBundle*`):**
   Complex scalar action from a skew isometry `L_i`, point-family linear maps constructed directly
   from `Q`, and the unified Proposition 6.4 geometric bundle binding positive-space direction
   extraction (`I_op u = L_i u`), Section 5 `g`-stage width-cost telescoping, per-point field of
   definition (`deg_coord = 1`), Rank–Nullity bracket-loss equivariance (`< 9/1000`), exact paper
   constants (`C0 = 4 (g + 1) (g + 2)`, `s0 = r |H|` or `r`), and `k²`-scaling slope comparison
   (proving `Prop64LowerBoundData` and `r ≤ homMultiplicity` in `EquivarianceAndIntegratedProp64.lean`).
-/

/-! ### Block 3 Pure Definitions (`TeX 947–971`) -/

/-- Genuine order-at-most-one growth on a domain `S ⊆ ℂ`: for every `ε > 0`, there exists `C ≥ 0`
such that `‖f u‖ ≤ Real.exp (C * (1 + ‖u‖) ^ (1 + ε))` for all `u ∈ S`.
Compatible with Stirling's `x log x` growth of archimedean gamma factors on half-planes! -/
def HasOrderAtMostOneOn (f : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ S, ‖f u‖ ≤ Real.exp (C * (1 + ‖u‖) ^ (1 + ε))

/-- **Lemma 3.2(i) / Cited Completed-to-Uncompleted `L`-Function Witness (`CompletedLFunData`):**
Given a completed entire `L`-function `Λ : ℂ → ℂ` with `Λ 2 ≠ 0` (from Euler nonvanishing / GRH),
positive conductor `A_cond > 0`, and archimedean count `n : ℕ` with
`L s = Λ s * A_cond^{-s/2} * Γ_ℂ(s)⁻¹ ^ n`, `VirtualQuotientAndStrip.lFun_entire_and_nonzero_germ_of_completed`
**PROVES** `AnalyticOnNhd ℂ L Set.univ`, `analyticOrderAt L 1 ≠ ⊤`, and
`analyticOrderNatAt L 1 = analyticOrderNatAt Λ 1` (eliminating raw `*_analytic` / `*_absConv` fields!). -/
def CompletedLFunData (L : ℂ → ℂ) : Prop :=
  ∃ (Λ : ℂ → ℂ) (A_cond : ℝ) (n : ℕ),
    0 < A_cond ∧ AnalyticOnNhd ℂ Λ Set.univ ∧ Λ 2 ≠ 0 ∧
    ∀ s : ℂ, L s = Λ s * (A_cond : ℂ) ^ (-s / 2) * (Complex.Gammaℂ s)⁻¹ ^ n

/-- **Proposition 3.1 & Lemma 3.2(i) Full Virtual-Product & Galois-Tower Analytic-Continuation Witness (`Prop31CompletedLFunData`):**
Over `F ⊆ R`, packages:
1. The Galois compositum tower `F ⊆ R ⊆ H' ⊆ L_comp` and `F ⊆ R ⊆ P₀ ⊆ L_comp` with `L_comp = H' P₀`
   and `P₀/R` abelian (`TeX 945–954`, feeding `prop_rm_completion_galois_tower`);
2. A finite Brauer induction family `(ι_brauer, H_α ≤ Gal(H'/F), n_α : ι_brauer → ℤ)` and
   per-component cited completions `(Λ_α, L_α, U_α, Cdual_α, ε_α)` forming the explicit `ℤ`-exponent
   virtual products `Λ_M u := ∏ α, (Λ_α α u) ^ (n_α α)` and `L_S u := ∏ α, (L_α α u) ^ (n_α α)`,
   together with base completion `(Λ_F, ζ_S, U_F, Cdual_F, ε_F)` and denominator multiplicity `e : ℕ`
   (`TeX 951–961`);
3. The `[GoelRM §4.3]` critical-line Abel–Laplace log-derivative bound `δ Re(-B'/B(u₀ + δ)) ≤ θ < 1`,
   strip finite-order growth, vertical boundary bounds on `Re u = -1/2, 3/2`, outer half-plane
   `HasOrderAtMostOneOn` bounds, and Deligne archimedean factor `A_cond^{s/2} Γ_ℂ(s)^n` (`TeX 961–971`).

From these per-component cited inputs alone (WITHOUT assuming analyticity, meromorphicity of the
virtual quotient, fixed-field compatibility, or non-zero germ!), `VirtualQuotientAndStrip.lean`
**PROVES**:
- `π.ker` is normal abelian and `(L_comp)^{H_α.comap π} = image((H')^{H_α})` for every `α` (`prop_rm_completion_galois_tower`),
- virtual-product analyticity, functional equation, and meromorphicity (`m = ∑ n_α m_α - e m_F`),
- `AnalyticOnNhd ℂ L Set.univ` (entire on `ℂ`),
- `HasOrderAtMostOneOn C_ext Set.univ` (global order `≤ 1` via Mathlib's `PhragmenLindelof.vertical_strip`),
- `analyticOrderAt L 1 ≠ ⊤` (non-zero germ at `s = 1` via `Complex.Gammaℂ`), and
- `analyticOrderNatAt L 1 = analyticOrderNatAt (fun s => C_ext (s - 1/2)) 1`. -/
def Prop31CompletedLFunData (F R : Type) [Field F] [Field R] [Algebra F R] (L : ℂ → ℂ) : Prop :=
  Continuous L ∧
  ∃ (H' P₀ L_comp : Type) (_ : Field H') (_ : Field P₀) (_ : Field L_comp)
    (_ : Algebra F H') (_ : Algebra F P₀) (_ : Algebra F L_comp)
    (_ : Algebra R H') (_ : Algebra R P₀) (_ : Algebra R L_comp)
    (_ : Algebra H' L_comp) (_ : Algebra P₀ L_comp)
    (_ : IsScalarTower F R H') (_ : IsScalarTower F R P₀) (_ : IsScalarTower R H' L_comp)
    (_ : IsScalarTower R P₀ L_comp) (_ : IsScalarTower F H' L_comp) (_ : IsScalarTower F P₀ L_comp)
    (_ : IsScalarTower F R L_comp)
    (_ : FiniteDimensional F L_comp) (_ : IsGalois F H') (_ : IsGalois F P₀) (_ : IsGalois F L_comp)
    (ι_brauer : Type) (_ : Fintype ι_brauer)
    (_H_α : ι_brauer → Subgroup (H' ≃ₐ[F] H'))
    (n_α : ι_brauer → ℤ) (e : ℕ)
    (Λ_α L_α U_α Cdual_α ε_α : ι_brauer → ℂ → ℂ)
    (Λ_F ζ_S U_F Cdual_F ε_F : ℂ → ℂ)
    (ρ K M A A_cond : ℝ) (n : ℕ),
    Algebra.adjoin H' (Set.range (algebraMap P₀ L_comp)) = ⊤ ∧
    IsMulCommutative (P₀ ≃ₐ[R] P₀) ∧
    0 ≤ K ∧ 0 ≤ M ∧ 0 < A_cond ∧
    -- Per-component cited properties (`[Tower Thm C]`, `[Pairs Prop. 4.1]`, `[GoelRM Lemma 4.3]`)
    (∀ α (u : ℂ), 0 < u.re → AnalyticAt ℂ (U_α α) u ∧ U_α α u ≠ 0 ∧ Λ_α α u = U_α α u * L_α α u) ∧
    (∀ u : ℂ, 0 < u.re → AnalyticAt ℂ U_F u ∧ U_F u ≠ 0 ∧ Λ_F u = U_F u * ζ_S u) ∧
    (∀ α (u : ℂ), (1 / 2 : ℝ) < u.re → AnalyticAt ℂ (L_α α) u ∧ L_α α u ≠ 0) ∧
    (∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ ζ_S u ∧ ζ_S u ≠ 0) ∧
    (∀ α (u : ℂ), u.re ≠ (1 / 2 : ℝ) → Λ_α α u = ε_α α u * Cdual_α α (1 - u)) ∧
    (∀ u : ℂ, u.re ≠ (1 / 2 : ℝ) → Λ_F u = ε_F u * Cdual_F (1 - u)) ∧
    (∀ α (u : ℂ), AnalyticAt ℂ (ε_α α) u ∧ ε_α α u ≠ 0) ∧
    (∀ u : ℂ, AnalyticAt ℂ ε_F u ∧ ε_F u ≠ 0) ∧
    (∀ α (u : ℂ), (1 / 2 : ℝ) < u.re → AnalyticAt ℂ (Cdual_α α) u ∧ Cdual_α α u ≠ 0) ∧
    (∀ u : ℂ, (1 / 2 : ℝ) < u.re → AnalyticAt ℂ Cdual_F u ∧ Cdual_F u ≠ 0) ∧
    (∀ α (u₀ : ℂ), u₀.re = (1 / 2 : ℝ) →
      ∃ (m : ℤ) (g : ℂ → ℂ), AnalyticAt ℂ g u₀ ∧ g u₀ ≠ 0 ∧
        ∀ᶠ u : ℂ in nhdsWithin u₀ {u₀}ᶜ, Λ_α α u = (u - u₀) ^ m * g u) ∧
    (∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) →
      ∃ (m : ℤ) (g : ℂ → ℂ), AnalyticAt ℂ g u₀ ∧ g u₀ ≠ 0 ∧
        ∀ᶠ u : ℂ in nhdsWithin u₀ {u₀}ᶜ, Λ_F u = (u - u₀) ^ m * g u) ∧
    -- Defined `ℤ`-exponent virtual products `Λ_M = ∏_α Λ_α^{n_α}`, `L_S = ∏_α L_α^{n_α}` (`TeX 955`)
    let Λ_M : ℂ → ℂ := fun z => ∏ α : ι_brauer, (Λ_α α z) ^ (n_α α)
    let L_S : ℂ → ℂ := fun z => ∏ α : ι_brauer, (L_α α z) ^ (n_α α)
    let U : ℂ → ℂ := fun z => (∏ α : ι_brauer, (U_α α z) ^ (n_α α)) / (U_F z) ^ e
    let ε : ℂ → ℂ := fun z => (∏ α : ι_brauer, (ε_α α z) ^ (n_α α)) / (ε_F z) ^ e
    let Cdual : ℂ → ℂ := fun z => (∏ α : ι_brauer, (Cdual_α α z) ^ (n_α α)) / (Cdual_F z) ^ e
    (∀ u₀ : ℂ, u₀.re = (1 / 2 : ℝ) →
      ∃ θ : ℝ, θ < 1 ∧
        ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          δ * (-(deriv (fun z => L_S z / (ζ_S z) ^ e) (u₀ + (δ : ℂ)) /
            (L_S (u₀ + (δ : ℂ)) / (ζ_S (u₀ + (δ : ℂ))) ^ e))).re ≤ θ) ∧
    (∀ u : ℂ, (-1 / 2 : ℝ) < u.re → u.re < (3 / 2 : ℝ) → u.re ≠ (1 / 2 : ℝ) →
      ‖Λ_M u / (Λ_F u) ^ e‖ ≤ Real.exp (K * (1 + ‖u‖) ^ ρ)) ∧
    (∀ u : ℂ, u.re = (-1 / 2 : ℝ) → ‖Λ_M u / (Λ_F u) ^ e‖ ≤ M * Real.exp (A * |u.im|)) ∧
    (∀ u : ℂ, u.re = (3 / 2 : ℝ) → ‖Λ_M u / (Λ_F u) ^ e‖ ≤ M * Real.exp (A * |u.im|)) ∧
    HasOrderAtMostOneOn U {u : ℂ | (3 / 2 : ℝ) ≤ u.re} ∧
    HasOrderAtMostOneOn (fun z => L_S z / (ζ_S z) ^ e) {u : ℂ | (3 / 2 : ℝ) ≤ u.re} ∧
    HasOrderAtMostOneOn ε {u : ℂ | u.re ≤ (-1 / 2 : ℝ)} ∧
    HasOrderAtMostOneOn Cdual {u : ℂ | (3 / 2 : ℝ) ≤ u.re} ∧
    (∀ s : ℂ, s.re ≠ 1 →
      L s = (Λ_M (s - (1 / 2 : ℂ)) / (Λ_F (s - (1 / 2 : ℂ))) ^ e) *
        (A_cond : ℂ) ^ (-s / 2) * (Complex.Gammaℂ s)⁻¹ ^ n)

/-! ### Block 4 Pure Definitions (`TeX 1650–1708`) -/

/-- Weight of each of the 4 ordered interval pairs `(a, b) ∈ Fin 2 × Fin 2` for
`J = (1_I + p_*^{-1} 1_{I - 2\log p_*}) / L_0`. -/
noncomputable def intervalPairWeight (p_star : ℝ) (pair : Fin 2 × Fin 2) : ℝ :=
  (if pair.1 = 0 then (1 : ℝ) else p_star⁻¹) * (if pair.2 = 0 then (1 : ℝ) else p_star⁻¹)

/-- Sign `±1` associated to a single fair random shift bit `b : Bool`. -/
def shiftBitSign (b : Bool) : ℝ := if b then 1 else -1

/-- **Higher-Dimensional (`g > 1`) Converse-Proof Block 4 Sample Structure (`TeX 1624–1710`):**
Packages at fixed `lam ≥ 1`:
- **Converse-proof `E_hi_s = o(1)`:** `E_hi_s n ω σ ≤ err_hi_main n → 0`, while
  `(∑ q ∈ S_good n, w_good n q * B_good n q) + (∑ q ∈ S_zero n, w_zero n q * B_zero n q)` ALONE
  carries the 4-interval-pair main term `r (1 + p_*⁻¹)²`!
- **Load-bearing Section 3.4–3.5 inputs:** local quadratic form `Q_loc`, 5-setting midpoint
  `(d_first, d_mid, d_last)`, and separation-two recurrence + `I_minus, I_plus` stability inputs
  that `Block4FullClosure.rm_upper_bound_of_closure_data` actually bounds via
  `mixed_local_charge_and_midpoint_bound`, `fw_cycle_recurrence_and_stability_bound`, and
  `stability_error_tendsto_zero`! -/
structure RMUpperBoundHigherDimSample
    {E : Type} [Field E] [NumberField E] (ν : E →+* ℝ) (m r lam : ℕ) where
  α : Type
  N_seq : ℕ → ℕ
  p_star : ℕ → ℝ
  L_0 : ℕ → ℝ
  B_stab : ℕ → ℝ
  Q_res : ℕ → ℝ
  I_minus : ℕ → ℝ
  I_plus : ℕ → ℝ
  d_Y : ℝ
  C_g : ℝ
  C_B : ℝ
  err_gain : ℕ → ℝ
  err_W_base : ℕ → ℝ
  err_nef : ℕ → ℝ
  err_hi : ℕ → ℝ
  err_hi_main : ℕ → ℝ
  err_pair : ℕ → Fin 2 × Fin 2 → ℝ
  Ω_cut : ℕ → Type
  [instFinΩ : ∀ n, Fintype (Ω_cut n)]
  [instNeΩ : ∀ n, Nonempty (Ω_cut n)]
  S_good : ℕ → Finset α
  S_zero : ℕ → Finset α
  q_prime : ℕ → α → ℕ
  a_trace : ℕ → α → NumberField.RingOfIntegers E
  θ : ℕ → α → ℝ
  w_good : ℕ → α → ℝ
  w_zero : ℕ → α → ℝ
  V_loc : ℕ → Type
  [instAddV : ∀ n, AddCommGroup (V_loc n)]
  [instModV : ∀ n, Module ℝ (V_loc n)]
  Q_loc : ∀ n, QuadraticForm ℝ (V_loc n)
  d_loc : ℕ → ℕ
  ω_loc : ∀ n, Fin (d_loc n) → ℝ
  f_loc : ∀ n, Ω_cut n → ({x // x ∈ S_zero n} → Bool) → Fin (d_loc n) → V_loc n
  d_first : ∀ n, Ω_cut n → ({x // x ∈ S_zero n} → Bool) → ℝ
  d_mid : ∀ n, Ω_cut n → ({x // x ∈ S_zero n} → Bool) → ℝ
  d_last : ∀ n, Ω_cut n → ({x // x ∈ S_zero n} → Bool) → ℝ
  θ_pstar : ℕ → ℝ
  U_prev : ℕ → ℝ
  U_mid : ℕ → ℝ
  U_next : ℕ → ℝ
  gain_s : ∀ n, Ω_cut n → ({x // x ∈ S_zero n} → Bool) → Fin (N_seq n) → ℝ
  Q_good_s : ∀ n, Ω_cut n → ({x // x ∈ S_zero n} → Bool) → α → ℝ
  Q_zero_even : ∀ n, Ω_cut n → {x // x ∈ S_zero n} → ℝ
  Q_zero_odd : ∀ n, Ω_cut n → {x // x ∈ S_zero n} → ℝ
  E_hi_s : ∀ n, Ω_cut n → ({x // x ∈ S_zero n} → Bool) → ℝ
  B_good : ℕ → α → ℝ
  B_zero : ℕ → α → ℝ
  Q_pair : ℕ → Fin 2 × Fin 2 → ℝ
  hdY : 0 ≤ d_Y
  hCg : 0 ≤ C_g
  hCB : 0 ≤ C_B
  hN_top : Filter.Tendsto (fun n => (N_seq n : ℝ)) Filter.atTop Filter.atTop
  hp_top : Filter.Tendsto p_star Filter.atTop Filter.atTop
  hL_top : Filter.Tendsto L_0 Filter.atTop Filter.atTop
  hQres_top : Filter.Tendsto Q_res Filter.atTop Filter.atTop
  hegain : Filter.Tendsto err_gain Filter.atTop (nhds 0)
  heWbase : Filter.Tendsto err_W_base Filter.atTop (nhds 0)
  henef : Filter.Tendsto err_nef Filter.atTop (nhds 0)
  hehi : Filter.Tendsto err_hi Filter.atTop (nhds 0)
  hehimain : Filter.Tendsto err_hi_main Filter.atTop (nhds 0)
  hepair : ∀ pair : Fin 2 × Fin 2, Filter.Tendsto (fun n => err_pair n pair) Filter.atTop (nhds 0)
  hN_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < N_seq n
  hp_nn : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ p_star n
  hB_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < B_stab n
  hB_ub : ∀ᶠ n : ℕ in Filter.atTop, B_stab n ≤ C_B * (1 + L_0 n)
  hloc_nef : ∀ᶠ n : ℕ in Filter.atTop,
    (∀ v : V_loc n, 0 ≤ Q_loc n v) ∧
    (∀ i : Fin (d_loc n), 0 < ω_loc n i) ∧
    (∑ i : Fin (d_loc n), ω_loc n i = 1) ∧
    (∀ (ω : Ω_cut n) (σ : {x // x ∈ S_zero n} → Bool),
      (∑ i : Fin (d_loc n), (ω_loc n i)⁻¹ * Q_loc n (f_loc n ω σ i)) ≤ err_nef n ∧
      d_first n ω σ = d_last n ω σ ∧
      d_last n ω σ - 6 / Q_res n ≤ d_mid n ω σ ∧
      d_mid n ω σ ≤ d_first n ω σ + 6 / Q_res n)
  hstab : ∀ᶠ n : ℕ in Filter.atTop,
    U_next n + U_prev n = (2 * Real.cos (θ_pstar n)) • U_mid n ∧
    ‖U_mid n‖ = Real.sqrt 2 ∧
    |Real.cos (θ_pstar n)| < Real.exp (-L_0 n) ∧
    I_minus n * I_plus n ≤ C_g * (B_stab n) ^ 2 * Real.exp (L_0 n / 2)
  hgood_primes : ∀ᶠ n : ℕ in Filter.atTop,
    (S_good n).Nonempty ∧
    0 < ∑ q ∈ S_good n, w_good n q ∧
    (∀ q ∈ S_good n, 0 ≤ w_good n q) ∧
    (∀ q ∈ S_zero n, 0 ≤ w_zero n q) ∧
    (∀ q ∈ S_good n,
      5 ≤ q_prime n q ∧ a_trace n q ≠ 0 ∧
      (∀ τ : E →+* ℝ, |τ (a_trace n q : E)| ≤ 2 * Real.sqrt (q_prime n q : ℝ)) ∧
      (((q_prime n q : NumberField.RingOfIntegers E) ∣ (a_trace n q) ^ 2) →
        ((q_prime n q : NumberField.RingOfIntegers E) ∣ a_trace n q)) ∧
      2 * Real.cos (θ n q) = ν (a_trace n q : E) / Real.sqrt (q_prime n q : ℝ))
  hEhi_o1 : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (ω : Ω_cut n) (σ : {x // x ∈ S_zero n} → Bool), E_hi_s n ω σ ≤ err_hi_main n
  hWj_sample : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (ω : Ω_cut n) (σ : {x // x ∈ S_zero n} → Bool) (j : Fin (N_seq n)),
      let h_j : ℝ := (((j : ℕ) : ℝ) + 3) / (N_seq n : ℝ)
      let ξ_0 : ℝ := 4 * Real.exp (-L_0 n) / B_stab n
      let H_st : ℝ := h_j * d_Y * I_minus n
      let V_st : ℝ := h_j * d_Y * I_plus n
      let d0_st : ℝ := H_st * ξ_0 / 2
      gain_s n ω σ j ≤
        (2 * h_j) *
          ((m : ℝ) * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) +
            ((∑ q ∈ S_good n, w_good n q * Q_good_s n ω σ q) +
             (∑ q : {x // x ∈ S_zero n},
                w_zero n q.1 * (Q_zero_even n ω q + Q_zero_odd n ω q * shiftBitSign (σ q))) +
             E_hi_s n ω σ) +
            (err_W_base n + Q_loc n (∑ i : Fin (d_loc n), f_loc n ω σ i) +
              |d_mid n ω σ - d_first n ω σ| + V_st * d0_st))
  hgain_avg : ∀ᶠ n : ℕ in Filter.atTop,
    let card_tot : ℝ :=
      (Fintype.card (Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ)
    2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) * (1 + (p_star n)⁻¹) - err_gain n ≤
      card_tot⁻¹ * ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool,
        ((N_seq n : ℝ)⁻¹) * ∑ j : Fin (N_seq n), gain_s n ω σ j
  hQ_avg : ∀ᶠ n : ℕ in Filter.atTop,
    (∀ q ∈ S_good n, (∀ rat : ℚ, θ n q ≠ (rat : ℝ) * Real.pi) →
      ((Fintype.card (Ω_cut n) : ℝ) * (Fintype.card ({x // x ∈ S_zero n} → Bool) : ℝ))⁻¹ *
        ∑ ω : Ω_cut n, ∑ σ : {x // x ∈ S_zero n} → Bool, Q_good_s n ω σ q ≤ B_good n q) ∧
    (∀ q : {x // x ∈ S_zero n},
      ((Fintype.card (Ω_cut n) : ℝ))⁻¹ * ∑ ω : Ω_cut n, Q_zero_even n ω q ≤ B_zero n q.1) ∧
    ((∑ q ∈ S_good n, w_good n q * B_good n q) +
     (∑ q ∈ S_zero n, w_zero n q * B_zero n q) ≤
     (∑ pair : Fin 2 × Fin 2, intervalPairWeight (p_star n) pair * Q_pair n pair) + err_hi n) ∧
    (∀ pair : Fin 2 × Fin 2, Q_pair n pair ≤ (r : ℝ) + err_pair n pair)

/-- **Unified Block 4 Closure Data (`RMUpperBoundClosureData`, `TeX 1620–1710`):**
Replaces raw `m ≤ r` assumptions (`upper_bound_K`, `upper_bound_sigmaK`) in `PotentiallyCMSystem`
and `SelfAdjointRMSystem` with actual marking-field degree `g = [E : ℚ]`:
- `g = 1` branch with arbitrary `m ≥ 0` (`TeX 1620–1621`, `[GoelCM Prop. 2.4]`), OR
- `g > 1` branch with `RMUpperBoundHigherDimSample ν m r lam` for every `lam ≥ 1`
  (converse-proof `E_hi_s = o(1)` + load-bearing Section 3.4–3.5 local nefness, midpoint,
  stability, fair shift-bit odd-lag cancellation, Frobenius irrationality, and 4-interval-pair
  averaging). `Block4FullClosure.rm_upper_bound_of_closure_data` **PROVES `m ≤ r`**! -/
def RMUpperBoundClosureData {E : Type} [Field E] [NumberField E]
    (ν : E →+* ℝ) (g m r : ℕ) : Prop :=
  (g = 1 ∧ (1 ≤ m → ∀ lam : ℕ, 1 ≤ lam →
    ∃ (N_seq : ℕ → ℕ) (p_star err1 err2 : ℕ → ℝ),
      Filter.Tendsto (fun n => (N_seq n : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto p_star Filter.atTop Filter.atTop ∧
      Filter.Tendsto err1 Filter.atTop (nhds 0) ∧
      Filter.Tendsto err2 Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) * (1 + (p_star n)⁻¹) - err1 n ≤
          (1 + 5 / (N_seq n : ℝ)) *
            ((m : ℝ) * (((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)) +
              (r : ℝ) * (1 + (p_star n)⁻¹) ^ 2 + err2 n)))
  ∨
  (1 < g ∧ (1 ≤ m → ∀ lam : ℕ, 1 ≤ lam → Nonempty (RMUpperBoundHigherDimSample ν m r lam)))

end BSDArtinCMRM
