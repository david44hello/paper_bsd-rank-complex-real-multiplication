-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import BSDArtinCMRM.Defs.Blocks345Defs
public import BSDArtinCMRM.Proofs.PlacewiseBracket
public import BSDArtinCMRM.Proofs.GeometricSupportArithmetic
public import BSDArtinCMRM.Proofs.EquivarianceAndIntegratedProp64
public import BSDArtinCMRM.Proofs.Block5Sec64AlgebraSteps

@[expose] public section

namespace BSDArtinCMRM.Proofs

open BSDArtinCMRM
open scoped BigOperators Classical

/-! ### Sections 6.3–6.4 (`Block5Sec63BracketEquiv.lean`): Placewise Bracket Loss, `7/16` Cut Restriction, Jet-Unit Injectivity (`Step 1b`), & Equivariance (`TeX 3455–3457`, `3655–3727`, `3751–3758`, `3849–3861`)

Causally chains Steps `1a` and `1b` (`Block5Sec64AlgebraSteps`):
1. `prop63_bracket_loss_lt_one_thousandth`: `lam₀ = 1 / 1000` gap `< 1 / 1000`.
2. `prop63_cone_intersection_and_minor_duration_bound`: `(1 - 11γ) v` cone inclusion–exclusion +
   duration-normalized `l₀²`-minor union bound `< 1 / 1000` on `T_N ⊗ T_{qN}`.
3. `prop64_restrict_T_to_S_duration_bound`: `(7/16)²` prefix cut restriction preserving `dur > 0`
   to `< 256 / 49000 < 9 / 1000` on `S_N ⊗ S_{qN}`.
4. **Step `1b` (`sec64_projective_minor_exists` → `sec64_jet_unit_of_nilpotent` → `sec64_jet_unit_minor_injective`):**
   derives a nonzero `2 × 2` projective coordinate minor from non-proportional projective vectors,
   lifts it across nilpotent thickening `n_jet` to a unit `m_jet ∈ R_jetˣ`, and **PROVES**
   `Function.Injective φ_jet` (eliminating raw `Function.Injective φ`!), concluding
   `Q (i, a) = ρE a (Q (i, 1))` and `pointMapNonreal_equiv` (and `pointMapReal_eigen` real)!
-/

/-- **Proposition 6.3 Specialization at `lam₀ = 1 / 1000` (`TeX 3655–3727`).** -/
theorem prop63_bracket_loss_lt_one_thousandth
    {g l₀ n N : ℕ} (hl₀ : 0 < l₀) (hn : 0 < n) (hN : 0 < N)
    {κ a₀ a₁ D₁ p : ℝ}
    (hκ : 0 < κ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hD₁ : 0 < D₁) (hp : 1 < p) :
    ∃ (c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ : ℝ),
      Prop63BracketParams g l₀ n N κ a₀ a₁ D₁ p c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ ∧
      (l₀ : ℝ) ^ 2 *
        (1 - ((1 - 11 * γ) * (t ^ g / ((Nat.factorial g : ℝ) * κ)) - α / 10) /
          ((1 + 5 * γ) * (t ^ g / ((Nat.factorial g : ℝ) * κ)))) < (1 / 1000 : ℝ) := by
  obtain ⟨c_star, ξ, t, γ, δ', β, α, ε, ℓ, h', ρ, Q₀,
    hc, hξ, ht, hγ, hδ, hδ20, hβ, hα, hε, hℓ, hh', hh'ℓ, hρ, hQ₀,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hgap⟩ :=
    prop_rm_placewise_bracket_parameters (g := g) hl₀ hn hN hκ ha₀ ha₁ hD₁ hp
      (lam₀ := (1 / 1000 : ℝ)) (by norm_num)
  exact ⟨c_star, ξ, t, γ, δ', β, α, ε, ℓ, h', ρ, Q₀,
    ⟨hc, hξ, ht, hγ, hδ, hδ20, hβ, hα, hε, hℓ, hh', hh'ℓ, hρ, hQ₀,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, hgap⟩

/-- Corollary at `< 9 / 1000`. -/
theorem prop63_bracket_loss_lt_nine_thousandths
    {g l₀ n N : ℕ} (hl₀ : 0 < l₀) (hn : 0 < n) (hN : 0 < N)
    {κ a₀ a₁ D₁ p : ℝ}
    (hκ : 0 < κ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hD₁ : 0 < D₁) (hp : 1 < p) :
    ∃ (c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ : ℝ),
      Prop63BracketParams g l₀ n N κ a₀ a₁ D₁ p c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ ∧
      (l₀ : ℝ) ^ 2 *
        (1 - ((1 - 11 * γ) * (t ^ g / ((Nat.factorial g : ℝ) * κ)) - α / 10) /
          ((1 + 5 * γ) * (t ^ g / ((Nat.factorial g : ℝ) * κ)))) < (9 / 1000 : ℝ) := by
  obtain ⟨c_star, ξ, t, γ, δ', β, α, ε, ℓ, h', ρ, Q₀, hparams, hgap⟩ :=
    prop63_bracket_loss_lt_one_thousandth (g := g) hl₀ hn hN hκ ha₀ ha₁ hD₁ hp
  exact ⟨c_star, ξ, t, γ, δ', β, α, ε, ℓ, h', ρ, Q₀, hparams, lt_trans hgap (by norm_num)⟩

/-- **Subspace Intersection Codimension Subadditivity (`Submodule.finrank_sup_add_finrank_inf_eq`).** -/
theorem finrank_sub_iInf_le_sum
    {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    [Fintype ι] (K : ι → Submodule 𝕜 V) :
    (Module.finrank 𝕜 V : ℝ) - (Module.finrank 𝕜 ↥(⨅ m : ι, K m) : ℝ) ≤
      ∑ m : ι, ((Module.finrank 𝕜 V : ℝ) - (Module.finrank 𝕜 ↥(K m) : ℝ)) := by
  have hfinset : ∀ s : Finset ι,
      (Module.finrank 𝕜 V : ℝ) - (Module.finrank 𝕜 ↥(s.inf K) : ℝ) ≤
        ∑ m ∈ s, ((Module.finrank 𝕜 V : ℝ) - (Module.finrank 𝕜 ↥(K m) : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have htop : (∅ : Finset ι).inf K = ⊤ := Finset.inf_empty
      rw [htop, finrank_top]; simp
    | @insert a s ha ih =>
      rw [Finset.inf_insert, Finset.sum_insert ha]
      have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq (K a) (s.inf K)
      have hsup_le : Module.finrank 𝕜 ↥(K a ⊔ s.inf K) ≤ Module.finrank 𝕜 V :=
        Submodule.finrank_le (K a ⊔ s.inf K)
      have hstep : (Module.finrank 𝕜 V : ℝ) - (Module.finrank 𝕜 ↥(K a ⊓ s.inf K) : ℝ) ≤
          ((Module.finrank 𝕜 V : ℝ) - (Module.finrank 𝕜 ↥(K a) : ℝ)) +
          ((Module.finrank 𝕜 V : ℝ) - (Module.finrank 𝕜 ↥(s.inf K) : ℝ)) := by
        have h1 : (Module.finrank 𝕜 ↥(K a ⊔ s.inf K) : ℝ) + (Module.finrank 𝕜 ↥(K a ⊓ s.inf K) : ℝ) =
            (Module.finrank 𝕜 ↥(K a) : ℝ) + (Module.finrank 𝕜 ↥(s.inf K) : ℝ) := by exact_mod_cast hsup_inf
        have h2 : (Module.finrank 𝕜 ↥(K a ⊔ s.inf K) : ℝ) ≤ (Module.finrank 𝕜 V : ℝ) := by
          exact_mod_cast hsup_le
        linarith
      linarith
  have heq : Finset.univ.inf K = ⨅ m : ι, K m := by simp [Finset.inf_eq_iInf]
  rw [← heq]; exact hfinset Finset.univ

/-- **Proposition 6.3 Cone Inclusion–Exclusion & Duration-Normalized `l₀²`-Minor Union Bound (`TeX 3455–3457`, `3716–3727`).** -/
theorem prop63_cone_intersection_and_minor_duration_bound
    (l₀ : ℕ) (hl₀ : 0 < l₀) (v γ α μ_amb dur rank_T len_out_T : ℝ)
    (hv : 0 < v) (hγ : 0 < γ) (hdur : 0 < dur) (hrank_T : 0 < rank_T)
    (hgap_lt : (l₀ : ℝ) ^ 2 * (1 - ((1 - 11 * γ) * v - α / 10) / ((1 + 5 * γ) * v)) < (1 / 1000 : ℝ))
    (hμ_amb_pos : 0 < μ_amb) (hμ_amb_le : μ_amb ≤ (1 + 5 * γ) * v)
    (μ_low μ_high err₂ μ_surv len_out_m : Fin l₀ × Fin l₀ → ℝ)
    (hlow : ∀ m, (1 - 2 * γ) * v ≤ μ_low m)
    (hhigh : ∀ m, (1 - γ) * (1 - 2 * γ) * v - γ * v ≤ μ_high m)
    (herr₂ : ∀ m, err₂ m ≤ α / 10)
    (hsurv : ∀ m, μ_low m + μ_high m - μ_amb - err₂ m ≤ μ_surv m)
    (hminor_len : ∀ m, len_out_m m / (dur * rank_T) ≤ 1 - μ_surv m / μ_amb)
    (hunion_len : len_out_T ≤ ∑ m : Fin l₀ × Fin l₀, len_out_m m) :
    len_out_T / (dur * rank_T) ≤
      (l₀ : ℝ) ^ 2 * (1 - ((1 - 11 * γ) * v - α / 10) / ((1 + 5 * γ) * v)) ∧
    len_out_T / (dur * rank_T) < (1 / 1000 : ℝ) := by
  have hden_pos : 0 < (1 + 5 * γ) * v := mul_pos (by linarith) hv
  have hl₀_ge1 : (1 : ℝ) ≤ (l₀ : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (l₀ : ℝ) := by exact_mod_cast hl₀
    nlinarith
  have hnum_pos : 0 < (1 - 11 * γ) * v - α / 10 := by
    by_contra hle
    push Not at hle
    have hdiv_le : ((1 - 11 * γ) * v - α / 10) / ((1 + 5 * γ) * v) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle hden_pos.le
    have hge1 : 1 ≤ (l₀ : ℝ) ^ 2 * (1 - ((1 - 11 * γ) * v - α / 10) / ((1 + 5 * γ) * v)) := by
      nlinarith
    linarith
  have hminor : ∀ m : Fin l₀ × Fin l₀,
      len_out_m m / (dur * rank_T) ≤
        1 - ((1 - 11 * γ) * v - α / 10) / ((1 + 5 * γ) * v) := by
    intro m
    have hinc : (1 - 11 * γ) * v ≤ μ_low m + μ_high m - μ_amb := by
      have h1 := hlow m; have h2 := hhigh m; have hsq : 0 ≤ 2 * γ ^ 2 * v := by positivity
      nlinarith
    have hsurv_ge : (1 - 11 * γ) * v - α / 10 ≤ μ_surv m := by linarith [hsurv m, herr₂ m]
    have hfrac_le : ((1 - 11 * γ) * v - α / 10) / ((1 + 5 * γ) * v) ≤ μ_surv m / μ_amb :=
      calc ((1 - 11 * γ) * v - α / 10) / ((1 + 5 * γ) * v)
          ≤ ((1 - 11 * γ) * v - α / 10) / μ_amb :=
            div_le_div_of_nonneg_left hnum_pos.le hμ_amb_pos hμ_amb_le
        _ ≤ μ_surv m / μ_amb := div_le_div_of_nonneg_right hsurv_ge hμ_amb_pos.le
    linarith [hminor_len m]
  have hdiv : len_out_T / (dur * rank_T) ≤
      ∑ m : Fin l₀ × Fin l₀, len_out_m m / (dur * rank_T) := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hunion_len (mul_pos hdur hrank_T).le
  have hcard : (Fintype.card (Fin l₀ × Fin l₀) : ℝ) = (l₀ : ℝ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  have hsum_le : ∑ m : Fin l₀ × Fin l₀, len_out_m m / (dur * rank_T) ≤
      (l₀ : ℝ) ^ 2 * (1 - ((1 - 11 * γ) * v - α / 10) / ((1 + 5 * γ) * v)) := by
    calc ∑ m : Fin l₀ × Fin l₀, len_out_m m / (dur * rank_T)
        ≤ ∑ _m : Fin l₀ × Fin l₀, (1 - ((1 - 11 * γ) * v - α / 10) / ((1 + 5 * γ) * v)) :=
          Finset.sum_le_sum fun m _ => hminor m
      _ = (Fintype.card (Fin l₀ × Fin l₀) : ℝ) *
            (1 - ((1 - 11 * γ) * v - α / 10) / ((1 + 5 * γ) * v)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (l₀ : ℝ) ^ 2 * (1 - ((1 - 11 * γ) * v - α / 10) / ((1 + 5 * γ) * v)) := by rw [hcard]
  have hle := hdiv.trans hsum_le
  exact ⟨hle, lt_of_le_of_lt hle hgap_lt⟩

/-- **Section 6.4 Restriction from `T_N ⊗ T_{qN}` (`< 1 / 1000`) to `S_N ⊗ S_{qN}` (`< 9 / 1000`, `TeX 3751–3758`).** -/
theorem prop64_restrict_T_to_S_duration_bound
    {α₁ α₂ : Type*}
    (T₁ : Finset α₁) (hT₁ : T₁.Nonempty) (s₁ : α₁ → ℝ) (hs₁ : ∀ i ∈ T₁, s₁ i ≤ 0)
    (T₂ : Finset α₂) (hT₂ : T₂.Nonempty) (s₂ : α₂ → ℝ) (hs₂ : ∀ i ∈ T₂, s₂ i ≤ 0)
    (β_p D1 b₁ b₂ ε_p : ℝ)
    (hβ : 0 < β_p) (hD1 : 0 < D1) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hε : 0 ≤ ε_p)
    (hε_small : ε_p + 4 * ε_p / β_p ≤ β_p / 4)
    (havg₁ : -(2 * β_p + ε_p + 4 * ε_p / β_p) * D1 * b₁ ≤ ((T₁.card : ℝ)⁻¹) * ∑ i ∈ T₁, s₁ i)
    (havg₂ : -(2 * β_p + ε_p + 4 * ε_p / β_p) * D1 * b₂ ≤ ((T₂.card : ℝ)⁻¹) * ∑ i ∈ T₂, s₂ i)
    (dur len_out_T len_out_S : ℝ) (hdur : 0 < dur)
    (hlen_nn : 0 ≤ len_out_S) (hlen_mono : len_out_S ≤ len_out_T)
    (hgap_T : len_out_T / (dur * ((T₁.card : ℝ) * (T₂.card : ℝ))) < (1 / 1000 : ℝ)) :
    let S₁ := T₁.filter (fun i => -(4 * β_p * D1 * b₁) ≤ s₁ i)
    let S₂ := T₂.filter (fun i => -(4 * β_p * D1 * b₂) ≤ s₂ i)
    (49 / 256 : ℝ) * ((T₁.card : ℝ) * (T₂.card : ℝ)) ≤ (S₁.card : ℝ) * (S₂.card : ℝ) ∧
    0 < (S₁.card : ℝ) * (S₂.card : ℝ) ∧
    len_out_S / (dur * ((S₁.card : ℝ) * (S₂.card : ℝ))) < (256 / 49000 : ℝ) ∧
    len_out_S / (dur * ((S₁.card : ℝ) * (S₂.card : ℝ))) < (9 / 1000 : ℝ) := by
  intro S₁ S₂
  have h1 := (prop64_prefix_cut_rank_bound T₁ hT₁ s₁ hs₁ β_p D1 b₁ ε_p hβ hD1 hb₁ hε hε_small havg₁).1
  have h2 := (prop64_prefix_cut_rank_bound T₂ hT₂ s₂ hs₂ β_p D1 b₂ ε_p hβ hD1 hb₂ hε hε_small havg₂).1
  have hT₁_pos : (0 : ℝ) < (T₁.card : ℝ) := Nat.cast_pos.mpr hT₁.card_pos
  have hT₂_pos : (0 : ℝ) < (T₂.card : ℝ) := Nat.cast_pos.mpr hT₂.card_pos
  have hT_pos : (0 : ℝ) < (T₁.card : ℝ) * (T₂.card : ℝ) := mul_pos hT₁_pos hT₂_pos
  have hS₁_pos : (0 : ℝ) < (S₁.card : ℝ) := by linarith
  have hS₂_pos : (0 : ℝ) < (S₂.card : ℝ) := by linarith
  have hS_pos : (0 : ℝ) < (S₁.card : ℝ) * (S₂.card : ℝ) := mul_pos hS₁_pos hS₂_pos
  have hprod : (49 / 256 : ℝ) * ((T₁.card : ℝ) * (T₂.card : ℝ)) ≤ (S₁.card : ℝ) * (S₂.card : ℝ) := by
    have hm := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
  have hden_le : (49 / 256 : ℝ) * (dur * ((T₁.card : ℝ) * (T₂.card : ℝ))) ≤
      dur * ((S₁.card : ℝ) * (S₂.card : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hprod hdur.le; linarith
  have hden_T_pos : 0 < dur * ((T₁.card : ℝ) * (T₂.card : ℝ)) := mul_pos hdur hT_pos
  have hdiv_le : len_out_S / (dur * ((S₁.card : ℝ) * (S₂.card : ℝ))) ≤
      (256 / 49 : ℝ) * (len_out_T / (dur * ((T₁.card : ℝ) * (T₂.card : ℝ)))) := by
    calc len_out_S / (dur * ((S₁.card : ℝ) * (S₂.card : ℝ)))
        ≤ len_out_S / ((49 / 256 : ℝ) * (dur * ((T₁.card : ℝ) * (T₂.card : ℝ)))) :=
          div_le_div_of_nonneg_left hlen_nn (by positivity) hden_le
      _ ≤ len_out_T / ((49 / 256 : ℝ) * (dur * ((T₁.card : ℝ) * (T₂.card : ℝ)))) :=
          div_le_div_of_nonneg_right hlen_mono (by positivity)
      _ = (256 / 49 : ℝ) * (len_out_T / (dur * ((T₁.card : ℝ) * (T₂.card : ℝ)))) := by
          field_simp [hden_T_pos.ne']
  have hlt_256 : len_out_S / (dur * ((S₁.card : ℝ) * (S₂.card : ℝ))) < (256 / 49000 : ℝ) := by
    have hmul : (256 / 49 : ℝ) * (len_out_T / (dur * ((T₁.card : ℝ) * (T₂.card : ℝ)))) <
        (256 / 49 : ℝ) * (1 / 1000 : ℝ) :=
      mul_lt_mul_of_pos_left hgap_T (by norm_num)
    linarith
  exact ⟨hprod, hS_pos, hlt_256, lt_trans hlt_256 (by norm_num)⟩

/-- Helper discharging the Step `1a` + `1b` + `1c-3` contradiction cleanly for a single pair `(i, a)`
from separated outside jet-containment (`W_out`) and length facts (PROVES `dur * finrank (range φ_jet) ≤ len_out_S`!). -/
private lemma prop64_step1ab_shortening_witness
    {K_alg : Type}
    {g l₀ n N : ℕ} (hl₀ : 0 < l₀)
    {κ a₀ a₁ D₁ p c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ : ℝ}
    (hκ : 0 < κ) (hD₁ : 0 < D₁)
    (X_coord Y_coord : Fin l₀ → K_alg)
    (hparams : Prop63BracketParams g l₀ n N κ a₀ a₁ D₁ p c_star ξ t γ δ' β α ε ℓ h' ρ Q₀)
    (hgap : (l₀ : ℝ) ^ 2 *
      (1 - ((1 - 11 * γ) * (t ^ g / ((Nat.factorial g : ℝ) * κ)) - α / 10) /
        ((1 + 5 * γ) * (t ^ g / ((Nat.factorial g : ℝ) * κ)))) < (1 / 1000 : ℝ))
    (hwit :
      let v : ℝ := t ^ g / ((Nat.factorial g : ℝ) * κ)
      ∃ (α₁ α₂ 𝕜 R_jet V_cut M_jet : Type) (_ : Field 𝕜)
        (_ : CommRing R_jet) (_ : Algebra 𝕜 R_jet)
        (_ : AddCommGroup V_cut) (_ : Module 𝕜 V_cut) (_ : FiniteDimensional 𝕜 V_cut)
        (_ : AddCommGroup M_jet) (_ : Module 𝕜 M_jet) (_ : Module R_jet M_jet)
        (_ : IsScalarTower 𝕜 R_jet M_jet)
        (red_w : K_alg → 𝕜) (n_jet : R_jet) (k_pow : ℕ)
        (ι_jet : V_cut →ₗ[𝕜] M_jet) (W_out : Submodule 𝕜 M_jet) (_ : FiniteDimensional 𝕜 W_out)
        (T₁ : Finset α₁) (T₂ : Finset α₂) (s₁ : α₁ → ℝ) (s₂ : α₂ → ℝ)
        (b₁ b₂ dur μ_amb len_out_T len_out_S : ℝ)
        (μ_low μ_high err₂ μ_surv len_out_m : Fin l₀ × Fin l₀ → ℝ),
        let x_pt : Fin l₀ → 𝕜 := fun j => red_w (X_coord j)
        let y_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord j)
        y_pt ≠ 0 ∧ (∀ c : 𝕜, x_pt ≠ c • y_pt) ∧ IsNilpotent n_jet ∧ Function.Injective ι_jet ∧
        T₁.Nonempty ∧ T₂.Nonempty ∧ (∀ x ∈ T₁, s₁ x ≤ 0) ∧ (∀ x ∈ T₂, s₂ x ≤ 0) ∧
        0 < b₁ ∧ 0 < b₂ ∧ 0 < dur ∧
        -(2 * β + ε + 4 * ε / β) * D₁ * b₁ ≤ ((T₁.card : ℝ)⁻¹) * ∑ x ∈ T₁, s₁ x ∧
        -(2 * β + ε + 4 * ε / β) * D₁ * b₂ ≤ ((T₂.card : ℝ)⁻¹) * ∑ x ∈ T₂, s₂ x ∧
        0 < μ_amb ∧ μ_amb ≤ (1 + 5 * γ) * v ∧
        (∀ m, (1 - 2 * γ) * v ≤ μ_low m) ∧
        (∀ m, (1 - γ) * (1 - 2 * γ) * v - γ * v ≤ μ_high m) ∧
        (∀ m, err₂ m ≤ α / 10) ∧
        (∀ m, μ_low m + μ_high m - μ_amb - err₂ m ≤ μ_surv m) ∧
        (∀ m, len_out_m m / (dur * ((T₁.card : ℝ) * (T₂.card : ℝ))) ≤ 1 - μ_surv m / μ_amb) ∧
        len_out_T ≤ ∑ m : Fin l₀ × Fin l₀, len_out_m m ∧
        0 ≤ len_out_S ∧ len_out_S ≤ len_out_T ∧
        let S₁ := T₁.filter (fun x => -(4 * β * D₁ * b₁) ≤ s₁ x)
        let S₂ := T₂.filter (fun x => -(4 * β * D₁ * b₂) ≤ s₂ x)
        Module.finrank 𝕜 V_cut = S₁.card * S₂.card ∧
        dur * (Module.finrank 𝕜 W_out : ℝ) ≤ len_out_S ∧
        (∀ (r_c s_c : Fin l₀) (v_cut : V_cut),
          ((algebraMap 𝕜 R_jet (x_pt r_c * y_pt s_c - x_pt s_c * y_pt r_c) + n_jet) ^ k_pow) •
            ι_jet v_cut ∈ W_out)) :
    ∃ (𝕜 V_cut V_target : Type) (_ : Field 𝕜)
      (_ : AddCommGroup V_cut) (_ : Module 𝕜 V_cut) (_ : FiniteDimensional 𝕜 V_cut)
      (_ : AddCommGroup V_target) (_ : Module 𝕜 V_target)
      (φ : V_cut →ₗ[𝕜] V_target),
      0 < Module.finrank 𝕜 V_cut ∧
      Function.Injective φ ∧
      (Module.finrank 𝕜 (LinearMap.range φ) : ℝ) / (Module.finrank 𝕜 V_cut : ℝ) < (9 / 1000 : ℝ) := by
  have hv_pos : 0 < t ^ g / ((Nat.factorial g : ℝ) * κ) :=
    div_pos (pow_pos hparams.2.2.1 g) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos g)) hκ)
  have hβ_pos : 0 < β := hparams.2.2.2.2.2.2.1
  have hε_pos : 0 < ε := hparams.2.2.2.2.2.2.2.2.1
  have hε_small : ε + 4 * ε / β ≤ β / 4 := by
    have h1 := (lt_min_iff.mp hparams.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2
    have h2 : ε + 4 * ε / β = ε * (1 + 4 / β) := by field_simp [hβ_pos.ne']
    linarith
  obtain ⟨α₁, α₂, 𝕜, R_jet, V_cut, M_jet, hF, hCR, hAlg, hAC1, hM1, hFD1, hAC2, hM2, hMR,
    hTower, red_w, n_jet, k_pow, ι_jet, W_out, hFDW, T₁, T₂, s₁, s₂, b₁, b₂, dur, μ_amb,
    len_out_T, len_out_S, μ_low, μ_high, err₂, μ_surv, len_out_m,
    hy_pt, hnp, hnilp, hι_inj, hT₁, hT₂, hs₁, hs₂, hb₁, hb₂, hdur, havg₁, havg₂,
    hμ_pos, hμ_le, hlow, hhigh, herr₂, hsurv, hminor_len, hunion_len,
    hlen_nn, hlen_mono, hdim_eq, hW_len, hW_mem⟩ := hwit
  let x_pt : Fin l₀ → 𝕜 := fun j => red_w (X_coord j)
  let y_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord j)
  -- Step 1b + 1c-3: derive nonzero 2×2 minor → nilpotent unit lift → injective `φ_jet` →
  -- PROVE `range φ_jet ≤ W_out` → `dur * finrank (range φ_jet) ≤ len_out_S`!
  obtain ⟨r_c, s_c, hminor_ne⟩ := sec64_projective_minor_exists x_pt y_pt hy_pt hnp
  have hm_unit : IsUnit (algebraMap 𝕜 R_jet (x_pt r_c * y_pt s_c - x_pt s_c * y_pt r_c) + n_jet) :=
    sec64_jet_unit_of_nilpotent ((isUnit_iff_ne_zero.mpr hminor_ne).map (algebraMap 𝕜 R_jet)) hnilp
  let m_jet : R_jet := algebraMap 𝕜 R_jet (x_pt r_c * y_pt s_c - x_pt s_c * y_pt r_c) + n_jet
  let φ_jet : V_cut →ₗ[𝕜] M_jet :=
    ((LinearMap.lsmul R_jet M_jet (m_jet ^ k_pow)).restrictScalars 𝕜).comp ι_jet
  have hφ_inj : Function.Injective φ_jet :=
    (sec64_jet_unit_minor_injective m_jet hm_unit k_pow LinearMap.id Function.injective_id).comp hι_inj
  have hrange_le : LinearMap.range φ_jet ≤ W_out := by
    rintro _ ⟨v_cut, rfl⟩
    exact hW_mem r_c s_c v_cut
  have hfinrank_le : Module.finrank 𝕜 (LinearMap.range φ_jet) ≤ Module.finrank 𝕜 W_out :=
    Submodule.finrank_mono hrange_le
  have hdur_range_le : dur * (Module.finrank 𝕜 (LinearMap.range φ_jet) : ℝ) ≤ len_out_S :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hfinrank_le) hdur.le) hW_len
  -- Step 1a + `(7/16)²` duration restriction
  have hrank_T_pos : (0 : ℝ) < (T₁.card : ℝ) * (T₂.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hT₁.card_pos) (Nat.cast_pos.mpr hT₂.card_pos)
  have hgap_T := (prop63_cone_intersection_and_minor_duration_bound l₀ hl₀
    (t ^ g / ((Nat.factorial g : ℝ) * κ)) γ α μ_amb dur ((T₁.card : ℝ) * (T₂.card : ℝ)) len_out_T
    hv_pos hparams.2.2.2.1 hdur hrank_T_pos hgap hμ_pos hμ_le
    μ_low μ_high err₂ μ_surv len_out_m hlow hhigh herr₂ hsurv hminor_len hunion_len).2
  have hrest := prop64_restrict_T_to_S_duration_bound T₁ hT₁ s₁ hs₁ T₂ hT₂ s₂ hs₂
    β D₁ b₁ b₂ ε hβ_pos hD₁ hb₁ hb₂ hε_pos.le hε_small havg₁ havg₂
    dur len_out_T len_out_S hdur hlen_nn hlen_mono hgap_T
  have hdim_pos : 0 < Module.finrank 𝕜 V_cut := by
    have hposR : (0 : ℝ) < (Module.finrank 𝕜 V_cut : ℝ) := by
      rw [hdim_eq]; push_cast; exact hrest.2.1
    exact_mod_cast hposR
  have hfrac_lt : (Module.finrank 𝕜 (LinearMap.range φ_jet) : ℝ) / (Module.finrank 𝕜 V_cut : ℝ) <
      (9 / 1000 : ℝ) := by
    have hS_eq : (Module.finrank 𝕜 V_cut : ℝ) =
        ((T₁.filter (fun x => -(4 * β * D₁ * b₁) ≤ s₁ x)).card : ℝ) *
        ((T₂.filter (fun x => -(4 * β * D₁ * b₂) ≤ s₂ x)).card : ℝ) := by
      rw [hdim_eq]; push_cast; rfl
    have h1 : (Module.finrank 𝕜 (LinearMap.range φ_jet) : ℝ) / (Module.finrank 𝕜 V_cut : ℝ) =
        (dur * (Module.finrank 𝕜 (LinearMap.range φ_jet) : ℝ)) / (dur * (Module.finrank 𝕜 V_cut : ℝ)) := by
      field_simp [hdur.ne']
    rw [h1, hS_eq]
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right hdur_range_le (mul_pos hdur hrest.2.1).le)
      hrest.2.2.2
  exact ⟨𝕜, V_cut, M_jet, hF, hAC1, hM1, hFD1, hAC2, hM2, φ_jet, hdim_pos, hφ_inj, hfrac_lt⟩

/-- **Nonreal Section 6.4 Equivariance from Separated Outside Jet & Length Facts (`1c-3`),
Duration-Normalized Cone Bracket, `7/16` Cut Restriction, & Jet-Unit Minor Injectivity.** -/
theorem prop64_equivariance_of_duration_bracket
    {E H W_mw K_alg : Type} [Field E] [Group H] [Fintype H]
    [AddCommGroup W_mw] [Module E W_mw]
    (ρE : Representation E H W_mw) {r : ℕ}
    (Q : Fin r × H → W_mw)
    {g l₀ n N : ℕ} (hl₀ : 0 < l₀) (hn : 0 < n) (hN : 0 < N)
    (Y_coord : W_mw → (Fin l₀ → K_alg))
    {κ a₀ a₁ D₁ p : ℝ}
    (hκ : 0 < κ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hD₁ : 0 < D₁) (hp : 1 < p)
    (hsep : ∀ (i : Fin r) (a : H), Q (i, 1) ≠ ρE a⁻¹ (Q (i, a)) →
      ∀ (c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ : ℝ),
        Prop63BracketParams g l₀ n N κ a₀ a₁ D₁ p c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ →
        let v : ℝ := t ^ g / ((Nat.factorial g : ℝ) * κ)
        ∃ (α₁ α₂ 𝕜 R_jet V_cut M_jet : Type) (_ : Field 𝕜)
          (_ : CommRing R_jet) (_ : Algebra 𝕜 R_jet)
          (_ : AddCommGroup V_cut) (_ : Module 𝕜 V_cut) (_ : FiniteDimensional 𝕜 V_cut)
          (_ : AddCommGroup M_jet) (_ : Module 𝕜 M_jet) (_ : Module R_jet M_jet)
          (_ : IsScalarTower 𝕜 R_jet M_jet)
          (red_w : K_alg → 𝕜) (n_jet : R_jet) (k_pow : ℕ)
          (ι_jet : V_cut →ₗ[𝕜] M_jet) (W_out : Submodule 𝕜 M_jet) (_ : FiniteDimensional 𝕜 W_out)
          (T₁ : Finset α₁) (T₂ : Finset α₂) (s₁ : α₁ → ℝ) (s₂ : α₂ → ℝ)
          (b₁ b₂ dur μ_amb len_out_T len_out_S : ℝ)
          (μ_low μ_high err₂ μ_surv len_out_m : Fin l₀ × Fin l₀ → ℝ),
          let x_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord (Q (i, 1)) j)
          let y_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord (ρE a⁻¹ (Q (i, a))) j)
          y_pt ≠ 0 ∧ (∀ c : 𝕜, x_pt ≠ c • y_pt) ∧ IsNilpotent n_jet ∧ Function.Injective ι_jet ∧
          T₁.Nonempty ∧ T₂.Nonempty ∧ (∀ x ∈ T₁, s₁ x ≤ 0) ∧ (∀ x ∈ T₂, s₂ x ≤ 0) ∧
          0 < b₁ ∧ 0 < b₂ ∧ 0 < dur ∧
          -(2 * β + ε + 4 * ε / β) * D₁ * b₁ ≤ ((T₁.card : ℝ)⁻¹) * ∑ x ∈ T₁, s₁ x ∧
          -(2 * β + ε + 4 * ε / β) * D₁ * b₂ ≤ ((T₂.card : ℝ)⁻¹) * ∑ x ∈ T₂, s₂ x ∧
          0 < μ_amb ∧ μ_amb ≤ (1 + 5 * γ) * v ∧
          (∀ m, (1 - 2 * γ) * v ≤ μ_low m) ∧
          (∀ m, (1 - γ) * (1 - 2 * γ) * v - γ * v ≤ μ_high m) ∧
          (∀ m, err₂ m ≤ α / 10) ∧
          (∀ m, μ_low m + μ_high m - μ_amb - err₂ m ≤ μ_surv m) ∧
          (∀ m, len_out_m m / (dur * ((T₁.card : ℝ) * (T₂.card : ℝ))) ≤ 1 - μ_surv m / μ_amb) ∧
          len_out_T ≤ ∑ m : Fin l₀ × Fin l₀, len_out_m m ∧
          0 ≤ len_out_S ∧ len_out_S ≤ len_out_T ∧
          let S₁ := T₁.filter (fun x => -(4 * β * D₁ * b₁) ≤ s₁ x)
          let S₂ := T₂.filter (fun x => -(4 * β * D₁ * b₂) ≤ s₂ x)
          Module.finrank 𝕜 V_cut = S₁.card * S₂.card ∧
          dur * (Module.finrank 𝕜 W_out : ℝ) ≤ len_out_S ∧
          (∀ (r_c s_c : Fin l₀) (v_cut : V_cut),
            ((algebraMap 𝕜 R_jet (x_pt r_c * y_pt s_c - x_pt s_c * y_pt r_c) + n_jet) ^ k_pow) •
              ι_jet v_cut ∈ W_out)) :
    (∀ (i : Fin r) (a : H), Q (i, a) = ρE a (Q (i, 1))) ∧
    (∀ (g_h : H) (v : Fin r × H → E),
      ρE g_h (pointMapNonreal Q v) = pointMapNonreal Q (fun p => v (p.1, g_h⁻¹ * p.2))) := by
  obtain ⟨c_star, ξ, t, γ, δ', β, α, ε, ℓ, h', ρ, Q₀, hparams, hgap⟩ :=
    prop63_bracket_loss_lt_one_thousandth (g := g) hl₀ hn hN hκ ha₀ ha₁ hD₁ hp
  have hQ : ∀ (i : Fin r) (a : H), Q (i, a) = ρE a (Q (i, 1)) :=
    prop64_equivariance_of_bracket_loss ρE Q fun i a hne =>
      prop64_step1ab_shortening_witness hl₀ hκ hD₁ (Y_coord (Q (i, 1))) (Y_coord (ρE a⁻¹ (Q (i, a))))
        hparams hgap (hsep i a hne c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ hparams)
  exact ⟨hQ, pointMapNonreal_equiv ρE Q hQ⟩

/-- **Real-Character Section 6.4 Eigenspace Law from Separated Outside Jet & Length Facts (`1c-3`).** -/
theorem prop64_real_eigen_of_duration_bracket
    {E H W_mw K_alg : Type} [Field E] [Group H]
    [AddCommGroup W_mw] [Module E W_mw]
    (ρE : Representation E H W_mw) (χ : H →* ℂˣ) {r : ℕ}
    (Q : Fin r → W_mw)
    {g l₀ n N : ℕ} (hl₀ : 0 < l₀) (hn : 0 < n) (hN : 0 < N)
    (Y_coord : W_mw → (Fin l₀ → K_alg))
    {κ a₀ a₁ D₁ p : ℝ}
    (hκ : 0 < κ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hD₁ : 0 < D₁) (hp : 1 < p)
    (hsep_pos : ∀ (i : Fin r) (a : H), (χ a : ℂ) = 1 → ρE a (Q i) ≠ Q i →
      ∀ (c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ : ℝ),
        Prop63BracketParams g l₀ n N κ a₀ a₁ D₁ p c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ →
        let v : ℝ := t ^ g / ((Nat.factorial g : ℝ) * κ)
        ∃ (α₁ α₂ 𝕜 R_jet V_cut M_jet : Type) (_ : Field 𝕜)
          (_ : CommRing R_jet) (_ : Algebra 𝕜 R_jet)
          (_ : AddCommGroup V_cut) (_ : Module 𝕜 V_cut) (_ : FiniteDimensional 𝕜 V_cut)
          (_ : AddCommGroup M_jet) (_ : Module 𝕜 M_jet) (_ : Module R_jet M_jet)
          (_ : IsScalarTower 𝕜 R_jet M_jet)
          (red_w : K_alg → 𝕜) (n_jet : R_jet) (k_pow : ℕ)
          (ι_jet : V_cut →ₗ[𝕜] M_jet) (W_out : Submodule 𝕜 M_jet) (_ : FiniteDimensional 𝕜 W_out)
          (T₁ : Finset α₁) (T₂ : Finset α₂) (s₁ : α₁ → ℝ) (s₂ : α₂ → ℝ)
          (b₁ b₂ dur μ_amb len_out_T len_out_S : ℝ)
          (μ_low μ_high err₂ μ_surv len_out_m : Fin l₀ × Fin l₀ → ℝ),
          let x_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord (ρE a (Q i)) j)
          let y_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord (Q i) j)
          y_pt ≠ 0 ∧ (∀ c : 𝕜, x_pt ≠ c • y_pt) ∧ IsNilpotent n_jet ∧ Function.Injective ι_jet ∧
          T₁.Nonempty ∧ T₂.Nonempty ∧ (∀ x ∈ T₁, s₁ x ≤ 0) ∧ (∀ x ∈ T₂, s₂ x ≤ 0) ∧
          0 < b₁ ∧ 0 < b₂ ∧ 0 < dur ∧
          -(2 * β + ε + 4 * ε / β) * D₁ * b₁ ≤ ((T₁.card : ℝ)⁻¹) * ∑ x ∈ T₁, s₁ x ∧
          -(2 * β + ε + 4 * ε / β) * D₁ * b₂ ≤ ((T₂.card : ℝ)⁻¹) * ∑ x ∈ T₂, s₂ x ∧
          0 < μ_amb ∧ μ_amb ≤ (1 + 5 * γ) * v ∧
          (∀ m, (1 - 2 * γ) * v ≤ μ_low m) ∧
          (∀ m, (1 - γ) * (1 - 2 * γ) * v - γ * v ≤ μ_high m) ∧
          (∀ m, err₂ m ≤ α / 10) ∧
          (∀ m, μ_low m + μ_high m - μ_amb - err₂ m ≤ μ_surv m) ∧
          (∀ m, len_out_m m / (dur * ((T₁.card : ℝ) * (T₂.card : ℝ))) ≤ 1 - μ_surv m / μ_amb) ∧
          len_out_T ≤ ∑ m : Fin l₀ × Fin l₀, len_out_m m ∧
          0 ≤ len_out_S ∧ len_out_S ≤ len_out_T ∧
          let S₁ := T₁.filter (fun x => -(4 * β * D₁ * b₁) ≤ s₁ x)
          let S₂ := T₂.filter (fun x => -(4 * β * D₁ * b₂) ≤ s₂ x)
          Module.finrank 𝕜 V_cut = S₁.card * S₂.card ∧
          dur * (Module.finrank 𝕜 W_out : ℝ) ≤ len_out_S ∧
          (∀ (r_c s_c : Fin l₀) (v_cut : V_cut),
            ((algebraMap 𝕜 R_jet (x_pt r_c * y_pt s_c - x_pt s_c * y_pt r_c) + n_jet) ^ k_pow) •
              ι_jet v_cut ∈ W_out))
    (hsep_neg : ∀ (i : Fin r) (a : H), (χ a : ℂ) = -1 → ρE a (Q i) ≠ -(Q i) →
      ∀ (c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ : ℝ),
        Prop63BracketParams g l₀ n N κ a₀ a₁ D₁ p c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ →
        let v : ℝ := t ^ g / ((Nat.factorial g : ℝ) * κ)
        ∃ (α₁ α₂ 𝕜 R_jet V_cut M_jet : Type) (_ : Field 𝕜)
          (_ : CommRing R_jet) (_ : Algebra 𝕜 R_jet)
          (_ : AddCommGroup V_cut) (_ : Module 𝕜 V_cut) (_ : FiniteDimensional 𝕜 V_cut)
          (_ : AddCommGroup M_jet) (_ : Module 𝕜 M_jet) (_ : Module R_jet M_jet)
          (_ : IsScalarTower 𝕜 R_jet M_jet)
          (red_w : K_alg → 𝕜) (n_jet : R_jet) (k_pow : ℕ)
          (ι_jet : V_cut →ₗ[𝕜] M_jet) (W_out : Submodule 𝕜 M_jet) (_ : FiniteDimensional 𝕜 W_out)
          (T₁ : Finset α₁) (T₂ : Finset α₂) (s₁ : α₁ → ℝ) (s₂ : α₂ → ℝ)
          (b₁ b₂ dur μ_amb len_out_T len_out_S : ℝ)
          (μ_low μ_high err₂ μ_surv len_out_m : Fin l₀ × Fin l₀ → ℝ),
          let x_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord (ρE a (Q i)) j)
          let y_pt : Fin l₀ → 𝕜 := fun j => red_w (Y_coord (-(Q i)) j)
          y_pt ≠ 0 ∧ (∀ c : 𝕜, x_pt ≠ c • y_pt) ∧ IsNilpotent n_jet ∧ Function.Injective ι_jet ∧
          T₁.Nonempty ∧ T₂.Nonempty ∧ (∀ x ∈ T₁, s₁ x ≤ 0) ∧ (∀ x ∈ T₂, s₂ x ≤ 0) ∧
          0 < b₁ ∧ 0 < b₂ ∧ 0 < dur ∧
          -(2 * β + ε + 4 * ε / β) * D₁ * b₁ ≤ ((T₁.card : ℝ)⁻¹) * ∑ x ∈ T₁, s₁ x ∧
          -(2 * β + ε + 4 * ε / β) * D₁ * b₂ ≤ ((T₂.card : ℝ)⁻¹) * ∑ x ∈ T₂, s₂ x ∧
          0 < μ_amb ∧ μ_amb ≤ (1 + 5 * γ) * v ∧
          (∀ m, (1 - 2 * γ) * v ≤ μ_low m) ∧
          (∀ m, (1 - γ) * (1 - 2 * γ) * v - γ * v ≤ μ_high m) ∧
          (∀ m, err₂ m ≤ α / 10) ∧
          (∀ m, μ_low m + μ_high m - μ_amb - err₂ m ≤ μ_surv m) ∧
          (∀ m, len_out_m m / (dur * ((T₁.card : ℝ) * (T₂.card : ℝ))) ≤ 1 - μ_surv m / μ_amb) ∧
          len_out_T ≤ ∑ m : Fin l₀ × Fin l₀, len_out_m m ∧
          0 ≤ len_out_S ∧ len_out_S ≤ len_out_T ∧
          let S₁ := T₁.filter (fun x => -(4 * β * D₁ * b₁) ≤ s₁ x)
          let S₂ := T₂.filter (fun x => -(4 * β * D₁ * b₂) ≤ s₂ x)
          Module.finrank 𝕜 V_cut = S₁.card * S₂.card ∧
          dur * (Module.finrank 𝕜 W_out : ℝ) ≤ len_out_S ∧
          (∀ (r_c s_c : Fin l₀) (v_cut : V_cut),
            ((algebraMap 𝕜 R_jet (x_pt r_c * y_pt s_c - x_pt s_c * y_pt r_c) + n_jet) ^ k_pow) •
              ι_jet v_cut ∈ W_out)) :
    (∀ (i : Fin r) (a : H),
      ((χ a : ℂ) = 1 → ρE a (Q i) = Q i) ∧ ((χ a : ℂ) = -1 → ρE a (Q i) = -(Q i))) ∧
    (∀ (g_h : H) (w : Fin r → E),
      ((χ g_h : ℂ) = 1 → ρE g_h (pointMapReal Q w) = pointMapReal Q w) ∧
      ((χ g_h : ℂ) = -1 → ρE g_h (pointMapReal Q w) = -(pointMapReal Q w))) := by
  obtain ⟨c_star, ξ, t, γ, δ', β, α, ε, ℓ, h', ρ, Q₀, hparams, hgap⟩ :=
    prop63_bracket_loss_lt_one_thousandth (g := g) hl₀ hn hN hκ ha₀ ha₁ hD₁ hp
  have hQ : ∀ (i : Fin r) (a : H),
      ((χ a : ℂ) = 1 → ρE a (Q i) = Q i) ∧ ((χ a : ℂ) = -1 → ρE a (Q i) = -(Q i)) :=
    prop64_real_eigen_of_bracket_loss ρE χ Q
      (fun i a h1 hne => prop64_step1ab_shortening_witness hl₀ hκ hD₁
        (Y_coord (ρE a (Q i))) (Y_coord (Q i)) hparams hgap
        (hsep_pos i a h1 hne c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ hparams))
      (fun i a hm1 hne => prop64_step1ab_shortening_witness hl₀ hκ hD₁
        (Y_coord (ρE a (Q i))) (Y_coord (-(Q i))) hparams hgap
        (hsep_neg i a hm1 hne c_star ξ t γ δ' β α ε ℓ h' ρ Q₀ hparams))
  exact ⟨hQ, pointMapReal_eigen ρE χ Q hQ⟩

end BSDArtinCMRM.Proofs
