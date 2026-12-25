-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Inputs.OutsideDefs
public import BSDArtinCMRM.Proofs.Block5Sec64SupportSlope

@[expose] public section

namespace BSDArtinCMRM.Inputs

open BSDArtinCMRM BSDArtinCMRM.Proofs
open scoped BigOperators Classical Polynomial

/-! ### Section 6.4 Field-of-Definition & Point Descent (`Inputs/Step2c2.lean`)

Proves Proposition 6.4 Field of Definition (`TeX 3518–3559, 3773–3848`) from `OutsideDescentData`:
1. Proves the `𝔽_q`-bilinear `B`-pencil minor identity (`TeX 3796`).
2. Proves that on any characteristic-`q` thick-point local jet ring `R_jet_v` over `kv = AdjoinRoot g_v`,
   if `1 < deg g_v`, `IsUnit Y_j0_v`, and `Y_j_v - algebraMap α_v * Y_j0_v` is nilpotent, then the
   **explicit shortening polynomial `phiQ q Y_j_v Y_j0_v = Y_j_v * Y_j0_v ^ q - Y_j0_v * Y_j_v ^ q`**
   is a **UNIT** in `R_jet_v`, forcing `ker (phiQ ^ m_pow ∘ ι_v) = ⊥`!
3. Uses the ACTUAL Galois fiber `(Places_P x).filter (fun w' => below_P w' = w)` (no unlinked `W_above`),
   derives `0.98 * d * |Places_P x| ≤ |Places_Pa x| + O(1)`, forces `d = 1`, and **CONSTRUCTS**
   `Q : Idx → W_mw` with `∀ p, embedMW (Q p) = Q_bar p`!
-/

/-- **`𝔽_q`-Bilinear Pencil-Minor Expansion (`step2c2_pencil_minor_bilinear`, `TeX 3796`):**
In any characteristic-`q` commutative algebra (`q` prime) over a field `k` with `Fintype.card k = q`,
any `k`-linear pencil `P₀ = ∑ a_r Y_r, P₁ = ∑ b_s Y_s` satisfies
`P₀(x) P₁(y)^q - P₁(x) P₀(y)^q = ∑_{r,s} (a_r b_s) (Y_r(x) Y_s(y)^q - Y_s(x) Y_r(y)^q)`. -/
theorem step2c2_pencil_minor_bilinear
    {k R : Type*} [Field k] [Fintype k] [CommRing R] [Algebra k R]
    {q l₀ : ℕ} (hq : Nat.Prime q) [CharP R q] (hcard : Fintype.card k = q)
    (a b : Fin l₀ → k) (X Y : Fin l₀ → R) :
    (∑ r : Fin l₀, algebraMap k R (a r) * X r) * (∑ s : Fin l₀, algebraMap k R (b s) * Y s) ^ q -
    (∑ s : Fin l₀, algebraMap k R (b s) * X s) * (∑ r : Fin l₀, algebraMap k R (a r) * Y r) ^ q =
    ∑ r : Fin l₀, ∑ s : Fin l₀,
      algebraMap k R (a r * b s) * (X r * (Y s) ^ q - X s * (Y r) ^ q) := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hpow_sum : ∀ f : Fin l₀ → R, (∑ i : Fin l₀, f i) ^ q = ∑ i : Fin l₀, (f i) ^ q := fun f =>
    map_sum (frobenius R q) f Finset.univ
  have hpow_k : ∀ c : k, (algebraMap k R c) ^ q = algebraMap k R c := fun c => by
    rw [← map_pow, ← hcard, FiniteField.pow_card]
  rw [hpow_sum, hpow_sum]
  have h1 : (∑ r : Fin l₀, algebraMap k R (a r) * X r) *
      (∑ s : Fin l₀, (algebraMap k R (b s) * Y s) ^ q) =
      ∑ r : Fin l₀, ∑ s : Fin l₀, algebraMap k R (a r * b s) * (X r * (Y s) ^ q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_pow, hpow_k, map_mul]; ring
  have h2 : (∑ s : Fin l₀, algebraMap k R (b s) * X s) *
      (∑ r : Fin l₀, (algebraMap k R (a r) * Y r) ^ q) =
      ∑ r : Fin l₀, ∑ s : Fin l₀, algebraMap k R (a r * b s) * (X s * (Y r) ^ q) := by
    rw [Finset.sum_mul]
    calc ∑ s : Fin l₀, (algebraMap k R (b s) * X s) * ∑ r : Fin l₀, (algebraMap k R (a r) * Y r) ^ q
        = ∑ s : Fin l₀, ∑ r : Fin l₀, algebraMap k R (a r * b s) * (X s * (Y r) ^ q) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [mul_pow, hpow_k, map_mul]; ring
      _ = ∑ r : Fin l₀, ∑ s : Fin l₀, algebraMap k R (a r * b s) * (X s * (Y r) ^ q) := Finset.sum_comm
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- **Explicit `phiQ` Thick-Point Unitness (`step2c2_phiQ_isUnit_of_deg_gt_one`):**
On any characteristic-`q` thick-point local jet ring `R_jet` over `kv`, if `IsUnit Y_j0`,
`IsNilpotent (Y_j - algebraMap kv R_jet α * Y_j0)`, and `IsUnit (α ^ q - α)`, then
`phiQ q Y_j Y_j0 = Y_j * Y_j0 ^ q - Y_j0 * Y_j ^ q` is a **UNIT** in `R_jet`! -/
theorem step2c2_phiQ_isUnit_of_deg_gt_one
    {kv R_jet : Type*} [Field kv] [CommRing R_jet] [Algebra kv R_jet]
    {q : ℕ} (hq : Nat.Prime q) [CharP R_jet q]
    (α : kv) (hα : IsUnit (α ^ q - α))
    (Y_j Y_j0 : R_jet) (hY0 : IsUnit Y_j0)
    (hη : IsNilpotent (Y_j - algebraMap kv R_jet α * Y_j0)) :
    IsUnit (phiQ q Y_j Y_j0) := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  set η : R_jet := Y_j - algebraMap kv R_jet α * Y_j0
  have hYj : Y_j = algebraMap kv R_jet α * Y_j0 + η := by dsimp only [η]; ring
  have hYj_pow : Y_j ^ q = algebraMap kv R_jet (α ^ q) * Y_j0 ^ q + η ^ q := by
    rw [hYj, add_pow_char, mul_pow, map_pow]
  have hphi_eq : phiQ q Y_j Y_j0 =
      algebraMap kv R_jet (-(α ^ q - α)) * Y_j0 ^ (q + 1) + (η * Y_j0 ^ q - Y_j0 * η ^ q) := by
    unfold phiQ
    rw [hYj_pow]
    conv_lhs => rw [hYj]
    rw [map_neg, map_sub, pow_succ]
    ring
  have hunit_lead : IsUnit (algebraMap kv R_jet (-(α ^ q - α)) * Y_j0 ^ (q + 1)) :=
    (hα.neg.map (algebraMap kv R_jet)).mul (hY0.pow (q + 1))
  have hnil_rem : IsNilpotent (η * Y_j0 ^ q - Y_j0 * η ^ q) := by
    have h1 : IsNilpotent (η * Y_j0 ^ q) := by
      obtain ⟨m, hm⟩ := hη
      exact ⟨m, by rw [mul_pow, hm, zero_mul]⟩
    have h2 : IsNilpotent (-(Y_j0 * η ^ q)) := by
      obtain ⟨m, hm⟩ := hη
      refine (IsNilpotent.neg ⟨m, ?_⟩)
      rw [mul_pow, ← pow_mul, mul_comm q m, pow_mul, hm, zero_pow hq.ne_zero, mul_zero]
    rw [sub_eq_add_neg]
    exact (Commute.all _ _).isNilpotent_add h1 h2
  rw [hphi_eq]
  exact sec64_jet_unit_of_nilpotent hunit_lead hnil_rem

/-- **Coordinate-Ratio Descent (`step2c2_coordinate_ratio_descent`).** -/
theorem step2c2_coordinate_ratio_descent
    {E H W_mw Idx : Type} [Field E] [Group H]
    [AddCommGroup W_mw] [Module E W_mw]
    {ρE : Representation E H W_mw}
    (D : OutsideDescentData ρE Idx) :
    letI := D.instFieldP
    letI := D.instFieldK
    letI := D.instAlgPK
    ∀ (p : Idx) (j : Fin D.l₀),
      Module.finrank D.P_base
        (IntermediateField.adjoin D.P_base
          ({D.Y_coord_alg (D.Q_bar p) j / D.Y_coord_alg (D.Q_bar p) (D.j₀ p)} : Set D.K_alg)) = 1 ∧
      ∃ c : D.P_base,
        algebraMap D.P_base D.K_alg c =
          D.Y_coord_alg (D.Q_bar p) j / D.Y_coord_alg (D.Q_bar p) (D.j₀ p) := by
  let _instFieldP := D.instFieldP
  let _instFieldK := D.instFieldK
  let _instAlgPK := D.instAlgPK
  let _instDecB := D.instDecB
  let _instDecP := D.instDecP
  let _instDecPa := D.instDecPa
  intro p j
  set α : D.K_alg := D.Y_coord_alg (D.Q_bar p) j / D.Y_coord_alg (D.Q_bar p) (D.j₀ p)
  by_cases hj : j = D.j₀ p
  · have hc : ∃ c : D.P_base, algebraMap D.P_base D.K_alg c = α :=
      ⟨1, by simp only [α, hj, map_one, div_self (D.hj₀ p)]⟩
    have hmem : α ∈ (⊥ : IntermediateField D.P_base D.K_alg) :=
      IntermediateField.mem_bot.mpr hc
    have hfin1 : Module.finrank D.P_base
        (IntermediateField.adjoin D.P_base ({α} : Set D.K_alg)) = 1 :=
      IntermediateField.finrank_adjoin_eq_one_iff.mpr (Set.singleton_subset_iff.mpr hmem)
    exact ⟨hfin1, hc⟩
  · set F_adj : IntermediateField D.P_base D.K_alg :=
      IntermediateField.adjoin D.P_base ({α} : Set D.K_alg)
    have : FiniteDimensional D.P_base F_adj := D.hfin_ratio p j
    set d_pj : ℕ := Module.finrank D.P_base F_adj
    have hd_pos : 1 ≤ d_pj := Module.finrank_pos
    let α_adj : F_adj :=
      ⟨α, IntermediateField.subset_adjoin D.P_base ({α} : Set D.K_alg) (Set.mem_singleton α)⟩
    have hα_int : IsIntegral D.P_base α :=
      (isIntegral_algHom_iff F_adj.val Subtype.val_injective).mpr (IsIntegral.of_finite D.P_base α_adj)
    have hd_minpoly : d_pj = (minpoly D.P_base α).natDegree :=
      IntermediateField.adjoin.finrank hα_int
    have hmonic_min : (minpoly D.P_base α).Monic := minpoly.monic hα_int
    have hf_deg : (D.f_int p j).natDegree = d_pj := by
      have hmap_deg := Polynomial.natDegree_map_eq_of_injective (f := D.𝒪_P.subtype)
        Subtype.val_injective (D.f_int p j)
      rw [D.hf_int p j, Polynomial.natDegree_C_mul (D.hc_den_ne p j)] at hmap_deg
      exact hmap_deg.symm.trans hd_minpoly.symm
    have hf_lc : (D.f_int p j).leadingCoeff = D.c_den p j := by
      apply Subtype.val_injective
      have hmap_lc := Polynomial.leadingCoeff_map_of_injective (f := D.𝒪_P.subtype)
        Subtype.val_injective (D.f_int p j)
      change D.𝒪_P.subtype (D.f_int p j).leadingCoeff = ((D.c_den p j : D.𝒪_P) : D.P_base)
      rw [← hmap_lc, D.hf_int p j]
      calc (Polynomial.C ((D.c_den p j : D.𝒪_P) : D.P_base) * minpoly D.P_base α).leadingCoeff
          = (Polynomial.C ((D.c_den p j : D.𝒪_P) : D.P_base) * minpoly D.P_base α).coeff
              (Polynomial.C ((D.c_den p j : D.𝒪_P) : D.P_base) * minpoly D.P_base α).natDegree := rfl
        _ = ((D.c_den p j : D.𝒪_P) : D.P_base) * (minpoly D.P_base α).leadingCoeff := by
              rw [Polynomial.natDegree_C_mul (D.hc_den_ne p j), Polynomial.coeff_C_mul]; rfl
        _ = ((D.c_den p j : D.𝒪_P) : D.P_base) := by rw [hmonic_min.leadingCoeff, mul_one]
    have hpref := prop64_prefix_cut_rank_bound D.T_supp D.hT_supp D.s_supp D.hs_supp
      D.β_supp D.D1_supp D.b_supp D.ε_supp
      D.hβ_supp D.hD1_supp D.hb_supp D.hε_supp D.hε_supp_small D.havg_supp
    have hdrift := prop64_binary_form_prime_sum_positivity D.a1_dr D.N_dr D.ρ_dr
      D.ha1_dr D.hN_dr D.hρ_dr
    have hgood_ev := D.hgood_local p j hj ⟨hpref.1, hdrift.2.1, hdrift.2.2 D.Q_dr_seq D.hQ_dr_top⟩
    have hineq_ev : ∀ᶠ x : ℝ in Filter.atTop,
        (98 / 100 : ℝ) * (d_pj : ℝ) * ((D.Places_P x).card : ℝ) ≤
          ((D.Places_Pa p j x).card : ℝ) +
            (98 / 100 : ℝ) * (d_pj : ℝ) * ((D.h_deg : ℝ) * ((D.S_excl p j).card : ℝ)) := by
      filter_upwards [hgood_ev] with x hx
      obtain ⟨W_all, q_w, k_w, hField_kw, hFin_kw, hChar_kw, red_P, Fac, g_fac,
        hbelow_mem, hbelow_fib, hw_good, hPa_sub, hPa_disj⟩ := hx
      set W_good : Finset D.γ_B := W_all \ D.S_excl p j
      let fiber_of : D.γ_B → Finset D.α_P := fun w => (D.Places_P x).filter (fun w' => D.below_P w' = w)
      have hmaps : ((D.Places_P x : Set D.α_P)).MapsTo D.below_P (W_all : Set D.γ_B) :=
        fun w' hw' => hbelow_mem w' hw'
      have hP_card_nat : (D.Places_P x).card ≤ D.h_deg * W_all.card := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        calc ∑ w ∈ W_all, (fiber_of w).card
            ≤ ∑ _w ∈ W_all, D.h_deg := Finset.sum_le_sum hbelow_fib
          _ = W_all.card * D.h_deg := by rw [Finset.sum_const, smul_eq_mul]
          _ = D.h_deg * W_all.card := Nat.mul_comm _ _
      have hW_split : W_all.card ≤ W_good.card + (D.S_excl p j).card := by
        have hsub : W_all ⊆ W_good ∪ D.S_excl p j := fun w hw => by
          by_cases hws : w ∈ D.S_excl p j
          · exact Finset.mem_union_right _ hws
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hws⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hP_excl : ((D.Places_P x).card : ℝ) ≤
          (D.h_deg : ℝ) * (W_good.card : ℝ) + (D.h_deg : ℝ) * ((D.S_excl p j).card : ℝ) := by
        have h1 : ((D.Places_P x).card : ℝ) ≤ (D.h_deg : ℝ) * (W_all.card : ℝ) := by exact_mod_cast hP_card_nat
        have h2 : (W_all.card : ℝ) ≤ (W_good.card : ℝ) + ((D.S_excl p j).card : ℝ) := by exact_mod_cast hW_split
        have hh_nn : (0 : ℝ) ≤ (D.h_deg : ℝ) := Nat.cast_nonneg D.h_deg
        nlinarith
      have hper_w : ∀ w ∈ W_good,
          (98 / 100 : ℝ) * ((D.h_deg * d_pj : ℕ) : ℝ) ≤
            ∑ w' ∈ fiber_of w,
              (((Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1)).card : ℝ) := by
        intro w hw
        let _instFieldKw : Field (k_w w) := hField_kw w
        let _instFinKw : Fintype (k_w w) := hFin_kw w
        let _instCharKw : CharP (k_w w) (q_w w) := hChar_kw w
        obtain ⟨hqw_prime, hcard_kw, hW_card, hfac_w, V_wide, M_wide, hAddW, hModW, hFinW, hAddMW, hModMW,
          Φ_wide, r_slot, m_pow, hr_pos, h98_wide, ker_loc, hV_decomp, hker_decomp, hker_le, hker_interp⟩ :=
          hw_good w hw
        let _instAddW : AddCommGroup V_wide := hAddW
        let _instModW : Module (k_w w) V_wide := hModW
        let _instFinW : FiniteDimensional (k_w w) V_wide := hFinW
        let _instAddMW : AddCommGroup M_wide := hAddMW
        let _instModMW : Module (k_w w) M_wide := hModMW
        have hker_zero : ∀ w' ∈ fiber_of w, ∀ v ∈ Fac w w',
            1 < (g_fac w w' v).natDegree → ker_loc w' v = 0 := by
          intro w' hw' v hv hgt1
          obtain ⟨hirr_v, R_jet_v, V_loc, M_v, hCR, hAlg, hCharR, hAddV, hModV, hFinV,
            hAddM, hModM, hModRM, hTower, Y_j_v, Y_j0_v, ι_v,
            hY0_unit, hη_nil, _hr_loc, hι_inj, hker_eq⟩ := hker_interp w' hw' v hv hgt1
          have : Fact (Irreducible (g_fac w w' v)) := ⟨hirr_v⟩
          let _instCR : CommRing R_jet_v := hCR
          let _instAlg : Algebra (AdjoinRoot (g_fac w w' v)) R_jet_v := hAlg
          let _instCharR : CharP R_jet_v (q_w w) := hCharR
          let _instAddV : AddCommGroup V_loc := hAddV
          let _instModV : Module (AdjoinRoot (g_fac w w' v)) V_loc := hModV
          have : FiniteDimensional (AdjoinRoot (g_fac w w' v)) V_loc := hFinV
          let _instAddM : AddCommGroup M_v := hAddM
          let _instModM : Module (AdjoinRoot (g_fac w w' v)) M_v := hModM
          let _instModRM : Module R_jet_v M_v := hModRM
          let _instTower : IsScalarTower (AdjoinRoot (g_fac w w' v)) R_jet_v M_v := hTower
          let hpb := AdjoinRoot.powerBasis hirr_v.ne_zero
          have : FiniteDimensional (k_w w) (AdjoinRoot (g_fac w w' v)) := hpb.finite
          have hfin_eq :
              Module.finrank (k_w w) (AdjoinRoot (g_fac w w' v)) = (g_fac w w' v).natDegree := by
            rw [hpb.finrank, AdjoinRoot.powerBasis_dim]
          have hgen : Algebra.adjoin (k_w w)
              ({AdjoinRoot.root (g_fac w w' v)} : Set (AdjoinRoot (g_fac w w' v))) = ⊤ := by
            have hpoly : ∀ q : (k_w w)[X], AdjoinRoot.mk (g_fac w w' v) q ∈
                Algebra.adjoin (k_w w)
                  ({AdjoinRoot.root (g_fac w w' v)} : Set (AdjoinRoot (g_fac w w' v))) := by
              intro q
              induction q using Polynomial.induction_on' with
              | add q₁ q₂ hq₁ hq₂ => rw [map_add]; exact Subalgebra.add_mem _ hq₁ hq₂
              | monomial n a =>
                rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C,
                  map_pow, AdjoinRoot.mk_X]
                exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
                  (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) n)
            rw [eq_top_iff]; intro z _; obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z; exact hpoly q
          have hfin_gt1 : 1 < Module.finrank (k_w w) (AdjoinRoot (g_fac w w' v)) := by omega
          have hu_alpha : IsUnit (AdjoinRoot.root (g_fac w w' v) ^ (q_w w) -
              AdjoinRoot.root (g_fac w w' v)) := by
            rw [← hcard_kw]
            exact (sec64_finite_field_frobenius_unit hfin_gt1 (AdjoinRoot.root (g_fac w w' v)) hgen).2
          have hu_phi : IsUnit (phiQ (q_w w) Y_j_v Y_j0_v) :=
            step2c2_phiQ_isUnit_of_deg_gt_one hqw_prime (AdjoinRoot.root (g_fac w w' v))
              hu_alpha Y_j_v Y_j0_v hY0_unit hη_nil
          have hphi_inj : Function.Injective
              (((LinearMap.lsmul R_jet_v M_v ((phiQ (q_w w) Y_j_v Y_j0_v) ^ m_pow)).restrictScalars
                (AdjoinRoot (g_fac w w' v))).comp ι_v) :=
            (sec64_jet_unit_minor_injective (phiQ (q_w w) Y_j_v Y_j0_v) hu_phi m_pow
              LinearMap.id Function.injective_id).comp hι_inj
          have hker_bot : LinearMap.ker
              (((LinearMap.lsmul R_jet_v M_v ((phiQ (q_w w) Y_j_v Y_j0_v) ^ m_pow)).restrictScalars
                (AdjoinRoot (g_fac w w' v))).comp ι_v) = ⊥ :=
            LinearMap.ker_eq_bot.mpr hphi_inj
          rw [hker_eq, hker_bot, finrank_bot, mul_zero]
        have hdeg_sum : ∀ w' ∈ fiber_of w, ∑ v ∈ Fac w w', (g_fac w w' v).natDegree = d_pj := by
          intro w' hw'
          obtain ⟨hred_ne, _hirr, hmonic, hf_red⟩ := hfac_w w' hw'
          have hlc_ne : red_P w w' (D.f_int p j).leadingCoeff ≠ 0 := by rw [hf_lc]; exact hred_ne
          have hmap_deg : ((D.f_int p j).map (red_P w w')).natDegree = (D.f_int p j).natDegree :=
            Polynomial.natDegree_map_eq_iff.mpr (Or.inl hlc_ne)
          rw [hf_red, Polynomial.natDegree_C_mul hred_ne,
            Polynomial.natDegree_prod_of_monic (h := hmonic), hf_deg] at hmap_deg
          exact hmap_deg
        have hV_dim : Module.finrank (k_w w) V_wide = (D.h_deg * d_pj) * r_slot := by
          rw [hV_decomp]
          calc ∑ w' ∈ fiber_of w, ∑ v ∈ Fac w w', (g_fac w w' v).natDegree * r_slot
              = ∑ w' ∈ fiber_of w, (∑ v ∈ Fac w w', (g_fac w w' v).natDegree) * r_slot :=
                Finset.sum_congr rfl fun w' _ => (Finset.sum_mul _ _ _).symm
            _ = ∑ _w' ∈ fiber_of w, d_pj * r_slot :=
                Finset.sum_congr rfl fun w' hw' => by rw [hdeg_sum w' hw']
            _ = (fiber_of w).card * (d_pj * r_slot) := by rw [Finset.sum_const, smul_eq_mul]
            _ = (D.h_deg * d_pj) * r_slot := by rw [hW_card, mul_assoc]
        have hker_deg1_nat :
            Module.finrank (k_w w) (LinearMap.ker Φ_wide) ≤
              (∑ w' ∈ fiber_of w, ((Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1)).card) *
                r_slot := by
          calc Module.finrank (k_w w) (LinearMap.ker Φ_wide)
              ≤ ∑ w' ∈ fiber_of w, ∑ v ∈ Fac w w', ker_loc w' v := hker_decomp
            _ ≤ ∑ w' ∈ fiber_of w,
                  ((Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1)).card * r_slot := by
                refine Finset.sum_le_sum fun w' hw' => ?_
                obtain ⟨_hred_ne, hirr, _hmonic, _hf_red⟩ := hfac_w w' hw'
                calc ∑ v ∈ Fac w w', ker_loc w' v
                    ≤ ∑ v ∈ Fac w w', (if (g_fac w w' v).natDegree = 1 then r_slot else 0) := by
                      refine Finset.sum_le_sum fun v hv => ?_
                      have hdeg_pos : 1 ≤ (g_fac w w' v).natDegree := (hirr v hv).natDegree_pos
                      by_cases h1 : (g_fac w w' v).natDegree = 1
                      · simp only [h1, ↓reduceIte]
                        have hle := hker_le w' hw' v hv
                        rwa [h1, one_mul] at hle
                      · have hgt1 : 1 < (g_fac w w' v).natDegree := by omega
                        simp [h1, hker_zero w' hw' v hv hgt1]
                  _ = ((Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1)).card * r_slot := by
                      rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero]
            _ = (∑ w' ∈ fiber_of w,
                  ((Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1)).card) * r_slot :=
                (Finset.sum_mul _ _ _).symm
        have hr_posR : (0 : ℝ) < (r_slot : ℝ) := Nat.cast_pos.mpr hr_pos
        have hmul_ineq :
            (98 / 100 : ℝ) * ((D.h_deg * d_pj : ℕ) : ℝ) * (r_slot : ℝ) ≤
              (∑ w' ∈ fiber_of w,
                (((Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1)).card : ℝ)) *
                (r_slot : ℝ) := by
          have h1 : (98 / 100 : ℝ) * (Module.finrank (k_w w) V_wide : ℝ) ≤
              (((∑ w' ∈ fiber_of w,
                  ((Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1)).card) * r_slot : ℕ) : ℝ) :=
            h98_wide.trans (by exact_mod_cast hker_deg1_nat)
          rw [hV_dim] at h1
          push_cast at h1 ⊢
          linarith
        exact le_of_mul_le_mul_right hmul_ineq hr_posR
      let F_deg1 : (Σ _ : D.γ_B, D.α_P) → Finset D.β_Pa :=
        fun u => (Fac u.1 u.2).filter (fun v => (g_fac u.1 u.2 v).natDegree = 1)
      have hdisj_sig : ((W_good.sigma fiber_of : Set (Σ _ : D.γ_B, D.α_P))).PairwiseDisjoint F_deg1 := by
        intro ⟨w₁, w'₁⟩ hu₁ ⟨w₂, w'₂⟩ hu₂ hne
        obtain ⟨hw₁, hw'₁⟩ := Finset.mem_sigma.mp hu₁
        obtain ⟨hw₂, hw'₂⟩ := Finset.mem_sigma.mp hu₂
        have hne_prod : (w₁, w'₁) ≠ (w₂, w'₂) := by rintro ⟨rfl, rfl⟩; exact hne rfl
        exact hPa_disj w₁ hw₁ w'₁ hw'₁ w₂ hw₂ w'₂ hw'₂ hne_prod
      have hsub_sig : (W_good.sigma fiber_of).biUnion F_deg1 ⊆ D.Places_Pa p j x := by
        refine Finset.biUnion_subset.mpr fun ⟨w, w'⟩ hu => ?_
        obtain ⟨hw, hw'⟩ := Finset.mem_sigma.mp hu
        exact hPa_sub w hw w' hw'
      have hPa_le_nat :
          ∑ w ∈ W_good, ∑ w' ∈ fiber_of w,
            ((Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1)).card ≤
            (D.Places_Pa p j x).card := by
        have h1 : ∑ w ∈ W_good, ∑ w' ∈ fiber_of w, (F_deg1 ⟨w, w'⟩).card =
            ∑ u ∈ W_good.sigma fiber_of, (F_deg1 u).card :=
          (Finset.sum_sigma W_good fiber_of (fun u => (F_deg1 u).card)).symm
        have h2 : ((W_good.sigma fiber_of).biUnion F_deg1).card =
            ∑ u ∈ W_good.sigma fiber_of, (F_deg1 u).card :=
          Finset.card_biUnion (s := W_good.sigma fiber_of) (t := F_deg1) hdisj_sig
        have h3 : ((W_good.sigma fiber_of).biUnion F_deg1).card ≤ (D.Places_Pa p j x).card :=
          Finset.card_le_card hsub_sig
        change ∑ w ∈ W_good, ∑ w' ∈ fiber_of w, (F_deg1 ⟨w, w'⟩).card ≤ (D.Places_Pa p j x).card
        rw [h1, ← h2]
        exact h3
      have hPa_le :
          ∑ w ∈ W_good, ∑ w' ∈ fiber_of w,
            (((Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1)).card : ℝ) ≤
            ((D.Places_Pa p j x).card : ℝ) := by
        calc ∑ w ∈ W_good, ∑ w' ∈ fiber_of w,
              (((Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1)).card : ℝ)
            = ∑ w ∈ W_good, (((∑ w' ∈ fiber_of w,
                ((Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1)).card : ℕ) : ℝ)) :=
              Finset.sum_congr rfl fun _ _ => (Nat.cast_sum _ _).symm
          _ = ((∑ w ∈ W_good, ∑ w' ∈ fiber_of w,
                ((Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1)).card : ℕ) : ℝ) :=
              (Nat.cast_sum _ _).symm
          _ ≤ ((D.Places_Pa p j x).card : ℝ) := Nat.cast_le.mpr hPa_le_nat
      have hgood_sum :
          (W_good.card : ℝ) * ((98 / 100 : ℝ) * ((D.h_deg * d_pj : ℕ) : ℝ)) ≤
            ((D.Places_Pa p j x).card : ℝ) := by
        calc (W_good.card : ℝ) * ((98 / 100 : ℝ) * ((D.h_deg * d_pj : ℕ) : ℝ))
            = ∑ _w ∈ W_good, (98 / 100 : ℝ) * ((D.h_deg * d_pj : ℕ) : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ w ∈ W_good, ∑ w' ∈ fiber_of w,
                (((Fac w w').filter (fun v => (g_fac w w' v).natDegree = 1)).card : ℝ) :=
                Finset.sum_le_sum hper_w
          _ ≤ ((D.Places_Pa p j x).card : ℝ) := hPa_le
      have hcoeff_nn : 0 ≤ (98 / 100 : ℝ) * (d_pj : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hP_excl hcoeff_nn
      have hcast : ((D.h_deg * d_pj : ℕ) : ℝ) = (D.h_deg : ℝ) * (d_pj : ℝ) := by push_cast; rfl
      rw [hcast] at hgood_sum
      linarith
    have hd_eq1 : d_pj = 1 := by
      set C_c : ℝ := (98 / 100 : ℝ) * (d_pj : ℝ) * ((D.h_deg : ℝ) * ((D.S_excl p j).card : ℝ))
      have hdiv_ev : ∀ᶠ x : ℝ in Filter.atTop,
          (98 / 100 : ℝ) * (d_pj : ℝ) ≤
            ((D.Places_Pa p j x).card : ℝ) / ((D.Places_P x).card : ℝ) +
              C_c / ((D.Places_P x).card : ℝ) := by
        have hpos_ev : ∀ᶠ x : ℝ in Filter.atTop, (0 : ℝ) < ((D.Places_P x).card : ℝ) :=
          D.hPlaces_P_top.eventually (Filter.eventually_gt_atTop 0)
        filter_upwards [hineq_ev, hpos_ev] with x hx hpos
        have h1 := div_le_div_of_nonneg_right hx hpos.le
        rw [mul_div_cancel_right₀ _ hpos.ne', add_div] at h1
        exact h1
      have hlim : Filter.Tendsto
          (fun x : ℝ => ((D.Places_Pa p j x).card : ℝ) / ((D.Places_P x).card : ℝ) +
            C_c / ((D.Places_P x).card : ℝ))
          Filter.atTop (nhds 1) := by
        have hc0 : Filter.Tendsto (fun x : ℝ => C_c / ((D.Places_P x).card : ℝ))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop D.hPlaces_P_top
        simpa using (D.hPlaces_ratio p j).add hc0
      have hle1 : (98 / 100 : ℝ) * (d_pj : ℝ) ≤ 1 := ge_of_tendsto hlim hdiv_ev
      have hd_lt2 : d_pj < 2 := by
        by_contra hge2
        have h2 : (2 : ℝ) ≤ (d_pj : ℝ) := by exact_mod_cast (not_lt.mp hge2)
        linarith
      omega
    have hsub : ({α} : Set D.K_alg) ⊆ (⊥ : IntermediateField D.P_base D.K_alg) :=
      IntermediateField.finrank_adjoin_eq_one_iff.mp hd_eq1
    exact ⟨hd_eq1, IntermediateField.mem_bot.mp (hsub (Set.mem_singleton α))⟩

/-- **Point Descent into `W_mw` (`step2c2_descend_points_to_mw`).** -/
theorem step2c2_descend_points_to_mw
    {E H W_mw Idx : Type} [Field E] [Group H]
    [AddCommGroup W_mw] [Module E W_mw]
    {ρE : Representation E H W_mw}
    (D : OutsideDescentData ρE Idx) :
    letI := D.instFieldP
    letI := D.instFieldK
    letI := D.instAlgPK
    ∃ Q : Idx → W_mw,
      (∀ p : Idx, D.embedMW (Q p) = D.Q_bar p) ∧
      (∀ (p : Idx) (j : Fin D.l₀),
        ∃ c : D.P_base,
          algebraMap D.P_base D.K_alg c =
            D.Y_coord_alg (D.embedMW (Q p)) j / D.Y_coord_alg (D.embedMW (Q p)) (D.j₀ p)) := by
  let _instFieldP := D.instFieldP
  let _instFieldK := D.instFieldK
  let _instAlgPK := D.instAlgPK
  have hratio := step2c2_coordinate_ratio_descent D
  have hdesc_all : ∀ p : Idx, ∃ q : W_mw, D.embedMW q = D.Q_bar p := fun p =>
    D.hclosed_descent (D.Q_bar p) ⟨D.j₀ p, D.hj₀ p, fun j => (hratio p j).2⟩
  choose Q hQ using hdesc_all
  refine ⟨Q, hQ, fun p j => ?_⟩
  rw [hQ p]
  exact (hratio p j).2

end BSDArtinCMRM.Inputs
