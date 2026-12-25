-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace BSDArtinCMRM

open scoped Classical

/-! ### Statement-Level Definitions for Subgroup Euler Descent (`SubgroupEulerDefs.lean`)

Constructs the canonical subgroup `LocalEulerData H` (`restrictEulerData D H`) attached to any
finite group `G`, subgroup `H ≤ G`, and `D : LocalEulerData G`:
- `InertCoset D H v`: `(H, I_v)`-double cosets `H \ G / π_v(I_v)` at place `v`;
- `frobCosetPerm D H v`: Frobenius permutation of `InertCoset D H v`;
- `PlaceFiber D H v`: Frobenius cycles on `InertCoset D H v` (finite place fiber over `v`);
- `fiberDeg D H v w`: minimal positive Frobenius cycle length `f_w ≥ 1`;
- `fiberDecomp`, `fiberInertia`, `fiberFrob`, `fiberToH`, and `restrictEulerData D H`.

Imports ONLY `BSDArtinCMRM.Defs.CoreMath` and Mathlib (ZERO `Proofs/` imports).
-/

/-- `(H, I_v)`-double coset equivalence on `G` at place `v`. -/
def inertDoubleCosetSetoid {G : Type} [Group G] (D : LocalEulerData G)
    (H : Subgroup G) (v : D.Place) : Setoid G where
  r x y := ∃ (h : H) (k : D.inertia v), y = (h : G) * x * D.toG v (k : D.Decomp v)
  iseqv :=
    ⟨fun x => ⟨1, 1, by simp⟩,
     fun ⟨h, k, hy⟩ => ⟨h⁻¹, k⁻¹, by rw [hy]; simp [mul_assoc]⟩,
     fun ⟨h₁, k₁, hy⟩ ⟨h₂, k₂, hz⟩ => ⟨h₂ * h₁, k₁ * k₂, by rw [hz, hy]; simp [mul_assoc, map_mul]⟩⟩

/-- Finite set of `(H, I_v)`-double cosets `H \ G / π_v(I_v)` at place `v`. -/
abbrev InertCoset {G : Type} [Group G] (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) : Type :=
  Quotient (inertDoubleCosetSetoid D H v)

/-- Permutation of `InertCoset D H v` induced by right multiplication by `D.toG v (D.frob v)`. -/
noncomputable def frobCosetPerm {G : Type} [Group G] (D : LocalEulerData G)
    (H : Subgroup G) (v : D.Place) : Equiv.Perm (InertCoset D H v) where
  toFun := Quotient.lift (fun x => Quotient.mk (inertDoubleCosetSetoid D H v) (x * D.toG v (D.frob v)))
    (fun x y ⟨h, k, hy⟩ => Quotient.sound <| by
      refine ⟨h, ⟨(D.frob v)⁻¹ * k.1 * D.frob v, ?_⟩, ?_⟩
      · simpa [mul_assoc] using (D.instNormalI v).conj_mem k.1 k.2 (D.frob v)⁻¹
      · rw [hy]; simp [mul_assoc, map_mul])
  invFun := Quotient.lift (fun x => Quotient.mk (inertDoubleCosetSetoid D H v) (x * D.toG v (D.frob v)⁻¹))
    (fun x y ⟨h, k, hy⟩ => Quotient.sound <| by
      refine ⟨h, ⟨D.frob v * k.1 * (D.frob v)⁻¹, ?_⟩, ?_⟩
      · exact (D.instNormalI v).conj_mem k.1 k.2 (D.frob v)
      · rw [hy]; simp [mul_assoc, map_mul])
  left_inv := fun a => Quotient.inductionOn a fun x => by
    change Quotient.mk _ (x * D.toG v (D.frob v) * D.toG v (D.frob v)⁻¹) = Quotient.mk _ x
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  right_inv := fun a => Quotient.inductionOn a fun x => by
    change Quotient.mk _ (x * D.toG v (D.frob v)⁻¹ * D.toG v (D.frob v)) = Quotient.mk _ x
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- Powers of `frobCosetPerm` act by right multiplication by `D.toG v ((D.frob v) ^ n)`. -/
lemma frobCosetPerm_pow_mk {G : Type} [Group G] (D : LocalEulerData G)
    (H : Subgroup G) (v : D.Place) (x : G) (n : ℕ) :
    (frobCosetPerm D H v ^ n) (Quotient.mk (inertDoubleCosetSetoid D H v) x) =
      Quotient.mk (inertDoubleCosetSetoid D H v) (x * D.toG v (D.frob v ^ n)) := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change Quotient.mk _ (x * D.toG v (D.frob v ^ n) * D.toG v (D.frob v)) = _
    rw [mul_assoc, ← map_mul, ← pow_succ]

/-- Frobenius-cycle equivalence on `InertCoset D H v`. -/
def frobCycleSetoid {G : Type} [Group G] (D : LocalEulerData G)
    (H : Subgroup G) (v : D.Place) : Setoid (InertCoset D H v) where
  r a b := ∃ n : ℤ, (frobCosetPerm D H v ^ n) a = b
  iseqv :=
    ⟨fun a => ⟨0, by simp⟩,
     fun ⟨n, h⟩ => ⟨-n, by rw [← h, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl⟩,
     fun ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ => ⟨n₂ + n₁, by rw [zpow_add, Equiv.Perm.mul_apply, h₁, h₂]⟩⟩

/-- Finite set of places of `H` lying above `v : D.Place` (Frobenius cycles on `H \ G / π_v(I_v)`). -/
abbrev PlaceFiber {G : Type} [Group G] (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) : Type :=
  Quotient (frobCycleSetoid D H v)

/-- Chosen group representative `g_w ∈ G` for a cycle `w : PlaceFiber D H v`. -/
noncomputable def fiberRepG {G : Type} [Group G] (D : LocalEulerData G)
    (H : Subgroup G) (v : D.Place) (w : PlaceFiber D H v) : G :=
  Quotient.out (Quotient.out w)

/-- Existence of a positive return exponent for any `a : InertCoset D H v`. -/
lemma exists_pos_frob_return {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (a : InertCoset D H v) :
    ∃ n : ℕ, 0 < n ∧ (frobCosetPerm D H v ^ n) a = a := by
  have hfin : IsOfFinOrder (frobCosetPerm D H v) := isOfFinOrder_of_finite _
  refine ⟨orderOf (frobCosetPerm D H v), hfin.orderOf_pos, ?_⟩
  rw [pow_orderOf_eq_one]; rfl

/-- Residue degree `f_w ≥ 1` (minimal positive Frobenius cycle length) of `w : PlaceFiber D H v`. -/
noncomputable def fiberDeg {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (w : PlaceFiber D H v) : ℕ :=
  Nat.find (exists_pos_frob_return D H v (Quotient.out w))

instance neZero_fiberDeg {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (w : PlaceFiber D H v) :
    NeZero (fiberDeg D H v w) :=
  ⟨Nat.ne_of_gt (Nat.find_spec (exists_pos_frob_return D H v (Quotient.out w))).1⟩

/-- Decomposition subgroup `D_w = { d ∈ D_v | g_w π_v(d) g_w⁻¹ ∈ H }`. -/
noncomputable def fiberDecomp {G : Type} [Group G] (D : LocalEulerData G)
    (H : Subgroup G) (v : D.Place) (w : PlaceFiber D H v) : Subgroup (D.Decomp v) :=
  H.comap ((MulAut.conj (fiberRepG D H v w)).toMonoidHom.comp (D.toG v))

/-- Inertia subgroup `I_w = D_w ∩ I_v` as a normal subgroup of `D_w`. -/
noncomputable def fiberInertia {G : Type} [Group G] (D : LocalEulerData G)
    (H : Subgroup G) (v : D.Place) (w : PlaceFiber D H v) : Subgroup (fiberDecomp D H v w) :=
  (D.inertia v).comap (fiberDecomp D H v w).subtype

instance fiberInertia_normal {G : Type} [Group G] (D : LocalEulerData G)
    (H : Subgroup G) (v : D.Place) (w : PlaceFiber D H v) :
    (fiberInertia D H v w).Normal where
  conj_mem k hk d := by
    change d.1 * k.1 * d.1⁻¹ ∈ D.inertia v
    exact (D.instNormalI v).conj_mem k.1 hk d.1

/-- Return inertia element witnessing `g_w π_v(φ_v^{f_w}) = h_w g_w π_v(k_w)`. -/
lemma exists_fiberFrob_inertia {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (w : PlaceFiber D H v) :
    ∃ (h : H) (k : D.inertia v),
      fiberRepG D H v w * D.toG v (D.frob v ^ fiberDeg D H v w) =
        (h : G) * fiberRepG D H v w * D.toG v (k : D.Decomp v) := by
  have hfix : (frobCosetPerm D H v ^ fiberDeg D H v w) (Quotient.out w) = Quotient.out w :=
    (Nat.find_spec (exists_pos_frob_return D H v (Quotient.out w))).2
  have hout : Quotient.mk (inertDoubleCosetSetoid D H v) (fiberRepG D H v w) = Quotient.out w :=
    Quotient.out_eq (Quotient.out w)
  rw [← hout, frobCosetPerm_pow_mk] at hfix
  exact Quotient.exact hfix.symm

/-- Chosen return inertia element `k_w ∈ I_v`. -/
noncomputable def fiberReturnInert {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (w : PlaceFiber D H v) :
    D.inertia v :=
  Classical.choose (Classical.choose_spec (exists_fiberFrob_inertia D H v w))

/-- Chosen upstairs Frobenius `φ_w = φ_v^{f_w} * k_w⁻¹ ∈ D_w`. -/
noncomputable def fiberFrob {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) (v : D.Place) (w : PlaceFiber D H v) :
    fiberDecomp D H v w :=
  ⟨D.frob v ^ fiberDeg D H v w * (fiberReturnInert D H v w : D.Decomp v)⁻¹, by
    let h_w : H := Classical.choose (exists_fiberFrob_inertia D H v w)
    have hspec :
        fiberRepG D H v w * D.toG v (D.frob v ^ fiberDeg D H v w) =
          (h_w : G) * fiberRepG D H v w * D.toG v (fiberReturnInert D H v w : D.Decomp v) :=
      Classical.choose_spec (Classical.choose_spec (exists_fiberFrob_inertia D H v w))
    change fiberRepG D H v w *
        D.toG v (D.frob v ^ fiberDeg D H v w * (fiberReturnInert D H v w : D.Decomp v)⁻¹) *
        (fiberRepG D H v w)⁻¹ ∈ H
    rw [map_mul, map_inv, ← mul_assoc, hspec]
    simp [mul_assoc, h_w.2]⟩

/-- Conjugated homomorphism `toH_w : D_w →* H`, `d ↦ g_w π_v(d) g_w⁻¹`. -/
noncomputable def fiberToH {G : Type} [Group G] (D : LocalEulerData G)
    (H : Subgroup G) (v : D.Place) (w : PlaceFiber D H v) :
    fiberDecomp D H v w →* H where
  toFun d := ⟨fiberRepG D H v w * D.toG v d.1 * (fiberRepG D H v w)⁻¹, d.2⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' d₁ d₂ := by apply Subtype.ext; simp [map_mul, mul_assoc]

/-- **Canonical Subgroup `LocalEulerData H` (`restrictEulerData D H`):**
Its places are `Σ v : D.Place, PlaceFiber D H v`, with `q ⟨v, w⟩ = (D.q v) ^ (fiberDeg D H v w)`,
decomposition group `D_w`, inertia `I_w`, Frobenius `φ_w`, homomorphism `toH_w`, and local Weil
module `resFDRep D_w.subtype (D.localV v)`. -/
noncomputable def restrictEulerData {G : Type} [Group G] [Fintype G]
    (D : LocalEulerData G) (H : Subgroup G) : LocalEulerData H where
  Place := Σ v : D.Place, PlaceFiber D H v
  q p := (D.q p.1) ^ (fiberDeg D H p.1 p.2)
  hq p := one_lt_pow₀ (D.hq p.1) (NeZero.ne (fiberDeg D H p.1 p.2))
  Decomp p := fiberDecomp D H p.1 p.2
  inertia p := fiberInertia D H p.1 p.2
  frob p := fiberFrob D H p.1 p.2
  toG p := fiberToH D H p.1 p.2
  localV p := resFDRep (fiberDecomp D H p.1 p.2).subtype (D.localV p.1)

lemma fiberDecomp_toG_mem {H : Type} [Group H] (D : LocalEulerData H)
    (H₁ : Subgroup H) [H₁.Normal] (v : D.Place) (w : PlaceFiber D H₁ v)
    (d : fiberDecomp D H₁ v w) : D.toG v d.1 ∈ H₁ := by
  have h2 := ‹H₁.Normal›.conj_mem _ d.2 (fiberRepG D H₁ v w)⁻¹
  simpa [mul_assoc] using h2

/-- Untwisted `fiberDecomp D H₁ v w`-subrepresentation on the single marked projector range
`LinearMap.range (proj_v ((fiberRepG D H₁ v w)⁻¹ : H ⧸ H₁))`. -/
noncomputable def orbitLocalV {H : Type} [Group H] [Fintype H]
    (D : LocalEulerData H) (H₁ : Subgroup H) [H₁.Normal] (v : D.Place)
    (proj_v : (H ⧸ H₁) → Module.End ℂ (D.localV v))
    (h_equiv : ∀ (d : D.Decomp v) (q : H ⧸ H₁) (u : D.localV v),
      (D.localV v).ρ d (proj_v q u) = proj_v (((D.toG v d : H) : H ⧸ H₁) * q) ((D.localV v).ρ d u))
    (w : PlaceFiber D H₁ v) : FDRep ℂ (fiberDecomp D H₁ v w) :=
  let q_w : H ⧸ H₁ := ((fiberRepG D H₁ v w)⁻¹ : H)
  FDRep.of
    ({ toFun := fun d =>
        { toFun := fun x =>
            ⟨(D.localV v).ρ d.1 x.1, by
              rcases x.2 with ⟨u, hu⟩
              refine ⟨(D.localV v).ρ d.1 u, ?_⟩
              have h1 : ((D.toG v d.1 : H) : H ⧸ H₁) = 1 :=
                (QuotientGroup.eq_one_iff _).mpr (fiberDecomp_toG_mem D H₁ v w d)
              have he := h_equiv d.1 q_w u
              rw [h1, one_mul, hu] at he; exact he.symm⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
       map_one' := by ext x; simp
       map_mul' := fun d₁ d₂ => by ext x; simp [map_mul] } :
      Representation ℂ (fiberDecomp D H₁ v w) (LinearMap.range (proj_v q_w)))

/-- Canonical untwisted `LocalEulerData H₁` for one Step 1 idempotent orbit `(H₁, proj)`. -/
noncomputable def orbitFactorEuler {H : Type} [Group H] [Fintype H]
    (D : LocalEulerData H) (H₁ : Subgroup H) [H₁.Normal]
    (proj : ∀ v : D.Place, (H ⧸ H₁) → Module.End ℂ (D.localV v))
    (h_equiv : ∀ (v : D.Place) (d : D.Decomp v) (q : H ⧸ H₁) (u : D.localV v),
      (D.localV v).ρ d (proj v q u) = proj v (((D.toG v d : H) : H ⧸ H₁) * q) ((D.localV v).ρ d u)) :
    LocalEulerData H₁ where
  Place := Σ v : D.Place, PlaceFiber D H₁ v
  q p := (D.q p.1) ^ (fiberDeg D H₁ p.1 p.2)
  hq p := one_lt_pow₀ (D.hq p.1) (NeZero.ne (fiberDeg D H₁ p.1 p.2))
  Decomp p := fiberDecomp D H₁ p.1 p.2
  inertia p := fiberInertia D H₁ p.1 p.2
  frob p := fiberFrob D H₁ p.1 p.2
  toG p := fiberToH D H₁ p.1 p.2
  localV p := orbitLocalV D H₁ p.1 (proj p.1) (h_equiv p.1) p.2

/-- Canonical `ℚ`-linear projection onto the `(i, q)` summand of a direct-sum decomposition
`e : W ≃ₗ[ℚ] (∀ i, (H ⧸ stabSub i) → U i)`. -/
noncomputable def decompOrbitProjQ
    {H W : Type} [Group H] [AddCommGroup W] [Module ℚ W]
    {n : ℕ} (stabSub : Fin n → Subgroup H) [∀ i, (stabSub i).Normal]
    (U : Fin n → Type) [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)]
    (e : W ≃ₗ[ℚ] (∀ i : Fin n, (H ⧸ stabSub i) → U i))
    (i : Fin n) (q : H ⧸ stabSub i) : Module.End ℚ W where
  toFun w := e.symm (Pi.single i (Pi.single q (e w i q)))
  map_add' w₁ w₂ := by simp [map_add, Pi.single_add]
  map_smul' c w := by simp [map_smul, Pi.single_smul]

/-- Absolute Euler-product convergence at one point `s₀` in the half-plane `Re s > 3/2`
(proves `L s₀ ≠ 0` and `analyticOrderAt L 1 ≠ ⊤` via `AnalyticContinuationCore.lean`). -/
def HasAbsConvEulerAt {G : Type} [Group G] (D : LocalEulerData G) (ρ : FDRep ℂ G) : Prop :=
  ∃ s₀ : ℂ, (3 / 2 : ℝ) < s₀.re ∧
    (∀ v : D.Place, localEulerFactor D v ρ s₀ ≠ 0) ∧
    Summable (fun v : D.Place => ‖localEulerFactor D v ρ s₀ - 1‖)

/-- Restriction of scalars of an `E`-linear representation `ρE` to `ℚ`. -/
def restrictScalarsRepQ {E G W : Type} [Field E] [Group G]
    [AddCommGroup W] [Module E W] [Module ℚ W] [IsScalarTower ℚ E W]
    (ρE : Representation E G W) : Representation ℚ G W where
  toFun g := (ρE g).restrictScalars ℚ
  map_one' := by ext w; simp
  map_mul' g₁ g₂ := by ext w; simp [map_mul]

/-- Rational `ker(f)`-invariants equipped with the descended `G_P`-representation along a
surjective homomorphism `f : G_K →* G_P`. -/
noncomputable def ratInvariantsRep {G_K G_P W : Type} [Group G_K] [Group G_P]
    [AddCommGroup W] [Module ℚ W]
    (f : G_K →* G_P) (hf : Function.Surjective f) (ρQ : Representation ℚ G_K W) :
    Representation ℚ G_P (Representation.invariants (ρQ.comp f.ker.subtype)) :=
  have hmem : ∀ (g : G_K) (w : Representation.invariants (ρQ.comp f.ker.subtype)),
      ρQ g w.1 ∈ Representation.invariants (ρQ.comp f.ker.subtype) := by
    intro g w k
    have hk : g⁻¹ * k.1 * g ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, k.2, mul_one, inv_mul_cancel]
    have h1 := w.2 ⟨g⁻¹ * k.1 * g, hk⟩
    change ρQ (g⁻¹ * k.1 * g) w.1 = w.1 at h1
    change ρQ k.1 (ρQ g w.1) = ρQ g w.1
    calc ρQ k.1 (ρQ g w.1)
        = ρQ (g * (g⁻¹ * k.1 * g)) w.1 := by rw [← mul_assoc, mul_inv_cancel_left]; simp [map_mul]
      _ = ρQ g (ρQ (g⁻¹ * k.1 * g) w.1) := by simp [map_mul]
      _ = ρQ g w.1 := by rw [h1]
  have hindep : ∀ (g₁ g₂ : G_K) (w : Representation.invariants (ρQ.comp f.ker.subtype)),
      f g₁ = f g₂ → ρQ g₁ w.1 = ρQ g₂ w.1 := by
    intro g₁ g₂ w heq
    have hk : g₂⁻¹ * g₁ ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
    have h1 := w.2 ⟨g₂⁻¹ * g₁, hk⟩
    change ρQ (g₂⁻¹ * g₁) w.1 = w.1 at h1
    calc ρQ g₁ w.1
        = ρQ (g₂ * (g₂⁻¹ * g₁)) w.1 := by rw [mul_inv_cancel_left]
      _ = ρQ g₂ (ρQ (g₂⁻¹ * g₁) w.1) := by simp [map_mul]
      _ = ρQ g₂ w.1 := by rw [h1]
  { toFun := fun gP =>
      { toFun := fun w => ⟨ρQ (Classical.choose (hf gP)) w.1, hmem _ w⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    map_one' := by
      ext w
      change ρQ (Classical.choose (hf 1)) w.1 = w.1
      rw [hindep (Classical.choose (hf 1)) 1 w (by rw [Classical.choose_spec (hf 1), map_one]),
        map_one]; rfl
    map_mul' := fun g₁ g₂ => by
      ext w
      change ρQ (Classical.choose (hf (g₁ * g₂))) w.1 =
        ρQ (Classical.choose (hf g₁)) (ρQ (Classical.choose (hf g₂)) w.1)
      rw [← Module.End.mul_apply, ← map_mul]
      exact hindep _ _ w (by
        rw [Classical.choose_spec (hf (g₁ * g₂)), map_mul,
          Classical.choose_spec (hf g₁), Classical.choose_spec (hf g₂)]) }

end BSDArtinCMRM
