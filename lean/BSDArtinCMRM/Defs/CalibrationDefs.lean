-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDArtinCMRM.Defs.CoreMath
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace BSDArtinCMRM

open scoped BigOperators Matrix

/-! ### Statement-Level Definitions for Sections 4.1 and 5.1–5.3 (`CalibrationDefs.lean`)

`Challenge`-independent helper definitions for `CalibrationRetention.lean`:
- `IsSubmodularCost`: nonnegative normalized submodular set function on `Finset α` (`TeX 1835–1842`).
- `choquetPrefixSet`, `choquetSum`, `choquetGap`, `choquetIntegral`: finite-step Choquet / Lovász
  level-set cost functional `L(Z) = ∑_k (r_{k+1} - r_k) c({Z > r_k})` on a finite type `α`.
- `calibrationRank1Matrix`: the `2 × 2` positive-semidefinite rank-1 matrix `!![ϱ², ϱ; ϱ, 1]`
  from Lemma 5.2 (`TeX 3069–3076`).

Imports ONLY `BSDArtinCMRM.Defs.CoreMath` and Mathlib (ZERO `Proofs/` imports).
-/

/-- A normalized nonnegative submodular set function on `Finset α` (`TeX 1835–1842`):
`c ∅ = 0`, `0 ≤ c A`, and `c (A ∪ B) + c (A ∩ B) ≤ c A + c B`. Note that monotonicity of `c` is
NOT assumed (since subgraph costs `-deg sat H` need not be monotone). -/
structure IsSubmodularCost {α : Type*} [DecidableEq α] (c : Finset α → ℝ) : Prop where
  empty_eq : c ∅ = 0
  nonneg : ∀ A : Finset α, 0 ≤ c A
  submod : ∀ A B : Finset α, c (A ∪ B) + c (A ∩ B) ≤ c A + c B

/-- Prefix set `{a ∈ α | π⁻¹(a) < m}` attached to an ordering `π : Fin n ≃ α` and index `m : ℕ`. -/
def choquetPrefixSet {α : Type*} [Fintype α] {n : ℕ} (π : Fin n ≃ α) (m : ℕ) : Finset α :=
  Finset.univ.filter fun a => (π.symm a : ℕ) < m

/-- Linear marginal-cost pairing `∑_{k : Fin n} Z(π k) · (c(P_{k+1}(π)) - c(P_k(π)))` along an
ordering `π : Fin n ≃ α`. -/
def choquetSum {α : Type*} [Fintype α] {n : ℕ}
    (c : Finset α → ℝ) (Z : α → ℝ) (π : Fin n ≃ α) : ℝ :=
  ∑ k : Fin n, Z (π k) * (c (choquetPrefixSet π (k.1 + 1)) - c (choquetPrefixSet π k.1))

/-- Nonnegative level-set step width `Z(π k) - Z(π (k + 1))` (with `Z(π n) := 0`) for an ordering
`π : Fin n ≃ α`. -/
def choquetGap {α : Type*} {n : ℕ} (Z : α → ℝ) (π : Fin n ≃ α) (k : Fin n) : ℝ :=
  Z (π k) - if h : k.1 + 1 < n then Z (π ⟨k.1 + 1, h⟩) else 0

/-- Canonical finite-step Choquet integral `L(Z) = max_{π : Fin |α| ≃ α} choquetSum c Z π` on a
finite type `α`. For any submodular cost `c`, `CalibrationRetention.lean` proves this equals
`choquetSum c Z π` and `∑ k, choquetGap Z π k * c (choquetPrefixSet π (k + 1))` for every
decreasing ordering `π` of `Z`. -/
noncomputable def choquetIntegral {α : Type*} [Fintype α] [DecidableEq α]
    (c : Finset α → ℝ) (Z : α → ℝ) : ℝ :=
  have hne : (Finset.univ : Finset (Fin (Fintype.card α) ≃ α)).Nonempty := by
    obtain ⟨e⟩ := Fintype.truncEquivFin α
    exact ⟨e.symm, Finset.mem_univ _⟩
  Finset.univ.sup' hne fun π => choquetSum c Z π

/-- The `2 × 2` positive-semidefinite rank-1 density matrix `!![ϱ², ϱ; ϱ, 1]` from Lemma 5.2
(`sc:calibration`, `TeX 3069–3076`). -/
def calibrationRank1Matrix (ϱ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ϱ ^ 2, ϱ; ϱ, 1]

end BSDArtinCMRM
