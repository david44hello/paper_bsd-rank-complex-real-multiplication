# Birch and Swinnerton-Dyer Rank Conjecture Proven in Every Dimension for Complex and Real Multiplication

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/FKWYD.RGOJR  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25643918  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25501471

## Abstract

We prove the Birch and Swinnerton-Dyer rank conjecture in every dimension for two broad families of abelian varieties over number fields, together with the equivariant Birch–Swinnerton-Dyer–Deligne–Gross rank formula under the hypotheses below. First, for any number field F, any abelian variety A/F of dimension g ≥ 1 with potential complex multiplication, any finite Galois extension P/F, and any finite-dimensional complex representation ρ of G = Gal(P/F), the twisted L-function L(A/F, ρ, s) continues analytically to ℂ and satisfies ord_{s=1} L(A/F, ρ, s) = dim_ℂ Hom_G(ρ, A(P) ⊗_ℤ ℂ), where A(P) is the Mordell–Weil group; in particular, rank_ℤ A(F) = ord_{s=1} L(A/F, s). Second, for any totally real or complex-multiplication (CM) number field F, any g-dimensional abelian variety A/F with an F-rational action of a totally real field E of degree g fixed pointwise by the Rosati involution of an F-rational polarization, any finite Galois extension P/F abelian over an intermediate totally real or CM field Galois over F, every real embedding σ : E ↪ ℝ, and every finite-dimensional complex representation ρ of G = Gal(P/F), the factor L(A/F, σ, ρ, s) continues analytically to ℂ and satisfies ord_{s=1} L(A/F, σ, ρ, s) = dim_ℂ Hom_G(ρ, (A(P) ⊗_ℤ ℚ) ⊗_{E,σ} ℂ); the same equivariant and rank equalities hold over every intermediate field Y of P/F, and the total equalities extend to any abelian variety F-isogenous to a finite product of potentially CM and self-adjoint RM abelian varieties of these types (with individual real-embedding equalities factorwise on each RM factor). The leading coefficient formula is not addressed here.

## Lean 4 Verification

**Partial Lean 4 formalization (repaired formalization forthcoming).** Lean 4 source: https://github.com/david44hello/paper_bsd-rank-complex-real-multiplication/tree/main/lean (checked with Lean 4, `lake comparator`, and `nanoda 0.4.32`). This formalization proves 78 supporting lemmas, theorems, and consistency witnesses across Sections 2–6 from Lean's three standard axioms (75 unaffected by the `sec4b` bug below, plus 3 assembly wrappers for `prop64_from_separated_inputs`). **Important limitations:** (1) the 10 conditional headline deductions for Theorems 1.1–1.2, Theorem 2.4, and Theorem 2.6(i)–(ii) (along with `prop64_from_separated_inputs` and its 2 assembly wrappers) are currently **vacuous for positive analytic rank (`r > 0`)** due to a quantifier bug in `Inputs.Prop64SeparatedInputs.sec4b` that forces `r = 0`; and (2) beyond the 15 cited papers and concrete arithmetic-geometry realizations, additional steps proved in this paper itself remain packaged inside the typed input structures rather than proved in Lean. The leading-coefficient formula is not formalized. A repaired formalization fixing the `sec4b` quantifier bug and closing the remaining own-paper steps is forthcoming.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bsd-rank-complex-real-multiplication/

## Contents

- `paper/bsd_rank_complex_real_multiplication.pdf`: the paper (v2, 58 pages).
- `paper/bsd_rank_complex_real_multiplication.tex`: its LaTeX source.
- `paper/fig1_cm_scope.pdf, paper/fig2_rm_scope.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd-rank-complex-real-multiplication/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd-rank-complex-real-multiplication/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-21 18:38:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981106** (`2026-12-21 21:48:21 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd-rank-complex-real-multiplication/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd-rank-complex-real-multiplication/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 01:26:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981628** (`2026-12-26 01:58:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
