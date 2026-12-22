# Birch and Swinnerton-Dyer Rank Conjecture Proven in Every Dimension for Complex and Real Multiplication

**Author:** Dave Goel  
**Version:** v1 (December 21, 2026, 18:28 UTC)  
**Zenodo DOI:** https://doi.org/10.5281/zenodo.25501472 (latest version: https://doi.org/10.5281/zenodo.25501471)  
**MSC 2020:** 11G40 (Primary); 11G10, 11G15, 11F80 (Secondary)

## Abstract

We prove the Birch and Swinnerton-Dyer rank conjecture and the equivariant Birch–Swinnerton-Dyer–Deligne–Gross rank conjecture for every abelian variety with potential complex multiplication of arbitrary dimension over every number field, and for every abelian variety with self-adjoint real multiplication of degree equal to its dimension (self-adjoint $`\mathrm{GL}_2`$-type) over every totally real or CM number field. For any number field $`F`$ of arbitrary signature, any abelian variety $`A/F`$ with potential complex multiplication, any finite Galois extension $`P/F`$ (without solvability or CM restrictions), and any finite-dimensional complex representation $`\rho`$ of $`\operatorname{Gal}(P/F)`$, we prove that the order of vanishing of the twisted $`L`$-function $`L(A/F,\rho,s)`$ at $`s=1`$ equals the multiplicity of $`\rho`$ in $`A(P)\otimes_{\mathbb{Z}}\mathbb{C}`$; in particular, $`\operatorname{rank} A(F)=\operatorname{ord}_{s=1}L(A/F,s)`$. For any totally real or CM field $`F`$ and any abelian variety $`A/F`$ of arbitrary dimension with $`F`$-rational self-adjoint real multiplication by a totally real field $`E`$ of degree $`\dim A`$, we prove $`\operatorname{rank} A(F)=\operatorname{ord}_{s=1}L(A/F,s)`$, separate the individual coefficient-field embeddings $`\sigma\colon E\hookrightarrow\mathbb{R}`$, and establish the equivariant Artin rank formula for every finite Galois extension $`P/F`$ that is abelian over a totally real or CM intermediate field Galois over $`F`$, as well as for all intermediate fields and $`F`$-isogenous products. The leading coefficient formula remains open.

## Contents

- `bsd_rank_complex_real_multiplication_v1.pdf` — Preprint PDF (53 pages).
- `bsd_rank_complex_real_multiplication_v1.tex` — Self-contained LaTeX source (`amsart`, builds cleanly with `latexmk -pdf` or `pdflatex`).
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps).

## Build Instructions

```bash
latexmk -pdf -interaction=nonstopmode bsd_rank_complex_real_multiplication_v1.tex
```

## Status

Lean formalization forthcoming.

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-21 18:38:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981106** (`2026-12-21 21:48:21 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
