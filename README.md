# Mammalian Enhancers Use at Least Three Channels While Zero-Shot Borzoi Collapses to One

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Mammalian Enhancers Use at Least Three Channels While Zero-Shot Borzoi Collapses to One*.

## Summary

Linear matrix rank cannot separate one-dimensional curved promoter saturation from multi-channel enhancer regulation, because nonlinear promoter responses break linear rank. Using Kirchhoff's matrix-tree theorem, we show that any finite Markov promoter cycle with linear enhancer input at one state reduces to a Möbius map in `PGL₂(ℝ)`, at or away from equilibrium, yielding an exact Hadamard rank-`3` test and separating four kinetic tiers. For general monotone links and signed repression, a Quasilinear Radon-Bipartition Theorem bounds the channel count `r*` from below at a matching minimax rate. Re-splitting `5.55` million human K562 STARR-seq barcodes exposes a `2.2×–6.9×` full-pool standard-error understatement in shared-barcode replicates, while native mouse *Tfcp2l1* SuRE screens certify `r* ≥ 3`. On `1,440` chimeric passes and `40` endogenous *GABPA* edits, Calico's Borzoi captures endogenous motifs yet collapses chimerically to one-dimensional saturation.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/enhancer_channels_mobius_borzoi_v1.pdf` | Frozen `v1` manuscript PDF (19 pages) |
| `paper/enhancer_channels_mobius_borzoi.tex` | Public LaTeX source for `v1` |
| `paper/figs/` | Three publication figure PDFs (`fig1_before_after.pdf`, `fig2_barcode_and_radon.pdf`, `fig3_borzoi_divergence.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`29` distinct mapped declarations across `26` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`29` distinct declarations across `27` mapped rows of `35` total rows: `28` unconditional + `1` conditional on Forster's sign-rank theorem, `0` custom axioms; Theorems 4A and 4B and the data analyses remain in paper):** The formalized parts of Theorems 1A, 1B, 2, 3A, 3B, and 5 and the point-value Radon witnesses of Tables 3 and 4 are proved in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`. They follow from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`), and the lower bound of Theorem 3B for Models A and B also uses Forster's sign-rank theorem as an explicit hypothesis; the Markov chain tree theorem used for Theorem 1A is proved as well. Theorems 4A and 4B and the empirical data analyses are not formalized. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
