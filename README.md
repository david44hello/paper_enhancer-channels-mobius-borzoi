# Mammalian Enhancers Use at Least Three Channels While Zero-Shot Borzoi Collapses to One

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/HNBLV.PEPKY  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25454811  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25327197

## Abstract

How many independent enhancer channels govern mammalian enhancer–promoter compatibility? Multiplicative scaling accounts for most variance in combinatorial reporter assays, yet a reproducible residual persists. Linear matrix rank cannot separate one-dimensional curved promoter saturation from multi-channel regulation, because nonlinear promoter responses break linear rank. Using Kirchhoff's matrix-tree theorem, we show that any finite Markov promoter cycle with linear enhancer input at one state reduces to a Möbius map in PGL₂(ℝ) or a constant, at or away from equilibrium. This yields an exact test by Hadamard rank 3 and orientation, and separates four kinetic tiers. For general monotone links and signed repression, a Quasilinear Radon-Bipartition Theorem bounds the channel count r* from below, with a matching minimax detection rate against linear-index models. Re-splitting 5.55 million human K562 STARR-seq barcodes exposes a 2.2×–6.9× full-pool standard-error understatement in shared-barcode replicates, while native mouse Tfcp2l1 SuRE screens certify r* ≥ 3. On 1,440 chimeric passes and 40 endogenous GABPA edits, Calico's Borzoi captures endogenous motifs yet collapses chimerically to one-dimensional saturation.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_enhancer-channels-mobius-borzoi/tree/v2/lean (Theorems 1A, 1B, 2, 3A, 3B, 4A, 4B, and 5, and the bounds on r* for the printed values of Tables 3 and 4, stated as 28 theorems and checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000157&version=1). They are proved using only Lean's three standard axioms, and no published result is assumed. Forster's sign-rank theorem [Forster 2002], which the spectral bound in Theorem 3B needs, is proved as well, with files from the public library cslib-frontier. The data analyses, the numerical fit of Q_PGL2, and Remark 4.1 are not formalized.

## Contents

- `paper/enhancer_channels_mobius_borzoi_v2.pdf`: the paper (v2, 19 pages).
- `paper/enhancer_channels_mobius_borzoi_v2.tex`: its LaTeX source.
- `paper/figs/fig1_before_after.pdf, paper/figs/fig2_barcode_and_radon.pdf, paper/figs/fig3_borzoi_divergence.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 12:50:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
