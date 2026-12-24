<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000157](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000157&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_enhancer-channels-mobius-borzoi/
<!-- LIVE-LINKS-END -->

# Mammalian Enhancers Use at Least Three Channels While Zero-Shot Borzoi Collapses to One: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_enhancer-channels-mobius-borzoi).

This folder proves the eight theorems of the paper (1A, 1B, 2, 3A, 3B, 4A, 4B and 5), except a remark on statistical certification in Theorem 3B, in Lean 4, for the objects of the paper itself: finite Markov graphs with their stationary distributions, tables of real numbers, Möbius maps, quasilinear models with `r` cofactors, Gaussian and asymptotically Gaussian errors, and randomized tests. It also proves `r* ≥ 2` for the printed values of Table 3 and `r* ≥ 3` for those of Table 4.

Everything that these theorems need is proved in Lean. No step of the paper and no result of another author is assumed. Forster's theorem, the lower bound for the sign-rank of a sign matrix by its spectral norm (J. Forster, J. Comput. System Sci. 65 (2002), 612–625), is needed in `thm3B_spectral_bound`. Its proof comes from the public library [cslib-frontier](https://github.com/cslib-community/cslib-frontier), by Samuel Schlesinger. The eight files in [EnhancerChannels/External](EnhancerChannels/External) are shortened copies of files of this library, adapted to Lean `v4.35.0`, and [NOTICE](../NOTICE) names the source. Not formalized are Remark 4.1 on the numbers of promoters in a witness, the remark in Theorem 3B on statistical certification by a union bound, the numerical fit of the statistic in Section 4, and the data analyses and model runs of the paper.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements and the places where a proof takes another route than the paper.

`RegistryChallenge.lean` is the one file with open proofs. It states the 28 compared theorems, with all definitions, for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 35 distinct declarations across 35 mapped rows (4 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the 28 statements, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
