# Mammalian Enhancers Use at Least Three Channels While Zero-Shot Borzoi Collapses to One: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_enhancer-channels-mobius-borzoi).

This folder proves the eight theorems of the paper (1A, 1B, 2, 3A, 3B, 4A, 4B and 5), except a remark on statistical certification in Theorem 3B, in Lean 4, for the objects of the paper itself: finite Markov graphs with their stationary distributions, tables of real numbers, Möbius maps, quasilinear models with `r` cofactors, Gaussian and asymptotically Gaussian errors, and randomized tests. It also proves `r* ≥ 2` for the printed values of Table 3 and `r* ≥ 3` for those of Table 4.

One result of another author is not proved here. It is written as an explicit hypothesis of the one theorem that uses it:

- `ForsterTheorem`, the lower bound for the sign-rank of a sign matrix by its spectral norm (J. Forster, J. Comput. System Sci. 65 (2002), 612–625), in `thm3B_spectral_bound`.

Everything else that these theorems need is proved in Lean, and no step of the paper is assumed. The data analyses of the paper are not part of this folder.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements, the hypothesis and the places where a proof takes another route than the paper.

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
