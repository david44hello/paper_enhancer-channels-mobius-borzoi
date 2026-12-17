# Mammalian enhancer channels and zero-shot Borzoi collapse in Lean

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_enhancer-channels-mobius-borzoi).

Selected results from Theorems 1A, 1B, 2, 3A, 3B and 5 of the paper, the characterizations of the
kinetic tiers, and the Radon witnesses of Tables 3 and 4 are proved here in Lean 4. All rows but
one use only Lean's standard axioms; the Markov chain tree theorem that the proof of Theorem 1A uses
is proved here too. Theorem 3B's lower bound takes one published result as a stated hypothesis:
Forster's sign-rank bound.

Theorems 4A and 4B (asymptotic and minimax statistics) and the data analyses of the paper are not
part of this directory. The [guide](WHAT_TO_READ.md) lists every result with what it takes as given.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash, Python 3 and GNU coreutils. In
this directory run

```sh
bash scripts/check.sh
```

Lake uses the toolchain and dependencies pinned in this directory. The command checks the statement
hashes, builds the project and checks the axioms of each declaration in
[the map](CLAIM_MAP.tsv) against [AUDIT.md](AUDIT.md). A successful run ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
