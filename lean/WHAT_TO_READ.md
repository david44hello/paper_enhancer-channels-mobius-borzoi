# What to read

## The short way

1. `EnhancerChannels/Paper/Statements.lean` holds the 28 compared statements.
2. The file `EnhancerChannels/Defs/Basic.lean` holds every definition that these statements use.
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED` or `NOT FORMALIZED`) and a note on its form.

`EnhancerChannels/Paper/Supporting.lean` holds seven smaller statements that are proved in the library and are not in the compared file. `EnhancerChannels/Defs/Trees.lean` has the tree sums that occur only in proofs. The folder `EnhancerChannels/Proofs/` holds the proofs.

## What is proved

| Paper | Lean | Outside result assumed |
| --- | --- | --- |
| Theorem 1A(1), rational collapse and trichotomy | `thm1A_single_state` | none |
| Theorem 1A(1), repressing example | `thm1A_repressing_example` | none |
| Theorem 1A(1), strict inclusions of the five printed families | `thm1A_activating_subclass` | none |
| Theorem 1A(2), input at `m` states | `thm1A_multistate` | none |
| Theorem 1B, equivalence of (1) to (4) | `thm1B_equivalence` | none |
| Theorem 1B(3), equal order and ties, cocycle identity | `thm1B_cocycle` | none |
| Theorem 1B, uniqueness of the strengths up to `PGL₂⁺(ℝ)` | `thm1B_identification` | none |
| Theorem 1B, gauge family `(λ, s, V*)` | `thm1B_gauge_family` | none |
| Theorem 2, strict chain of the tiers | `thm2_strict_chain` | none |
| Theorem 2, flux of the three-state cycle | `thm2_polII_flux` | none |
| Theorem 2, the witness with `rank M_pq = 4` | `thm2_polII_witness` | none |
| Section 4, Models A and B are quasilinear | `models_quasilinear` | none |
| Theorem 3A | `thm3A_radon_bound` | none |
| Tables 3 and 4, `r* ≥ 2` and `r* ≥ 3` for the printed values | `table3_human_radon`, `table4_mouse_radon` | none |
| Theorem 3B, sign-rank at most `r + 1` | `thm3B_signRank` | none |
| Theorem 3B, spectral lower bound on `r*` | `thm3B_spectral_bound` | none (Forster's theorem is proved in the library, with files from cslib-frontier) |
| Theorem 4A, symmetry, involution, and the example for a fixed `y` | `thm4A_symmetry`, `thm4A_involution`, `thm4A_inverse_not_admissible` | none |
| Theorem 4A, chi-square limit | `thm4A_limit` | none |
| Theorem 4B(1), fixed quadruple and search in the full matrix | `thm4B_swap`, `thm4B_search` | none |
| Theorem 4B(2) | `thm4B_radon` | none |
| Theorem 5(1) | `thm5_ordinal_invariance` | none |
| Theorem 5(2), cross-ratios, Tier 2, Hadamard rank 3, null map and null line | `thm5_crossRatio_invariance`, `thm5_projective_invariance`, `thm5_kernel_covariance` | none |

Not formalized: Remark 4.1 on the numbers of promoters in a witness, the remark in Theorem 3B on statistical certification by a union bound, the numerical fit of the statistic in Section 4, and the data analyses and model runs of Sections 5 and 6 and the appendix.

## Results that the paper cites

None of them is a hypothesis here.

**Forster's theorem** (Theorem 3B): every matrix of size `m × n` with entries `1` and `-1` has sign-rank at least `√(mn)` divided by its spectral norm (J. Forster, *A linear lower bound on the unbounded error probabilistic communication complexity*, J. Comput. System Sci. 65 (2002), 612–625). It is `forster_bound` in [Proofs/Forster.lean](EnhancerChannels/Proofs/Forster.lean). The proof is the one of Samuel Schlesinger in [cslib-frontier](https://github.com/cslib-community/cslib-frontier) (commit `f0eaf35eb76b`, Apache License 2.0). [EnhancerChannels/External](EnhancerChannels/External) holds the eight files that it needs. They are shortened to the declarations used here and adapted from Lean `v4.37.0` to `v4.35.0`. The first lines of each file name its source and its authors.

The Markov chain tree theorem is proved in the library (`markovChainTreeTheorem`), and Radon's theorem is part of Mathlib.

## How the statements express the paper

- **Tables.** An activity table is `Y : Matrix ι κ ℝ` with enhancers as rows and promoters as columns. `ι` and `κ` are arbitrary finite types, so `E = Fintype.card ι` and `P = Fintype.card κ`.
- **Möbius maps.** `Mobius` is a map `y ↦ (αy + β)/(γy + δ)` given by its four coefficients, and `ProjEq` is equality in `PGL₂(ℝ)`. `PoleFreeOn (sampleHull u)` says that there is no pole on the whole interval from the least to the greatest `u_e`.
- **Markov graphs.** `MarkovGraph` has states and arcs with a source and a target. Loops and parallel arcs are allowed. `IsStationary` is the definition by balance: nonnegative, total mass one, and equal flow out of and into every state. `IsSingleStateInput` collects the hypotheses of Theorem 1A(1). Existence and uniqueness of the stationary distribution are conclusions of the theorems.
- **The activating subclass.** Theorem 1A compares sets of functions of `u ≥ 0`. This matters for the driven cycles, whose arcs join different states here. Their output is bounded in `u`, so the function `u` itself is not among them. A single multiplicative table can still have a realization with `a, b, c > 0`: by Theorem 1B every such table with enough distinct values has one. The strict chain of classes of tables is Theorem 2.
- **Tiers.** `Tier1`, `Tier2` and `Tier2B` are the classes of Section 3, and `Y4` is the set of positive tables with at least four distinct values in each column. The strict chain is about their intersections with `Y4`.
- **Cofactors.** `IsQuasilinear r Y` is the class of Section 4, and `cofactorDim Y` is `r*(Y)`, the least such `r`. `thm3A_radon_bound` also proves that the least `r` is attained for every table. Theorem 3B is stated for the same class, so `r*` has one meaning everywhere.
- **Theorem 4A.** `profileStatistic` is the infimum of the weighted sum of squares over all admissible pairs. The limit law holds under the null hypothesis: the true values of the second column are the image of those of the first under an admissible map. The two promoters are different, because each column has its own errors. If both columns are the same data, the statistic is zero. The index of the limit is an arbitrary filter along which the noise scale tends to `0`. For each index the standardized errors are independent, and each one converges in distribution to `N(0, 1)`. That the Jacobian has full rank follows from three distinct values and is proved. `chiSquare k` is the law of the sum of the squares of `k` independent standard normal variables.
- **Theorem 4B.** `observationLaw σ B L` is the law of a table with independent entries `N(L e p, σ²/B)`. `HasTest` says that one test, possibly randomized, has both error probabilities at most `α`, uniformly over the null and over the alternative. `detectionThreshold` is the infimum of the margins `δ > 0` for which such a test exists. Each theorem gives constants `c, C > 0`, chosen before all other parameters, with `c · rate ≤ threshold ≤ C · rate`, and a test at every margin from `C · rate` on. The margins are differences of log-activities.
- **Search in the full matrix.** The paper speaks of an additive factor `√(log(EP))`. The rate in `thm4B_search` is `σ √((log(1/α) + log(EP))/B)`, so the term `log(EP)` is added under the root.
- **Theorem 4B(2).** `IsOrientedCutSystem` says that every bipartition of the `d + 1` enhancers belongs to exactly one column, with its high side given. So the columns are distinct, and their number `2^d - 1` is part of the conclusion.
- **Theorem 5.** A link in part (1) need only increase strictly on the values of its column. Each quadruple is a strict reversal after the calibration if and only if it was one before. In part (2) the links have no pole on the interval of their column.
- **The printed tables.** `humanLogTable` and `mouseLogTable` hold the printed log values of Tables 3 and 4 as exact decimal numbers. The theorems speak about these numbers. They say nothing about the uncertainty of the measurements.
- **Values that Lean fills in.** Division by zero, the logarithm of zero and the infimum of the empty set of real numbers are `0` in Lean. The hypotheses exclude these cases. Only `polePlus` is an extended real number. It is `+∞` if there is no pole, and this case is allowed. The denominators `1 + c u`, `Q(u)`, the one of the flux and those of the cross-ratio of distinct values are not zero under the hypotheses. The other conditions are `y_e > 0` and `g(y_e) > 0` in an admissible pair, positive standard deviations, `B ≥ 1`, `0 < α < 1/4`, `m, n ≥ 1` in the spectral bound. The set of possible `r` is never empty, and the set of margins with a test is not empty by the last part of each theorem in 4B.

## Where a proof takes another route

In these places other steps replace those of the paper. The theorems are the same.

- **Theorem 1A.** The tree sums balance every state by a bijection between trees with one added arc, and a maximum principle gives uniqueness (`Proofs/MarkovChainTree.lean`). The trichotomy uses the difference of two values and no derivative. The strict inclusion of the driven cycles holds because their outputs stay bounded, while `u` itself lies in the subclass (`Proofs/Stationary.lean`).
- **Theorem 1B.** The step from cross-ratios to a realization builds the strengths from the ends of the columns (`Proofs/Interpolate.lean`). The gauge family follows the printed relocation of the poles (`Proofs/GaugeFamily.lean`).
- **Theorem 2.** The recruitment-only column is removed by the rank invariance of Theorem 5(2). Then both factors of the numerator of the dual-step flux are coprime to its denominator, which gives rank 4 (`Proofs/Witness.lean`).
- **Theorem 3B.** For the quasilinear class the points above and below a threshold span disjoint convex sets, and a hyperplane separates them (`Proofs/CofactorDim.lean`).
- **Theorem 4A.** The paper follows a pair that almost minimizes the sum of squares. The Lean proof does not. The statistic is the squared distance of the standardized errors to the set of all standardized means, divided by the noise scale. This distance converges, uniformly on balls, to the distance to the tangent space at the true pair (`Proofs/ProfileGeometry.lean`, `Proofs/ProfileLimit.lean`). The convergence in distribution passes to the limit (`Proofs/WeakLimit.lean`), and the squared distance of a Gaussian vector to a subspace is chi-square (`Proofs/ChiSquareProjection.lean`).
- **Theorem 4B, upper bounds.** One rule serves all three cases: reject if the observed margins are large enough. It is right whenever all errors are small, and a union bound controls the errors (`Proofs/GaussianTables.lean`).
- **Theorem 4B, lower bounds.** A test must tell one Gaussian law from another one, or from an average of several, and the inner products of the densities show how small the margin may be. For swaps the null is the zero table, and the alternatives have one block of size `2 × 2` in disjoint places (`Proofs/SwapSearch.lean`). For the Radon rate there is one alternative with the margin `δ` in every column, and for each bipartition one table that differs from it in a single entry. This table is a limit of Model A tables with `d - 1` cofactors, for explicit points in `ℝ^(d-1)` (`Proofs/RadonRate.lean`).
- **Tables 3 and 4.** A bipartition may be separated by another column than the one that the paper lists.

## Checks

- `scripts/check.sh` compares the hashes of the statement files, scans the sources for open proofs, added axioms and unsafe constructs, builds everything, and compares Lean's axiom report for the 35 declarations of `CLAIM_MAP.tsv` with `AUDIT.md`.
- `lake comparator` takes the 28 statements from a file with open proofs and checks with Lean's kernel and with independent checkers that the library proves exactly these statements from the three standard axioms.
- `lake env lean PrintAxioms.lean` prints the 28 statements and their axioms.

None of these checks can tell whether a statement says what the paper says. For that, compare `Paper/Statements.lean` and `Defs/Basic.lean` with the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
