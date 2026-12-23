# Mammalian Enhancers Use at Least Three Channels While Zero-Shot Borzoi Collapses to One

Lean 4 proofs of the eight theorems of the paper with this title by Dave Goel (version 2, [doi:10.5281/zenodo.25327197](https://doi.org/10.5281/zenodo.25327197)), except a remark on statistical certification in Theorem 3B. One result of another author, Forster's theorem on sign-ranks, is assumed in one of them.

The paper asks how many independent channels a table of enhancer and promoter activities needs. The theorems are pure mathematics about such tables: Markov cycles whose input enters at one state give Möbius maps or constants, a rank test with orientation and cross-ratios recognize tables with one activating channel, Radon's theorem gives lower bounds on the number of channels, and two results on Gaussian noise describe how well this can be tested. The data analyses of the paper are not part of this repository. Only the printed values of its Tables 3 and 4 enter, as numbers.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and twenty-eight theorems. It imports Mathlib only. The library in `lean/EnhancerChannels/` proves the theorems, and `lean/RegistrySolution.lean` collects them.

1. **Theorem 1A, rational collapse.** For a finite strongly connected Markov graph whose input $`u \ge 0`$ enters linearly at one state, with positive constant rates out of all other states and nonnegative output weights, the stationary output is $`(a + bu)/(1 + cu)`$ with $`a, b, c \ge 0`$, and the sign of $`b - ac`$ decides whether it increases, decreases or is constant (`thm1A_single_state`). An example decreases (`thm1A_repressing_example`). As functions of $`u`$, the increasing responses strictly contain five standard families, the last one being the increasing responses of driven cycles whose arcs join different states (`thm1A_activating_subclass`). Input at $`m`$ states gives a quotient of polynomials of degree at most $`m`$, wherever all rates out of these states are positive (`thm1A_multistate`).
2. **Theorem 1B, tables with one activating channel.** For positive tables with $`E \ge 4`$, $`P \ge 2`$ and at least four distinct values in each column, four descriptions are equivalent (`thm1B_equivalence`). For the tables that satisfy them, the null maps obey the cocycle identity (`thm1B_cocycle`), the strengths are unique up to one Möbius map (`thm1B_identification`), and there is an explicit family of physical realizations with three parameters (`thm1B_gauge_family`).
3. **Theorem 2, four tiers.** Among the positive tables with at least four distinct values in each column, the four classes form a strict chain for every size $`E, P \ge 4`$ (`thm2_strict_chain`). The flux of a cycle with three states (`thm2_polII_flux`) separates the second class from the third (`thm2_polII_witness`).
4. **Theorem 3A, the Radon bound.** If every bipartition of $`d + 1 \ge 3`$ enhancers is strictly separated by some promoter, then every quasilinear model needs at least $`d`$ cofactors, $`r^* \ge d`$ (`thm3A_radon_bound`). The class contains Models A and B of the paper (`models_quasilinear`). The printed values give $`r^* \ge 2`$ for Table 3 (`table3_human_radon`) and $`r^* \ge 3`$ for Table 4, on which the title rests (`table4_mouse_radon`).
5. **Theorem 3B, the spectral bound.** Take a table with a quasilinear model with $`r`$ cofactors, and thresholds that no entry of a submatrix meets. Then the sign matrix $`S`$ of this submatrix has sign-rank at most $`r + 1`$ (`thm3B_signRank`). With Forster's theorem as a hypothesis, submatrices of size $`m \times n`$ with $`m, n \ge 1`$ and such thresholds give $`r^* \ge \lceil \sqrt{mn}/\|S\| \rceil - 1`$ (`thm3B_spectral_bound`).
6. **Theorem 4A, a test for one channel.** The profile-likelihood statistic is symmetric in the two promoters (`thm4A_symmetry`), its admissible pairs have an involution (`thm4A_involution`), which cannot be replaced by inverting the map alone (`thm4A_inverse_not_admissible`). Suppose that the true values of one promoter are the image of those of another promoter under an admissible Möbius map, with at least four distinct values. If the errors are independent and asymptotically Gaussian and the noise scale tends to zero, the statistic converges in distribution to chi-square with $`E - 3`$ degrees of freedom (`thm4A_limit`).
7. **Theorem 4B, detection thresholds** up to constants, for error probabilities $`0 < \alpha < 1/4`$: for a swap on a fixed quadruple (`thm4B_swap`), for a swap anywhere in an $`E \times P`$ table (`thm4B_search`), and for $`r^* \ge d`$ against Model A with at most $`d - 1`$ cofactors, for $`d \ge 2`$ and one pre-selected column with a given orientation for each bipartition (`thm4B_radon`).
8. **Theorem 5, calibration.** Links that increase strictly on the values of their column keep each reversal and each Radon witness (`thm5_ordinal_invariance`). A Möbius link with nonzero determinant and without a pole at four distinct values keeps their cross-ratio (`thm5_crossRatio_invariance`). Links with positive determinant and without a pole on the interval of their column move the null line by one invertible matrix (`thm5_kernel_covariance`). For tables as in item 2, and if the new values are positive, they keep membership in the second class and Hadamard rank 3 (`thm5_projective_invariance`).

## The result of another author that is assumed

| Hypothesis | Source |
| --- | --- |
| `ForsterTheorem` | J. Forster, *A linear lower bound on the unbounded error probabilistic communication complexity*, J. Comput. System Sci. 65 (2002), 612–625: a sign matrix $`S`$ of size $`m \times n`$ has sign-rank at least $`\sqrt{mn}/\|S\|`$ |

Only `thm3B_spectral_bound` uses it. The bounds on $`r^*`$ in Theorem 3A and for the two tables do not.

The guide in the [`lean` folder](lean/README.md) explains the definitions, the structure of the proofs and where they take another route than the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
