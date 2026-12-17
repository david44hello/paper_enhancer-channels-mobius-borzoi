# A guide to the Lean proofs of Theorems 1A, 1B, 2, 3A, 3B and 5

Start with [the statements](EnhancerChannels/Paper/Statements.lean): one theorem per claim, named by
the theorem, part or table of the paper. The objects they use are defined in
[Defs/Basic.lean](EnhancerChannels/Defs/Basic.lean). [The map](CLAIM_MAP.tsv) links each claim to its
theorem, and lists the sentences that are not formalized, with the reason.

## The definitions

- An activity matrix is `Y : Matrix ι κ ℝ`, rows = enhancers, columns = promoters. `Mobius` is a real
  Möbius map `y ↦ (αy + β)/(γy + δ)` by its four coefficients; `det`, `PoleFreeOn`, `comp`, `inv` and
  `ProjEq` (equality in `PGL₂(ℝ)`) are its determinant, pole condition, composition, inverse and
  projective equality. `crossRatio` is `CR(y₁, y₂; y₃, y₄)`.
- `hadamardLift Y p q` is the matrix `M_pq = [1, Y·p, Y·q, Y·p ⊙ Y·q]`. The four statements of
  Theorem 1B are `ActivatingKARealization`, `PoleFreePGLRealization`, `HadamardRankThreeOriented`
  (with `IsOrientedNullMap`, the conditions on one null map) and `CrossRatioInvariant`.
- The tiers of Section 3 are `Tier1`, `Tier2`, `Tier2B`, its weak variant `Tier2BWeak`, and `Y4`
  (positive matrices whose columns take at least four values). Tier 2 takes enhancer strengths
  `u_e ≥ 0`, as in Theorem 1A.
- A promoter's Markov graph is `MarkovGraph` (states, arcs with source and target). `IsInTree` is a
  directed spanning tree rooted at a state, `kingAltmanWeight` and `kingAltmanNormaliser` are the
  tree sums `ρ_s` and `Z`, `IsStationary` is a stationary distribution, and `readout` is the output
  `∑ r_s π_s + ∑ φ_ℓ k_ℓ π_{src ℓ}`. `PolIIParams` holds the rates of the three-state Pol II cycle of
  Theorem 2, with `flux` its steady-state flux and `Admissible` its sign conditions.
- `IsQuasilinear`, `IsModelA` and `IsModelB` are the quasilinear `r`-cofactor class and Models A and
  B of Section 4; `SeparatesCut` and `RadonWitness` describe a Radon-bipartition witness.
  `signMatrix`, `signRank` and `specNorm` are the threshold sign matrix, its sign-rank and the
  spectral norm of Theorem 3B.
- `humanLogTable` and `mouseLogTable` are the printed log-activity values of Tables 3 and 4.

## What is proved

| Paper | Theorems | Takes as given |
|---|---|---|
| Proof of Theorem 1A: the Markov chain tree theorem | `markovChainTreeTheorem` | — |
| Theorem 1A | `thm1A_rational_collapse`, `thm1A_multistate_degree`, `thm1A_repressing_example`, `thm1A_activating_examples` | — |
| Theorem 1B | `thm1B_equivalence`, `thm1B_three_consequences`, `thm1B_identification`, `thm1B_gauge` | — |
| Section 3, the tiers | `tier1_iff_minors`, `tier2_iff_thm1B`, `tier2B_iff_comonotone`, `tier2BWeak_iff_no_reversal`, `tier3_reversal_excludes` | — |
| Remark 3.1 | `rem_swaps_vs_signed` | — |
| Theorem 2 | `thm2_strict_chain`, `thm2_polII_flux`, `thm2_polII_witness` | — |
| Section 4, Theorem 3A | `modelA_quasilinear`, `modelB_quasilinear`, `thm3A_radon_bound` | — |
| Theorem 3B | `thm3B_signRank_le` | — |
| Theorem 3B, lower bound on `r*` | `thm3B_forster` | Forster's theorem (`ForsterBound`) |
| Theorem 5 | `thm5_ordinal_invariance`, `thm5_reversal_quadruple`, `thm5_crossRatio_invariance`, `thm5_projective_invariance` | — |
| Tables 3 and 4 | `table3_human_radon`, `table4_mouse_radon` | — |

Scope limits include the following. `thm1B_gauge` proves that every `(λ, s, V*)`
in the stated ranges gives a physical realization; that these ranges are exactly the physical
gauges is not proved. `thm1A_activating_examples` checks the named examples; the word "strictly" of
"strictly contains" is not covered. `rem_swaps_vs_signed` gives the signed one-channel reversal;
that a `3 × 2` Radon witness suffices for `r* ≥ 2` under repression comes from Theorem 3A, and that
it is required is not proved. `thm3B_forster` covers Models A and B. The table rows prove that the printed point values separate
every bipartition, for some separating column, and hence exclude the quasilinear models with
`r ≤ 1` and `r ≤ 2`; they say nothing about the statistical confidence of the printed numbers.

## What is taken as given, with its source

It enters as a named hypothesis of the theorem that uses it, not as an axiom.

- `ForsterBound S`: for a sign matrix `S ∈ {−1, +1}^{m×n}`, `sign-rank(S) ≥ √(mn)/‖S‖`, with `‖S‖`
  the spectral norm. J. Forster, A linear lower bound on the unbounded error probabilistic
  communication complexity, J. Comput. System Sci. 65 (2002), 612–625, Theorem 2.2.

## Where a Lean proof takes another route

- The Markov chain tree theorem (`markovChainTreeTheorem`), which the printed proof of Theorem 1A
  cites, is proved: the tree sums balance every state by a bijection between trees with one added
  arc (both sides count the maps with one out-arc per state whose cycle passes through the state),
  and when `Z > 0` a maximum principle along a positive spanning tree shows that the generator's
  kernel is one-dimensional, so `π = ρ/Z`.
- Theorem 1A: each tree weight is a polynomial in `u` with nonnegative coefficients, of degree at
  most the number of modulated states other than the root; part (1) is the case of one modulated
  state. `Z > 0` comes from a spanning tree built from strong connectivity. The trichotomy uses
  `f(v) − f(u) = (b − ac)(v − u)/((1 + cu)(1 + cv))` instead of a derivative. In part (2), an empty
  state set admits no stationary distribution, and the statement holds with `P = 0`, `Q = 1`.
- Theorem 1B: the step from cross-ratios to a realization (4) ⇒ (1) builds the strengths from
  endpoint ratios of the columns instead of the printed pole relocation; the gauge statement then
  follows the printed `RP¹` pole relocation. Ranks are compared through an explicit invertible
  `4 × 4` change of coordinates. The cocycle identity uses that a Möbius map fixing three distinct
  sample values is a scalar.
- Theorem 2: rank `M_pq = 4` uses that both degree-one factors of the dual-step numerator are
  coprime to its denominator (the two non-cancellation conditions), and removes the single-step
  column by the rank invariance of Theorem 5(2). The strict chain uses an affine offset, the Pol II
  witness and a reciprocal reversal as witnesses at every size `E, P ≥ 4`.
- Section 3: Tier 2B and its weak variant use `u_e = ∑_p Y_ep` and Mathlib's monotone extension of a
  function from a finite set, composed with `exp` to keep values positive.
- Theorems 3A and 3B: Radon's theorem is Mathlib's `Convex.radon_partition`; Models A and B are
  shown to lie in the quasilinear class and Theorem 3A is applied to that class. The sign-rank bound
  factors the witness matrix through `ℝ^r × ℝ`.
- Tables 3 and 4: the separations are checked on the printed logarithms with exact decimal
  arithmetic and carried to `exp` by Theorem 5(1); a cut may be separated by another column than the
  one the paper lists.
- Theorem 5(2): the cross-ratio identity uses `g(a) − g(b) = det g · (a − b)/((γa + δ)(γb + δ))`.

## How the release was checked

All checks below ran on the Lean files of this release with Lean and Mathlib v4.35.0.

- `bash scripts/check.sh` from an empty build: the statement hashes match, the library builds, and
  `#print axioms` for all 29 theorems of [the map](CLAIM_MAP.tsv) agrees with [AUDIT.md](AUDIT.md).
  Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`; `thm3B_forster` also
  takes Forster's theorem as a stated hypothesis.
- The safe declarations of all 24 declaration-bearing modules (456 names) were exported and re-checked
  by independent kernels: leanchecker, leanchecker in paranoid mode, lean4lean, con-leche, con-ron,
  the bundled NanoDa and the standalone NanoDa 0.4.32 (two versions of one implementation). All seven
  checker runs passed. One compiler helper, on which no theorem depends, is excluded from both the
  replay and the export.
- `lake comparator`, with NanoDa 0.4.32 selected as in [the comparator guide](../comparator/README.md),
  passed in standard and in `--paranoid` mode: each of the 29 theorems is proved with exactly the
  statement in `comparator/Challenge.lean` and only the three standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
