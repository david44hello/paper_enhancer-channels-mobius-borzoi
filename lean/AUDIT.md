# Kernel axiom audit

Lean reported dependencies for 35 distinct declarations in 35 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 4.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `EnhancerChannels.markovChainTreeTheorem` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.models_quasilinear` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.rem_swaps_vs_signed` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.table3_human_radon` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.table4_mouse_radon` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1A_activating_subclass` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1A_multistate` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1A_repressing_example` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1A_single_state` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1B_cocycle` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1B_equivalence` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1B_gauge_family` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1B_identification` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm2_polII_flux` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm2_polII_witness` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm2_strict_chain` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm3A_radon_bound` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm3B_signRank` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm3B_spectral_bound` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm4A_inverse_not_admissible` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm4A_involution` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm4A_limit` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm4A_symmetry` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm4B_radon` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm4B_search` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm4B_swap` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm5_crossRatio_invariance` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm5_kernel_covariance` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm5_ordinal_invariance` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm5_projective_invariance` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.tier1_iff_minors` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.tier2BWeak_iff_no_reversal` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.tier2B_iff_comonotone` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.tier2_iff_thm1B` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.tier3_reversal_excludes` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
