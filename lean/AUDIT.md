# Kernel axiom audit

Lean reported dependencies for 29 distinct declarations in 27 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `EnhancerChannels.markovChainTreeTheorem` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.modelA_quasilinear` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.modelB_quasilinear` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.rem_swaps_vs_signed` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.table3_human_radon` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.table4_mouse_radon` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1A_activating_examples` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1A_multistate_degree` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1A_rational_collapse` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1A_repressing_example` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1B_equivalence` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1B_gauge` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1B_identification` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm1B_three_consequences` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm2_polII_flux` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm2_polII_witness` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm2_strict_chain` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm3A_radon_bound` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm3B_forster` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm3B_signRank_le` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm5_crossRatio_invariance` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm5_ordinal_invariance` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm5_projective_invariance` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.thm5_reversal_quadruple` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.tier1_iff_minors` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.tier2BWeak_iff_no_reversal` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.tier2B_iff_comonotone` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.tier2_iff_thm1B` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `EnhancerChannels.tier3_reversal_excludes` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
