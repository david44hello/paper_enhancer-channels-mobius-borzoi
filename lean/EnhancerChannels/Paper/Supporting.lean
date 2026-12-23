-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Defs.Trees
public import EnhancerChannels.Proofs.Chain
public import EnhancerChannels.Proofs.MarkovChainTree
public import EnhancerChannels.Proofs.RadonBound
public import EnhancerChannels.Proofs.TierCharacterizations

/-!
# Supporting statements

Smaller claims of the paper that are proved in this library and are not part of the compared file: the Markov chain tree
theorem, which the paper cites in the proof of Theorem 1A, the descriptions of the tiers in Section 3, and Remark 3.1.
-/

@[expose] public section

namespace EnhancerChannels

open Matrix MarkovGraph

/-- **Proof of Theorem 1A**, the Markov chain tree theorem, which the paper cites: for nonnegative rates with positive
normaliser every stationary distribution is `π_s = ρ_s / Z`. -/
theorem markovChainTreeTheorem {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (G : MarkovGraph V A) :
    MarkovChainTreeTheorem G :=
  markovChainTreeTheorem_proved G

section Tiers
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Section 3**: a positive table with at least one row and one column lies in Tier 1 if and only if all `2 × 2` minors vanish. -/
theorem tier1_iff_minors (Y : Matrix ι κ ℝ) (hpos : IsPositive Y) [Nonempty ι] [Nonempty κ] :
    Y ∈ Tier1 ↔ ∀ e₁ e₂ p q, Y e₁ p * Y e₂ q = Y e₁ q * Y e₂ p :=
  tier1_iff_minors_proved Y hpos

/-- **Section 3**: on `𝒴₄` with `E ≥ 4` and `P ≥ 2`, a table lies in Tier 2 if and only if statement (1) of Theorem 1B holds. -/
theorem tier2_iff_thm1B (Y : Matrix ι κ ℝ) (hY : Y ∈ Y4) (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) :
    Y ∈ Tier2 ↔ ActivatingKARealization Y :=
  tier2_iff_thm1B_proved Y hY hE hP

/-- **Section 3**: a positive table lies in Tier 2B if and only if all columns have the same strict order and the same ties. -/
theorem tier2B_iff_comonotone (Y : Matrix ι κ ℝ) (hpos : IsPositive Y) : Y ∈ Tier2B ↔ StrictlyComonotone Y :=
  tier2B_iff_comonotone_proved Y hpos

/-- **Section 3**: with weakly increasing responses the condition is that no strict `2 × 2` reversal occurs. -/
theorem tier2BWeak_iff_no_reversal (Y : Matrix ι κ ℝ) (hpos : IsPositive Y) :
    Y ∈ Tier2BWeak ↔ ∀ e₁ e₂ p q, 0 ≤ (Y e₁ p - Y e₂ p) * (Y e₁ q - Y e₂ q) :=
  tier2BWeak_iff_no_reversal_proved Y hpos

/-- **Section 3**, Tier 3: a strict `2 × 2` reversal excludes all strictly and all weakly increasing one-dimensional models. -/
theorem tier3_reversal_excludes (Y : Matrix ι κ ℝ) (h : HasStrictReversal Y) : Y ∉ Tier2B ∧ Y ∉ Tier2BWeak :=
  tier3_reversal_excludes_proved Y h

end Tiers

/-- **Remark 3.1**: a model with one channel and a negative weight can produce a strict `2 × 2` reversal. So one swap does not
prove `r* ≥ 2` if repression is allowed. -/
theorem rem_swaps_vs_signed : ∃ Y : Matrix (Fin 2) (Fin 2) ℝ, HasStrictReversal Y ∧ IsModelA 1 Y :=
  rem_swaps_vs_signed_proved

end EnhancerChannels
