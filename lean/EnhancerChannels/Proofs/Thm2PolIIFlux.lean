-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic

/-!
# Theorem 2: the King–Altman flux of the three-state Pol II cycle (proof)

Proof of `thm2_polII_flux` of `Paper/Statements.lean`, directly from the balance equations at
states `S₁` and `S₂` and the normalisation `π₀ + π₁ + π₂ = 1` (no matrix-tree theorem needed).
-/

@[expose] public section

namespace EnhancerChannels

/-- **Theorem 2**, the King–Altman steady-state flux of the three-state Pol II cycle. -/
theorem thm2_polII_flux_proved (kOn kRel kTerm kOff : ℝ) (hOn : 0 < kOn) (hRel : 0 < kRel)
    (hTerm : 0 < kTerm) (hOff : 0 ≤ kOff) (π : Fin 3 → ℝ)
    (hπ : (⟨![0, 1, 2, 1], ![1, 2, 0, 0]⟩ : MarkovGraph (Fin 3) (Fin 4)).IsStationary
      ![kOn, kRel, kTerm, kOff] π) :
    kTerm * π 2 = kTerm * kOn * kRel / (kTerm * (kOff + kRel) + kOn * (kTerm + kRel)) := by
  obtain ⟨-, hsum, hbal⟩ := hπ
  have h1 := hbal 1
  have h2 := hbal 2
  simp [Finset.sum_filter, Fin.sum_univ_succ] at h1 h2 hsum
  have hD : 0 < kTerm * (kOff + kRel) + kOn * (kTerm + kRel) := by
    have := mul_pos hTerm (add_pos_of_nonneg_of_pos hOff hRel)
    have := mul_pos hOn (add_pos hTerm hRel)
    linarith
  rw [eq_div_iff hD.ne']
  linear_combination (kTerm * (kOff + kRel) + kOn * kTerm) * h2 + kTerm * kRel * h1 +
    kTerm * kOn * kRel * hsum

end EnhancerChannels
