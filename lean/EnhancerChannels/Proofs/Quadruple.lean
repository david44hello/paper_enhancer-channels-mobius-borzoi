-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic

/-!
# Theorem 5(1) for one fixed quadruple

A strictly increasing calibration link in each column keeps every strict `2 × 2` reversal.
-/

@[expose] public section

namespace EnhancerChannels

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

-- The section binders are kept so that the type matches the statement exactly.
set_option linter.unusedSectionVars false in
theorem thm5_reversal_quadruple_proved (Y : Matrix ι κ ℝ) (h : κ → ℝ → ℝ)
    (hh : ∀ p, StrictMono (h p)) (e₁ e₂ : ι) (p q : κ) :
    (h p (Y e₂ p) < h p (Y e₁ p) ∧ h q (Y e₁ q) < h q (Y e₂ q)) ↔
      (Y e₂ p < Y e₁ p ∧ Y e₁ q < Y e₂ q) := by
  rw [(hh p).lt_iff_lt, (hh q).lt_iff_lt]

end EnhancerChannels
