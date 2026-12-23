-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 2: the flux of the three-state Pol II cycle

Directly from the balance equations and the total mass one. No tree sums are needed. The denominator `D` is positive exactly if
`k_on > 0` or `k_off + k_rel > 0`. If both fail, every distribution on `S₀` and `S₁` is stationary.
-/

@[expose] public section

namespace EnhancerChannels

/-- The three-state Pol II cycle: `S₀ → S₁`, `S₁ → S₂`, `S₂ → S₀`, `S₁ → S₀`. -/
theorem polII_balance {kOn kRel kTerm kOff : ℝ} {π : Fin 3 → ℝ} :
    (⟨![0, 1, 2, 1], ![1, 2, 0, 0]⟩ : MarkovGraph (Fin 3) (Fin 4)).IsStationary ![kOn, kRel, kTerm, kOff] π ↔
      (∀ s, 0 ≤ π s) ∧ π 0 + π 1 + π 2 = 1 ∧ kOn * π 0 = kTerm * π 2 + kOff * π 1 ∧
        (kRel + kOff) * π 1 = kOn * π 0 ∧ kTerm * π 2 = kRel * π 1 := by
  unfold MarkovGraph.IsStationary
  refine and_congr_right fun _ => and_congr (by rw [Fin.sum_univ_three]) ?_
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  simp [Finset.sum_filter, Fin.sum_univ_succ, add_mul]

theorem polII_den_pos {kOn kRel kTerm kOff : ℝ} (hOn : 0 ≤ kOn) (hRel : 0 ≤ kRel) (hTerm : 0 < kTerm) (hOff : 0 ≤ kOff)
    (hlive : 0 < kOn ∨ 0 < kOff + kRel) : 0 < kTerm * (kOff + kRel) + kOn * (kTerm + kRel) := by
  rcases hlive with h | h <;> positivity

theorem thm2_flux_proved (kOn kRel kTerm kOff : ℝ) (hOn : 0 ≤ kOn) (hRel : 0 ≤ kRel) (hTerm : 0 < kTerm) (hOff : 0 ≤ kOff)
    (hlive : 0 < kOn ∨ 0 < kOff + kRel) :
    (∃! π, (⟨![0, 1, 2, 1], ![1, 2, 0, 0]⟩ : MarkovGraph (Fin 3) (Fin 4)).IsStationary ![kOn, kRel, kTerm, kOff] π) ∧
    ∀ π, (⟨![0, 1, 2, 1], ![1, 2, 0, 0]⟩ : MarkovGraph (Fin 3) (Fin 4)).IsStationary ![kOn, kRel, kTerm, kOff] π →
      kTerm * π 2 = kTerm * kOn * kRel / (kTerm * (kOff + kRel) + kOn * (kTerm + kRel)) := by
  have hD := polII_den_pos hOn hRel hTerm hOff hlive
  have hsol : ∀ π, (⟨![0, 1, 2, 1], ![1, 2, 0, 0]⟩ : MarkovGraph (Fin 3) (Fin 4)).IsStationary ![kOn, kRel, kTerm, kOff] π →
      π = ![kTerm * (kOff + kRel) / (kTerm * (kOff + kRel) + kOn * (kTerm + kRel)),
        kOn * kTerm / (kTerm * (kOff + kRel) + kOn * (kTerm + kRel)),
        kOn * kRel / (kTerm * (kOff + kRel) + kOn * (kTerm + kRel))] := fun π hπ => by
    obtain ⟨-, hsum, -, h1, h2⟩ := polII_balance.1 hπ
    funext s
    fin_cases s
    · change π 0 = _ / _
      rw [eq_div_iff hD.ne']
      linear_combination (-kTerm - kRel) * h1 - (kOff + kRel) * h2 + kTerm * (kOff + kRel) * hsum
    · change π 1 = _ / _
      rw [eq_div_iff hD.ne']
      linear_combination kTerm * h1 - kOn * h2 + kTerm * kOn * hsum
    · change π 2 = _ / _
      rw [eq_div_iff hD.ne']
      linear_combination (kOff + kRel + kOn) * h2 + kRel * h1 + kOn * kRel * hsum
  refine ⟨⟨_, polII_balance.2 ⟨fun s => ?_, ?_, ?_, ?_, ?_⟩, hsol⟩, fun π hπ => ?_⟩
  · fin_cases s
    · exact div_nonneg (by positivity) hD.le
    · exact div_nonneg (by positivity) hD.le
    · exact div_nonneg (by positivity) hD.le
  · change _ / _ + _ / _ + _ / _ = (1 : ℝ)
    rw [← add_div, ← add_div, div_eq_one_iff_eq hD.ne']
    ring
  · change kOn * (_ / _) = kTerm * (_ / _) + kOff * (_ / _)
    ring
  · change (kRel + kOff) * (_ / _) = kOn * (_ / _)
    ring
  · change kTerm * (_ / _) = kRel * (_ / _)
    ring
  · rw [hsol π hπ]
    change kTerm * (_ / _) = _
    ring

end EnhancerChannels
