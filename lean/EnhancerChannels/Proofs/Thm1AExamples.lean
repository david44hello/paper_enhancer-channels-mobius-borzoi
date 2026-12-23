-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic

/-!
# Theorem 1A: the repressing and activating examples (proofs)

The formula in `thm1A_repressing_example` and one step of `thm1A_activating_subclass` of
`Paper/Statements.lean`. Both are direct algebra; the repressing example uses only the balance
equation at state `A` and the normalisation `π_A + π_B = 1`.
-/

@[expose] public section

namespace EnhancerChannels

/-- **Theorem 1A(1)**, repressing example: `π_A = 1/(2 + u)`. -/
theorem thm1A_repressing_example_proved (u : ℝ) (hu : 0 ≤ u) (π : Fin 2 → ℝ)
    (hπ : (⟨![0, 1], ![1, 0]⟩ : MarkovGraph (Fin 2) (Fin 2)).IsStationary ![1 + u, 1] π) :
    π 0 = 1 / (2 + u) := by
  obtain ⟨-, hsum, hbal⟩ := hπ
  have h0 := hbal 0
  simp [Finset.sum_filter, Fin.sum_univ_two] at h0 hsum
  rw [eq_div_iff (by linarith : (0 : ℝ) < 2 + u).ne']
  linear_combination h0 + hsum

/-- **Theorem 1A(1)**, the activating examples: in each case `b - a c > 0`. -/
theorem thm1A_activating_examples_proved :
    (∀ b : ℝ, 0 < b → 0 < b - 0 * 0) ∧
    (∀ a b : ℝ, 0 < b → 0 < b - a * 0) ∧
    (∀ r k₀ γ kOff : ℝ, 0 < r → 0 ≤ k₀ → 0 < γ → 0 < kOff →
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < b - a * c ∧
        ∀ u : ℝ, 0 ≤ u → r * (k₀ + γ * u) / ((k₀ + γ * u) + kOff) = (a + b * u) / (1 + c * u)) ∧
    (∀ r₀ r₁ K : ℝ, 0 ≤ r₀ → r₀ < r₁ → 0 < K → 0 < r₁ * K - r₀ * K) := by
  refine ⟨fun b hb => by simpa using hb, fun a b hb => by simpa using hb, ?_, ?_⟩
  · -- telegraph bursting: divide numerator and denominator by `k₀ + k_off`
    intro r k₀ γ kOff hr hk₀ hγ hoff
    have hD : 0 < k₀ + kOff := by linarith
    refine ⟨r * k₀ / (k₀ + kOff), r * γ / (k₀ + kOff), γ / (k₀ + kOff),
      div_nonneg (mul_nonneg hr.le hk₀) hD.le, div_nonneg (mul_nonneg hr.le hγ.le) hD.le,
      div_nonneg hγ.le hD.le, ?_, ?_⟩
    · have hΔ : r * γ / (k₀ + kOff) - r * k₀ / (k₀ + kOff) * (γ / (k₀ + kOff)) =
          r * γ * kOff / (k₀ + kOff) ^ 2 := by
        field_simp
        ring
      rw [hΔ]
      exact div_pos (mul_pos (mul_pos hr hγ) hoff) (pow_pos hD 2)
    · intro u hu
      have hγu : 0 ≤ γ * u := mul_nonneg hγ.le hu
      have h1 : 0 < k₀ + γ * u + kOff := by linarith
      have h2 : 0 < 1 + γ / (k₀ + kOff) * u := by
        have := mul_nonneg (div_nonneg hγ.le hD.le) hu
        linarith
      rw [div_eq_div_iff h1.ne' h2.ne']
      field_simp
      ring
  · -- Shea–Ackers: `r₁ K - r₀ K = (r₁ - r₀) K > 0`
    intro r₀ r₁ K _ h01 hK
    have := mul_lt_mul_of_pos_right h01 hK
    linarith

end EnhancerChannels
