-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Theorem 5: ordinal invariance and cross-ratio invariance

* `thm5_ordinal_invariance_proved`: strict `2 × 2` reversals, strict cut separations and
  Radon-bipartition witnesses are unchanged under strictly increasing calibration links.
* `thm5_crossRatio_invariance_proved`: a Möbius map with nonzero determinant, pole-free at four
  distinct values, preserves their cross-ratio.
-/

@[expose] public section

namespace EnhancerChannels

section Thm5

-- The section variables of `Paper/Statements.lean`, section `Thm5`; the statements below must
-- carry exactly these binders, so unused ones are kept on purpose.
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

set_option linter.unusedSectionVars false

/-- **Theorem 5(1)**: strict `2 × 2` rank reversals and Radon-bipartition witnesses are unchanged
under calibration links `h_p` that increase strictly on the values of column `p`. -/
theorem thm5_ordinal_invariance_proved (Y : Matrix ι κ ℝ) (h : κ → ℝ → ℝ)
    (hh : ∀ p, StrictMonoOn (h p) (Set.range fun e => Y e p)) :
    (HasStrictReversal (fun e p => h p (Y e p)) ↔ HasStrictReversal Y) ∧
    (∀ A B p, SeparatesCut (fun e p => h p (Y e p)) A B p ↔ SeparatesCut Y A B p) ∧
    (∀ E₀, RadonWitness (fun e p => h p (Y e p)) E₀ ↔ RadonWitness Y E₀) := by
  have hlt : ∀ p a b, h p (Y a p) < h p (Y b p) ↔ Y a p < Y b p := fun p a b => (hh p).lt_iff_lt ⟨a, rfl⟩ ⟨b, rfl⟩
  have hsep : ∀ A B p, SeparatesCut (fun e p => h p (Y e p)) A B p ↔ SeparatesCut Y A B p := by
    intro A B p
    simp only [SeparatesCut, hlt]
  refine ⟨?_, hsep, fun E₀ => ?_⟩
  · simp only [HasStrictReversal, hlt]
  · simp only [RadonWitness, hsep]

/-- The difference of two values of a Möbius map: `g a - g b = det g (a - b) / (D a · D b)` with
`D y = γ y + δ`, at points off the pole. -/
private lemma mobius_eval_sub (g : Mobius) {a b : ℝ} (ha : g.γ * a + g.δ ≠ 0)
    (hb : g.γ * b + g.δ ≠ 0) :
    g.eval a - g.eval b = g.det * (a - b) / ((g.γ * a + g.δ) * (g.γ * b + g.δ)) := by
  simp only [Mobius.eval]
  rw [div_sub_div _ _ ha hb]
  congr 1
  simp only [Mobius.det]
  ring

/-- **Theorem 5(2)**, cross-ratios: a Möbius map with nonzero determinant, pole-free at four
distinct values, preserves their cross-ratio. -/
theorem thm5_crossRatio_invariance_proved (h : Mobius) (hdet : h.det ≠ 0) (y₁ y₂ y₃ y₄ : ℝ)
    (hd : [y₁, y₂, y₃, y₄].Nodup) (hpole : ∀ y ∈ [y₁, y₂, y₃, y₄], h.γ * y + h.δ ≠ 0) :
    crossRatio (h.eval y₁) (h.eval y₂) (h.eval y₃) (h.eval y₄) = crossRatio y₁ y₂ y₃ y₄ := by
  have h₁ := hpole y₁ (by simp)
  have h₂ := hpole y₂ (by simp)
  have h₃ := hpole y₃ (by simp)
  have h₄ := hpole y₄ (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    not_or] at hd
  obtain ⟨⟨_, _, h14⟩, ⟨h23, _⟩, _, _⟩ := hd
  have h14' : y₁ - y₄ ≠ 0 := sub_ne_zero.mpr h14
  have h23' : y₂ - y₃ ≠ 0 := sub_ne_zero.mpr h23
  unfold crossRatio
  rw [mobius_eval_sub h h₁ h₃, mobius_eval_sub h h₂ h₄, mobius_eval_sub h h₁ h₄,
    mobius_eval_sub h h₂ h₃]
  -- Both sides are `P / Q`; the factors `det²` and `(D₁ D₂ D₃ D₄)⁻¹` cancel.
  have hden : h.det * (y₁ - y₄) / ((h.γ * y₁ + h.δ) * (h.γ * y₄ + h.δ)) *
      (h.det * (y₂ - y₃) / ((h.γ * y₂ + h.δ) * (h.γ * y₃ + h.δ))) ≠ 0 := by
    apply mul_ne_zero <;> apply div_ne_zero <;> apply mul_ne_zero <;> assumption
  rw [div_eq_div_iff hden (mul_ne_zero h14' h23')]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Thm5

end EnhancerChannels
