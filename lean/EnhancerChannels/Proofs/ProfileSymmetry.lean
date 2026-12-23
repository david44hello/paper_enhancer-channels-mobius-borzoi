-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Fractional
public import EnhancerChannels.Proofs.CofactorDim
public import EnhancerChannels.Proofs.RadonTables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Theorem 4A: the involution and the symmetry of the statistic; the tables with `r*` -/

@[expose] public section

namespace EnhancerChannels

open Matrix

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem AdmissiblePair.carries {g : Mobius} {y : ι → ℝ} (h : AdmissiblePair g y) :
    Mobius.Carries g y (fun e => g.eval (y e)) :=
  Mobius.Carries.of_poleFree h.2.1 h.2.2.1 fun _ => rfl

omit [Fintype ι] in
theorem thm4A_involution_proved (g : Mobius) (y : ι → ℝ) (h : AdmissiblePair g y) :
    AdmissiblePair g.inv (fun e => g.eval (y e)) ∧ g.inv.inv = g ∧ ∀ e, g.inv.eval (g.eval (y e)) = y e := by
  have hc := h.carries.inverse
  have hback : ∀ e, g.inv.eval (g.eval (y e)) = y e := fun e => (hc.value e).symm
  exact ⟨⟨h.2.2.2, hc.pos, hc.poleFree, fun e => by rw [hback e]; exact h.1 e⟩, by simp [Mobius.inv], hback⟩

theorem profileStatistic_le_swap (Lp Lq σp σq : ι → ℝ) :
    profileStatistic Lp Lq σp σq ≤ profileStatistic Lq Lp σq σp := by
  unfold profileStatistic
  have hbdd : BddBelow {x | ∃ (g : Mobius) (y : ι → ℝ), AdmissiblePair g y ∧ x = projectiveObjective Lp Lq σp σq g y} :=
    ⟨0, by
      rintro x ⟨g, y, -, rfl⟩
      exact Finset.sum_nonneg fun e _ => by positivity⟩
  refine le_csInf ⟨_, ⟨1, 0, 0, 1⟩, fun _ => 1, ?_, rfl⟩ ?_
  · refine ⟨fun _ => one_pos, by norm_num [Mobius.det], fun y _ => by norm_num, fun _ => by norm_num [Mobius.eval]⟩
  · rintro x ⟨g, y, h, rfl⟩
    obtain ⟨h1, -, h2⟩ := thm4A_involution_proved g y h
    refine csInf_le hbdd ⟨g.inv, _, h1, ?_⟩
    unfold projectiveObjective
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [h2 e, add_comm]

theorem thm4A_symmetry_proved (Lp Lq σp σq : ι → ℝ) :
    profileStatistic Lp Lq σp σq = profileStatistic Lq Lp σq σp :=
  le_antisymm (profileStatistic_le_swap _ _ _ _) (profileStatistic_le_swap _ _ _ _)

theorem thm4A_inverse_not_admissible_proved : ∃ (g : Mobius) (y : Fin 4 → ℝ), Function.Injective y ∧
    AdmissiblePair g y ∧ ¬ AdmissiblePair g.inv y := by
  refine ⟨⟨1, 1, 0, 1⟩, fun i => ((i : ℕ) + 1 : ℝ) / 2, ?_, ⟨fun i => by positivity, by norm_num [Mobius.det],
    fun y _ => by norm_num, fun i => ?_⟩, fun h => ?_⟩
  · intro i j hij
    have h1 : ((i : ℕ) : ℝ) = (j : ℕ) := by
      simp only at hij
      linarith
    exact Fin.ext (by exact_mod_cast h1)
  · simp only [Mobius.eval, zero_mul, zero_add, div_one]
    positivity
  · have := h.2.2.2 0
    norm_num [Mobius.eval, Mobius.inv] at this

theorem table3_cofactorDim_proved : 2 ≤ cofactorDim (fun e p => Real.exp (humanLogTable e p)) :=
  thm3A_cofactorDim_proved _ 2 le_rfl Finset.univ (by simp) table3_human_radon_proved.1

theorem table4_cofactorDim_proved : 3 ≤ cofactorDim (fun e p => Real.exp (mouseLogTable e p)) :=
  thm3A_cofactorDim_proved _ 3 (by norm_num) Finset.univ (by simp) table4_mouse_radon_proved.1

end EnhancerChannels
