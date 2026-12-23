-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Lift
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

namespace EnhancerChannels

open Matrix

namespace Quadratic

open Polynomial

/-- A linear factor cannot divide a denominator nonzero at its root. -/
theorem coprime_linear {a b : ℝ} {D : ℝ[X]} (hb : b ≠ 0)
    (hne : D.eval (-a / b) ≠ 0) : IsCoprime (C b * X + C a) D := by
  rw [(irreducible_of_degree_eq_one (degree_linear hb)).coprime_iff_not_dvd]
  rintro ⟨F,rfl⟩
  apply hne
  simp only [eval_mul, eval_add, eval_C, eval_X, mul_div_cancel₀ _ hb,
    neg_add_cancel, zero_mul]

theorem coeff_zero {a b : ℝ} (h : C b * X + C a = 0) : a = 0 ∧ b = 0 := by
  have h0 := congrArg (eval 0) h
  have h1 := congrArg (eval 1) h
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_zero, mul_zero, zero_add, mul_one] at h0 h1
  exact ⟨h0, by simpa [h0] using h1⟩

/-- Four distinct evaluations of a reduced quadratic over a quadratic
cannot satisfy a nonzero relation of bidegree at most one. -/
theorem rank_four {ι : Type*} [Fintype ι] {u v : ι → ℝ} (he : 4 ≤ Fintype.card ι)
    (hu : Function.Injective u) {T : ℝ} (ht : T ≠ 0)
    {N D : ℝ[X]} (hn : N.natDegree = 2) (hd : D.natDegree ≤ 2)
    (hc : IsCoprime N D) (hv : ∀ e, v e * D.eval (u e) = T * N.eval (u e)) :
    (Mobius.lift u v).rank = 4 := by
  have hn0 : N ≠ 0 := by
    rintro rfl
    simp at hn
  have hk : LinearMap.ker (Mobius.lift u v).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    rw [mulVecLin_apply] at hw
    let L := C (w 1) * X + C (w 0)
    let R := C (w 3) * X + C (w 2)
    have hL : L.natDegree ≤ 1 := natDegree_linear_le
    have hR : R.natDegree ≤ 1 := natDegree_linear_le
    have hCN : (C T * N).natDegree ≤ 2 := by
      rw [natDegree_mul (C_ne_zero.mpr ht) hn0, natDegree_C, hn]
    have hp : L * D + R * (C T * N) = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hu
      · intro i
        simp only [L, R, eval_add, eval_mul, eval_C, eval_X, ← hv i]
        have hi := congrFun hw i
        rw [Mobius.lift_mul, Pi.zero_apply] at hi
        linear_combination D.eval (u i) * hi
      · have bound : (L * D + R * (C T * N)).natDegree ≤ 3 :=
          natDegree_add_le_of_degree_le (natDegree_mul_le_of_le hL hd)
            (natDegree_mul_le_of_le hR hCN)
        omega
    have hdiv : N ∣ L := hc.dvd_of_dvd_mul_right (by
      use -(R * C T)
      linear_combination hp)
    have hL0 : L = 0 := by
      by_contra hne
      have := natDegree_le_of_dvd hdiv hne
      omega
    rw [hL0, zero_mul, zero_add] at hp
    have hR0 := (mul_eq_zero.mp hp).resolve_right (mul_ne_zero (C_ne_zero.mpr ht) hn0)
    obtain ⟨w0,w1⟩ := coeff_zero hL0
    obtain ⟨w2,w3⟩ := coeff_zero hR0
    funext i
    fin_cases i <;> simp [w0,w1,w2,w3]
  have hr := Mobius.rank_nullity (Mobius.lift u v)
  rw [hk] at hr
  simpa using hr

end Quadratic

end EnhancerChannels
