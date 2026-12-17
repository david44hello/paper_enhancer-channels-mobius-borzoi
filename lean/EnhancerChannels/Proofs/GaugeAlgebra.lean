-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Fractional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

namespace EnhancerChannels

open Matrix

namespace Mobius

/-- A continuous nonvanishing function has the same sign at both ends. -/
theorem same_endpoints {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (hn : ∀ x ∈ Set.Icc a b, f x ≠ 0) :
    0 < f a * f b := by
  have avoid : 0 ∉ f '' Set.Icc a b := by
    rintro ⟨x,hx,he⟩
    exact hn x hx he
  rcases lt_or_gt_of_ne (hn a ⟨le_rfl,hab⟩) with ha | ha
  · exact mul_pos_of_neg_of_neg ha (lt_of_not_ge fun hb =>
      avoid (intermediate_value_Icc hab hc ⟨ha.le,hb⟩))
  exact mul_pos ha (lt_of_not_ge fun hb =>
    avoid (intermediate_value_Icc' hab hc ⟨hb,ha.le⟩))

/-- Normalize a fractional map about the new origin, at argument `-s`. -/
theorem normalize_origin {F : Mobius} {s : ℝ} (hdet : 0 < F.det)
    (hs : 0 ≤ s) (hslope : 0 < F.δ * F.γ) (hval : 0 < F.eval 0)
    (hseg : ∀ x ∈ Set.Icc (-s) 0, F.den x ≠ 0 ∧ F.eval x ≠ 0) :
    ∃ a b c : ℝ, (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < b - a * c) ∧
      ∀ u : ℝ, 0 ≤ u → F.eval (u - s) = (a + b * u) / (1 + c * u) := by
  have hle : -s ≤ 0 := neg_nonpos.mpr hs
  have hc : ContinuousOn F.den (Set.Icc (-s) 0) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hd := same_endpoints hle hc (fun x hx => (hseg x hx).1)
  have he : ContinuousOn F.eval (Set.Icc (-s) 0) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.div hc
      (fun x hx => (hseg x hx).1)
  have ha : 0 < F.eval (-s) :=
    (mul_pos_iff_of_pos_right hval).mp (same_endpoints hle he (fun x hx => (hseg x hx).2))
  rw [show F.den 0 = F.δ by simp [den]] at hd
  have hn : F.den (-s) ≠ 0 := left_ne_zero_of_mul hd.ne'
  have hδ : F.δ ≠ 0 := right_ne_zero_of_mul hd.ne'
  have hγ : 0 < (F.γ / F.den (-s)) := by
    have ht := mul_pos hslope hd
    rw [show F.δ * F.γ * (F.den (-s) * F.δ) = F.δ ^ 2 * (F.γ * F.den (-s)) by ring] at ht
    exact div_pos_iff.mpr (mul_pos_iff.mp ((mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hδ)).mp ht))
  have hgap : 0 < F.α / F.den (-s) - F.eval (-s) * (F.γ / F.den (-s)) := by
    have heq : F.α / F.den (-s) - F.eval (-s) * (F.γ / F.den (-s)) =
        F.det / F.den (-s) ^ 2 := by
      change F.α / F.den (-s) - (F.α * -s + F.β) / F.den (-s) * _ = _
      rw [div_mul_div_comm, div_sub_div _ _ hn (mul_ne_zero hn hn)]
      rw [div_eq_div_iff (mul_ne_zero hn (mul_ne_zero hn hn)) (pow_ne_zero _ hn)]
      unfold den det
      ring
    rw [heq]
    exact div_pos hdet (sq_pos_of_ne_zero hn)
  refine ⟨F.eval (-s), F.α / F.den (-s), F.γ / F.den (-s),
    ⟨ha,(mul_pos ha hγ).trans (sub_pos.mp hgap),hγ,hgap⟩, fun u hu => ?_⟩
  have hnum : F.eval (-s) + F.α / F.den (-s) * u =
      (F.α * (u - s) + F.β) / F.den (-s) := by
    change (F.α * -s + F.β) / F.den (-s) + _ = _
    rw [div_mul_eq_mul_div, ← add_div]
    congr 1
    ring
  have hden : 1 + F.γ / F.den (-s) * u = F.den (u - s) / F.den (-s) := by
    rw [div_mul_eq_mul_div, ← div_self hn, ← add_div]
    congr 1
    unfold den
    ring
  rw [hnum,hden,div_div_div_cancel_right₀ hn]
  rfl

/-- Inverse of the unshifted gauge, followed by translation by `m`. -/
def back (m L V : ℝ) : Mobius := ⟨m + V, m * L, 1, L⟩

theorem back_den (m L V x : ℝ) : (back m L V).den x = L + x := by
  simp [back,den,add_comm]

theorem back_eval {m L V x : ℝ} (hn : L + x ≠ 0) :
    (back m L V).eval x = m + V * x / (L + x) := by
  change ((m + V) * x + m * L) / (back m L V).den x = _
  rw [back_den, add_div' _ _ _ hn]
  congr 1
  ring

theorem back_gauge {m lam s V v : ℝ} (hl : 0 < lam) (hv : 0 < V)
    (hv0 : 0 ≤ v) (hmax : v < V) :
    let x := gaugeMap lam s V v - s
    (back m (lam * V) V).den x ≠ 0 ∧ (back m (lam * V) V).eval x = m + v := by
  have hd : 0 < 1 - v / V := sub_pos.mpr ((div_lt_one hv).mpr hmax)
  have hx : 0 ≤ lam * v / (1 - v / V) := div_nonneg (mul_nonneg hl.le hv0) hd.le
  have hn := (add_pos_of_pos_of_nonneg (mul_pos hl hv) hx).ne'
  simp only [gaugeMap, add_sub_cancel_right]
  rw [back_den, back_eval hn]
  refine ⟨hn, congrArg (m + ·) ((div_eq_iff hn).mpr ?_)⟩
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc]
  field_simp
  ring

end Mobius

end EnhancerChannels
