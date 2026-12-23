-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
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

variable {ι : Type*} {X Y Z : ι → ℝ} {g f : Mobius}

def den (g : Mobius) (x : ℝ) := g.γ * x + g.δ

theorem comp_det (g f : Mobius) : (g.comp f).det = g.det * f.det := by
  simp only [comp, det]
  ring

theorem inv_det (g : Mobius) : g.inv.det = g.det := by
  simp only [inv, det]
  ring

theorem den_comp (g f : Mobius) (x : ℝ) (h : f.den x ≠ 0) :
    (g.comp f).den x = g.den (f.eval x) * f.den x := by
  unfold den at *
  simp only [comp, eval]
  field_simp
  ring

theorem eval_comp (g f : Mobius) (x : ℝ) (h : f.den x ≠ 0) :
    (g.comp f).eval x = g.eval (f.eval x) := by
  change _ / (g.comp f).den x = _
  rw [den_comp g f x h]
  have hnum : (g.comp f).α * x + (g.comp f).β = (g.α * f.eval x + g.β) * f.den x := by
    unfold den at *
    simp only [comp, eval]
    field_simp
    ring
  rw [hnum, mul_div_mul_right _ _ h]
  rfl

theorem den_inv_eval (g : Mobius) (x : ℝ) (h : g.den x ≠ 0) :
    g.inv.den (g.eval x) = g.det / g.den x := by
  unfold den at *
  simp only [inv, eval, det]
  field_simp
  ring

theorem inv_eval (g : Mobius) (x : ℝ) (hd : g.det ≠ 0) (h : g.den x ≠ 0) :
    g.inv.eval (g.eval x) = x := by
  rw [← eval_comp _ _ _ h]
  change ((g.δ * g.α + -g.β * g.γ) * x + (g.δ * g.β + -g.β * g.δ)) /
    ((-g.γ * g.α + g.α * g.γ) * x + (-g.γ * g.β + g.α * g.δ)) = x
  convert mul_div_cancel_right₀ x hd using 2 <;> unfold det <;> ring

theorem eval_sub (g : Mobius) {x y : ℝ} (hx : g.den x ≠ 0) (hy : g.den y ≠ 0) :
    g.eval x - g.eval y = g.det * (x - y) / (g.den x * g.den y) := by
  unfold den at *
  simp only [eval, det]
  rw [div_sub_div _ _ hx hy]
  congr 1
  ring

theorem cross_eq (g : Mobius) (hd : g.det ≠ 0)
    {a b c d : ℝ} (ha : g.den a ≠ 0) (hb : g.den b ≠ 0)
    (hc : g.den c ≠ 0) (he : g.den d ≠ 0) :
    crossRatio (g.eval a) (g.eval b) (g.eval c) (g.eval d) = crossRatio a b c d := by
  unfold crossRatio
  rw [eval_sub g ha hc, eval_sub g hb he, eval_sub g ha he, eval_sub g hb hc,
    div_mul_div_comm, div_mul_div_comm, div_div_div_comm,
    show g.den a * g.den c * (g.den b * g.den d) =
      g.den a * g.den d * (g.den b * g.den c) by ring,
    div_self (by exact mul_ne_zero (mul_ne_zero ha he) (mul_ne_zero hb hc)), div_one,
    mul_mul_mul_comm g.det (a - c), mul_mul_mul_comm g.det (a - d),
    mul_div_mul_left _ _ (mul_ne_zero hd hd)]

/-- Positive orientation and a common denominator sign on the samples. -/
structure Carries (g : Mobius) (X Y : ι → ℝ) : Prop where
  pos : 0 < g.det
  same : ∀ i j, 0 < g.den (X i) * g.den (X j)
  value : ∀ i, Y i = g.eval (X i)

theorem Carries.ne (h : Carries g X Y) (i : ι) : g.den (X i) ≠ 0 :=
  left_ne_zero_of_mul (h.same i i).ne'

theorem Carries.comp (hf : Carries f Y Z) (hg : Carries g X Y) :
    Carries (f.comp g) X Z := by
  refine ⟨by rw [comp_det]; exact mul_pos hf.pos hg.pos, ?_, ?_⟩
  · intro i j
    rw [den_comp _ _ _ (hg.ne i), den_comp _ _ _ (hg.ne j), ← hg.value i, ← hg.value j,
      mul_mul_mul_comm]
    exact mul_pos (hf.same i j) (hg.same i j)
  · intro i
    rw [eval_comp _ _ _ (hg.ne i), ← hg.value i, hf.value i]

theorem Carries.inverse (h : Carries g X Y) : Carries g.inv Y X := by
  refine ⟨by rw [inv_det]; exact h.pos, ?_, ?_⟩
  · intro i j
    rw [h.value i, h.value j, den_inv_eval _ _ (h.ne i), den_inv_eval _ _ (h.ne j),
      div_mul_div_comm]
    exact div_pos (mul_pos h.pos h.pos) (h.same i j)
  · intro i
    rw [h.value, inv_eval _ _ h.pos.ne' (h.ne i)]

theorem Carries.order (h : Carries g X Y) (i j : ι) : X i < X j ↔ Y i < Y j := by
  rw [← sub_pos, ← sub_pos (b := Y i), h.value j, h.value i, eval_sub g (h.ne j) (h.ne i),
    div_pos_iff_of_pos_right (h.same j i), mul_pos_iff_of_pos_left h.pos]

theorem Carries.poleFree (h : Carries g X Y) : g.PoleFreeOn (sampleHull X) := by
  rintro x ⟨i,j,hi,hj⟩ he
  have hsign := h.same i j
  unfold den at hsign
  rcases le_total 0 g.γ with hp | hn
  · exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (by nlinarith [mul_le_mul_of_nonneg_left hi hp] : g.γ * X i + g.δ ≤ 0)
      (by nlinarith [mul_le_mul_of_nonneg_left hj hp] : 0 ≤ g.γ * X j + g.δ))) hsign
  · exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
      (by nlinarith [mul_le_mul_of_nonpos_left hi hn] : 0 ≤ g.γ * X i + g.δ)
      (by nlinarith [mul_le_mul_of_nonpos_left hj hn] : g.γ * X j + g.δ ≤ 0))) hsign

theorem Carries.of_poleFree (hd : 0 < g.det) (hp : g.PoleFreeOn (sampleHull X))
    (hv : ∀ i, Y i = g.eval (X i)) : Carries g X Y := by
  have aux (i j : ι) (hij : X i ≤ X j) : 0 < g.den (X i) * g.den (X j) := by
    have hc : ContinuousOn g.den (Set.Icc (X i) (X j)) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    have avoid : 0 ∉ g.den '' Set.Icc (X i) (X j) := by
      rintro ⟨x,hx,he⟩
      exact hp x ⟨i,j,hx⟩ he
    rcases lt_or_gt_of_ne (show g.den (X i) ≠ 0 from hp _ ⟨i,i,le_rfl,le_rfl⟩) with hi | hi
    · exact mul_pos_of_neg_of_neg hi (lt_of_not_ge fun hj =>
        avoid (intermediate_value_Icc hij hc ⟨hi.le,hj⟩))
    exact mul_pos hi (lt_of_not_ge fun hj =>
      avoid (intermediate_value_Icc' hij hc ⟨hj,hi.le⟩))
  refine ⟨hd, fun i j => ?_, hv⟩
  rcases le_total (X i) (X j) with hij | hji
  · exact aux i j hij
  rw [mul_comm]
  exact aux j i hji

end Mobius

end EnhancerChannels
