-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three-point interpolation for strictly comonotone columns. -/


@[expose] public section

namespace EnhancerChannels

open Matrix

namespace Interpolation

/-- A common change of parameter converts an endpoint ratio into a map
with all coefficients positive. -/
theorem reparametrize {l x h a y b k δ : ℝ}
    (hl : l < h) (hxl : l ≤ x) (hxh : x ≤ h)
    (hd : 0 < δ) (hk : δ < k)
    (he : (y - a) * (h - x) = k * (b - y) * (x - l)) :
    let u := (x - l) / (h - x + δ * (x - l))
    0 ≤ u ∧ y = (a + (k * b - δ * a) * u) / (1 + (k - δ) * u) := by
  have hd' : 0 < h - x + δ * (x - l) := by
    rcases hxl.eq_or_lt with hxl' | hxl'
    · rw [← hxl', sub_self, mul_zero, add_zero]
      exact sub_pos.mpr hl
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hxh) (mul_pos hd (sub_pos.mpr hxl'))
  have hu := div_nonneg (sub_nonneg.mpr hxl) hd'.le
  refine ⟨hu, (eq_div_iff (by
    exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hk.le) hu)).ne')).2 ?_⟩
  field_simp
  linear_combination he

theorem coefficients {a b k δ : ℝ} (ha : 0 < a) (hb : a < b) (hd : 0 < δ) (hk : δ < k) :
    0 < k * b - δ * a ∧ 0 < k - δ ∧ 0 < (k * b - δ * a) - a * (k - δ) := by
  have hgap := mul_pos (hd.trans hk) (sub_pos.mpr hb)
  exact ⟨by nlinarith [mul_pos ha (sub_pos.mpr hk)], sub_pos.mpr hk, by linarith⟩

/-- The proportionality factor of the two endpoint ratios. -/
noncomputable def weight (l m h a c b : ℝ) : ℝ :=
  ((h - m) * (c - a)) / ((m - l) * (b - c))

theorem weight_pos {l m h a c b : ℝ} (hl : l < m) (hh : m < h)
    (ha : a < c) (hb : c < b) : 0 < weight l m h a c b :=
  div_pos (mul_pos (sub_pos.mpr hh) (sub_pos.mpr ha))
    (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hb))

/-- Interpolate one column. The hypothesis on four points is only needed
away from the three anchors, so repeated entries cause no loss. -/
theorem endpoint_relation {ι : Type*} {X Y : ι → ℝ} {i j k : ι}
    (hl : X i < X j) (hh : X j < X k)
    (ho : ∀ a b, X a < X b ↔ Y a < Y b)
    (hc : ∀ t, X t ≠ X i → X t ≠ X j → X t ≠ X k →
      (X t - X i) * (X j - X k) / ((X t - X k) * (X j - X i)) =
      (Y t - Y i) * (Y j - Y k) / ((Y t - Y k) * (Y j - Y i)))
    (t : ι) :
    (Y t - Y i) * (X k - X t) =
      weight (X i) (X j) (X k) (Y i) (Y j) (Y k) * (Y k - Y t) * (X t - X i) := by
  have ties (u v : ι) (he : X u = X v) : Y u = Y v :=
    le_antisymm (le_of_not_gt fun h => he.not_gt ((ho v u).mpr h))
      (le_of_not_gt fun h => he.not_lt ((ho u v).mpr h))
  by_cases hti : X t = X i
  · rw [ties t i hti, hti, sub_self, sub_self, zero_mul, mul_zero]
  by_cases htk : X t = X k
  · rw [ties t k htk, htk, sub_self, sub_self, mul_zero, mul_zero, zero_mul]
  have ha := (ho i j).mp hl
  have hb := (ho j k).mp hh
  have hm := (sub_pos.mpr hl).ne'
  have hy := (sub_pos.mpr hb).ne'
  unfold weight
  by_cases htj : X t = X j
  · rw [ties t j htj, htj]
    field_simp
  have hty : Y t ≠ Y k := by
    rcases lt_or_gt_of_ne htk with h | h
    · exact ((ho t k).mp h).ne
    exact ((ho k t).mp h).ne'
  have eq := (div_eq_div_iff (mul_ne_zero (sub_ne_zero.mpr htk) hm)
    (mul_ne_zero (sub_ne_zero.mpr hty) (sub_pos.mpr ha).ne')).mp (hc t hti htj htk)
  field_simp
  linear_combination -eq

/-- A single parameter works for the whole finite family. We subtract
half the smallest endpoint weight from each weight and absorb the
subtracted term into the common parameter's denominator. -/
theorem reconstruct {ι π : Type*} [Fintype π] [Nonempty π]
    {X : ι → ℝ} {Y : ι → π → ℝ} {i j k : ι}
    (hl : X i < X j) (hh : X j < X k)
    (hmin : ∀ t, X i ≤ X t) (hmax : ∀ t, X t ≤ X k)
    (hpos : ∀ p, 0 < Y i p)
    (ho : ∀ p a b, X a < X b ↔ Y a p < Y b p)
    (hc : ∀ p t, X t ≠ X i → X t ≠ X j → X t ≠ X k →
      (X t - X i) * (X j - X k) / ((X t - X k) * (X j - X i)) =
      (Y t p - Y i p) * (Y j p - Y k p) / ((Y t p - Y k p) * (Y j p - Y i p))) :
    ∃ (u : ι → ℝ) (a b c : π → ℝ), (∀ t, 0 ≤ u t) ∧
    (∀ p, 0 < a p ∧ 0 < b p ∧ 0 < c p ∧ 0 < b p - a p * c p) ∧
    ∀ t p, Y t p = (a p + b p * u t) / (1 + c p * u t) := by
  let w (p : π) := weight (X i) (X j) (X k) (Y i p) (Y j p) (Y k p)
  have hw (p : π) : 0 < w p := weight_pos hl hh ((ho p i j).mp hl) ((ho p j k).mp hh)
  obtain ⟨p₀, _, hleast⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  let δ := w p₀ / 2
  have hd : 0 < δ := half_pos (hw p₀)
  have hδ (p : π) : δ < w p :=
    (half_lt_self (hw p₀)).trans_le (hleast p (Finset.mem_univ p))
  have representation (t : ι) (p : π) :=
    reparametrize (hl.trans hh) (hmin t) (hmax t) hd (hδ p)
      (endpoint_relation (Y := fun e => Y e p) hl hh (ho p) (hc p) t)
  refine ⟨fun t => (X t - X i) / (X k - X t + δ * (X t - X i)), Y i,
    fun p => w p * Y k p - δ * Y i p, fun p => w p - δ,
    fun t => (representation t p₀).1, ?_, fun t p => (representation t p).2⟩
  exact fun p => ⟨hpos p, coefficients (hpos p) ((ho p i k).mp (hl.trans hh)) hd (hδ p)⟩

/-- Endpoint-free statement of the reconstruction direction. It suffices
to compare each column with a single common reference column. -/
theorem of_cross_ratios {ι π : Type*} [Fintype ι] [Fintype π] [Nonempty π]
    {X : ι → ℝ} {Y : ι → π → ℝ}
    (hthree : ∃ a b c, X a < X b ∧ X b < X c)
    (hpos : ∀ i p, 0 < Y i p)
    (ho : ∀ p a b, X a < X b ↔ Y a p < Y b p)
    (hc : ∀ p a b c d, X a ≠ X b → X a ≠ X c → X a ≠ X d →
      X b ≠ X c → X b ≠ X d → X c ≠ X d →
      (X a - X c) * (X b - X d) / ((X a - X d) * (X b - X c)) =
      (Y a p - Y c p) * (Y b p - Y d p) / ((Y a p - Y d p) * (Y b p - Y c p))) :
    ∃ (u : ι → ℝ) (a b c : π → ℝ), (∀ t, 0 ≤ u t) ∧
    (∀ p, 0 < a p ∧ 0 < b p ∧ 0 < c p ∧ 0 < b p - a p * c p) ∧
    ∀ t p, Y t p = (a p + b p * u t) / (1 + c p * u t) := by
  obtain ⟨s, j, t, hsj, hjt⟩ := hthree
  have : Nonempty ι := ⟨j⟩
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ X Finset.univ_nonempty
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ X Finset.univ_nonempty
  have hl := (hmin s (Finset.mem_univ s)).trans_lt hsj
  have hh := hjt.trans_le (hmax t (Finset.mem_univ t))
  exact reconstruct hl hh (fun e => hmin e (Finset.mem_univ e))
    (fun e => hmax e (Finset.mem_univ e)) (hpos i) ho
    (fun p e hei hej hek => hc p e j i k hej hei hek hl.ne' hh.ne (hl.trans hh).ne)

end Interpolation

end EnhancerChannels
