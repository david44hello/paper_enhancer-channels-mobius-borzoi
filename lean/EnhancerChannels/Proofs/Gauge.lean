-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Equivalence
public import EnhancerChannels.Proofs.GaugeAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

namespace EnhancerChannels

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Mobius

theorem thm1B_gauge_proved (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (_hE : 4 ≤ Fintype.card ι) (_hP : 2 ≤ Fintype.card κ) (_hcol : ∀ p, ColumnHasDistinct Y 4 p)
    (p₀ : κ) (g : κ → Mobius) (hg : ∀ p, IsOrientedNullMap Y p₀ p (g p))
    (m₀ Vmax : ℝ) (hm₀ : (∀ e, m₀ ≤ Y e p₀) ∧ ∃ e, Y e p₀ = m₀)
    (hVmax : (∀ e, Y e p₀ - m₀ ≤ Vmax) ∧ ∃ e, Y e p₀ - m₀ = Vmax)
    (lam s Vstar : ℝ) (hlam : 0 < lam) (hV : Vmax < Vstar)
    (hpole : ∀ p (v : ℝ), Vmax < v → v ≤ Vstar → (g p).γ * (m₀ + v) + (g p).δ ≠ 0)
    (hs : 0 ≤ s)
    (hsmax : ∀ p, ∀ x ∈ Set.Icc (-s) 0, lam * Vstar + x ≠ 0 ∧
      (g p).γ * (m₀ + Vstar * x / (lam * Vstar + x)) + (g p).δ ≠ 0 ∧
      (g p).eval (m₀ + Vstar * x / (lam * Vstar + x)) ≠ 0) :
    ∃ a b c : κ → ℝ,
      (∀ e, 0 ≤ gaugeMap lam s Vstar (Y e p₀ - m₀)) ∧
      (∀ p, 0 < a p ∧ 0 < b p ∧ 0 < c p ∧ 0 < b p - a p * c p) ∧
      (∀ e p, Y e p = (a p + b p * gaugeMap lam s Vstar (Y e p₀ - m₀)) /
        (1 + c p * gaugeMap lam s Vstar (Y e p₀ - m₀))) ∧
      (s = 0 → ∃ e, gaugeMap lam s Vstar (Y e p₀ - m₀) = 0) := by
  obtain ⟨i,hi⟩ := hm₀.2
  obtain ⟨j,hj⟩ := hVmax.2
  have hV0 : 0 < Vstar :=
    lt_of_le_of_lt ((sub_nonneg.mpr (hm₀.1 j)).trans hj.le) hV
  have hL := mul_pos hlam hV0
  have hv (e : ι) := sub_nonneg.mpr (hm₀.1 e)
  have hv' (e : ι) := (hVmax.1 e).trans_lt hV
  have hu (e : ι) : 0 ≤ gaugeMap lam s Vstar (Y e p₀ - m₀) :=
    add_nonneg (div_nonneg (mul_nonneg hlam.le (hv e))
      (sub_nonneg.mpr ((div_lt_one hV0).mpr (hv' e)).le)) hs
  let B := back m₀ (lam * Vstar) Vstar
  let F (p : κ) := (g p).comp B
  have hcarry (p : κ) := oriented_iff_carries.mp (hg p)
  have hrep (e : ι) (p : κ) :
      Y e p = (F p).eval (gaugeMap lam s Vstar (Y e p₀ - m₀) - s) := by
    obtain ⟨hn,he⟩ := back_gauge (m := m₀) (s := s) hlam hV0 (hv e) (hv' e)
    unfold F B
    rw [eval_comp _ _ _ hn, he, add_sub_cancel]
    exact (hcarry p).value e
  have hdet (p : κ) : 0 < (F p).det := by
    have hb : B.det = Vstar * (lam * Vstar) := by
      unfold B back Mobius.det
      ring
    rw [show F p = (g p).comp B from rfl, comp_det, hb]
    exact mul_pos (hcarry p).pos (mul_pos hV0 hL)
  have hzero (p : κ) : 0 < (F p).eval 0 := by
    have he := hrep i p
    rw [hi, sub_self] at he
    simp only [gaugeMap, mul_zero, zero_div, zero_add, sub_self] at he
    exact (hpos i p).trans_eq he
  have hslope (p : κ) : 0 < (F p).δ * (F p).γ := by
    have hs' : 0 < (g p).den (m₀ + 0) * (g p).den (m₀ + Vstar) := by
      refine same_endpoints (f := fun v => (g p).den (m₀ + v)) hV0.le ?_ ?_
      · unfold den
        exact ((continuous_const.mul (continuous_const.add continuous_id)).add
          continuous_const).continuousOn
      · intro v hvI
        rcases le_or_gt v Vmax with hsmall | hlarge
        · exact (hcarry p).poleFree _ ⟨i,j,by linarith [hvI.1],by linarith⟩
        exact hpole p v hlarge hvI.2
    have heq : (F p).δ * (F p).γ =
        lam * Vstar * ((g p).den (m₀ + 0) * (g p).den (m₀ + Vstar)) := by
      simp only [F,B,Mobius.comp,back,den]
      ring
    rw [heq]
    exact mul_pos hL hs'
  have hseg (p : κ) (x : ℝ) (hx : x ∈ Set.Icc (-s) 0) :
      (F p).den x ≠ 0 ∧ (F p).eval x ≠ 0 := by
    obtain ⟨hn,hden,he⟩ := hsmax p x hx
    have hbx : B.den x ≠ 0 := by rwa [show B = back m₀ (lam * Vstar) Vstar from rfl, back_den]
    unfold F
    rw [den_comp _ _ _ hbx, eval_comp _ _ _ hbx, show B.eval x = _ from back_eval hn]
    exact ⟨mul_ne_zero hden hbx, he⟩
  choose a b c habc heq using fun p =>
    normalize_origin (hdet p) hs (hslope p) (hzero p) (hseg p)
  refine ⟨a,b,c,hu,habc,fun e p => (hrep e p).trans (heq p _ (hu e)), ?_⟩
  intro hs0
  exact ⟨i,by simp [gaugeMap,hi,hs0]⟩

end EnhancerChannels
