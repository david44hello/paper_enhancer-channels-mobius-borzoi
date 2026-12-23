-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Lift
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

namespace EnhancerChannels

open Matrix

namespace PolIIParams

variable {P : PolIIParams} {x y : ℝ}

def denom (P : PolIIParams) (x : ℝ) : ℝ :=
  P.kTerm * (P.kOff + P.kRel x) + P.kOn x * (P.kTerm + P.kRel x)

theorem Admissible.on_pos (h : P.Admissible) (hx : 0 < x) : 0 < P.kOn x :=
  add_pos_of_nonneg_of_pos h.2.2.1 (mul_pos h.2.2.2.1 hx)

theorem Admissible.rel_pos (h : P.Admissible) (hx : 0 < x) : 0 < P.kRel x := by
  obtain ⟨_,_,_,_,hb,hb',hs⟩ := h
  rcases hb'.eq_or_lt with hh | hh
  · simpa [kRel, ← hh] using hs
  exact add_pos_of_nonneg_of_pos hb (mul_pos hh hx)

theorem Admissible.denom_pos (h : P.Admissible) (hx : 0 < x) : 0 < P.denom x :=
  add_pos (mul_pos h.1 (add_pos_of_nonneg_of_pos h.2.1 (h.rel_pos hx)))
    (mul_pos (h.on_pos hx) (add_pos h.1 (h.rel_pos hx)))

theorem Admissible.flux_pos (h : P.Admissible) (hx : 0 < x) : 0 < P.flux x :=
  div_pos (mul_pos (mul_pos h.1 (h.on_pos hx)) (h.rel_pos hx)) (h.denom_pos hx)

theorem Admissible.increases (h : P.Admissible) (hx : 0 < x) (hxy : x < y) :
    P.flux x < P.flux y := by
  have ha : P.kOn x < P.kOn y := add_lt_add_right (mul_lt_mul_of_pos_left hxy h.2.2.2.1) _
  have hb : P.kRel x ≤ P.kRel y :=
    add_le_add_right (mul_le_mul_of_nonneg_left hxy.le h.2.2.2.2.2.1) _
  have hx' := h.on_pos hx
  have hy' := hx'.trans ha
  have hbx := h.rel_pos hx
  have hby := hbx.trans_le hb
  have hab := mul_le_mul ha.le hb hbx.le hy'.le
  apply (div_lt_div_iff₀ (h.denom_pos hx) (h.denom_pos (hx.trans hxy))).mpr
  apply sub_pos.mp
  have eqn :
      P.kTerm * P.kOn y * P.kRel y * P.denom x - P.kTerm * P.kOn x * P.kRel x * P.denom y =
        P.kTerm ^ 2 * (P.kOff * (P.kOn y * P.kRel y - P.kOn x * P.kRel x) +
          P.kRel x * P.kRel y * (P.kOn y - P.kOn x) +
          P.kOn x * P.kOn y * (P.kRel y - P.kRel x)) := by
    unfold denom
    ring
  rw [eqn]
  exact mul_pos (sq_pos_of_pos h.1) (add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (mul_nonneg h.2.1 (sub_nonneg.mpr hab))
      (mul_pos (mul_pos hbx hby) (sub_pos.mpr ha)))
    (mul_nonneg (mul_pos hx' hy').le (sub_nonneg.mpr hb)))

open Mobius

theorem Admissible.single {ι : Type*} {u : ι → ℝ} (h : P.Admissible) (hb : P.β₁ = 0)
    (hu : ∀ e, 0 < u e) :
    ∃ g, Carries g u (fun e => P.flux (u e)) := by
  let g : Mobius := ⟨P.kTerm * P.α₁ * P.β₀, P.kTerm * P.α₀ * P.β₀,
    P.α₁ * (P.kTerm + P.β₀), P.kTerm * (P.kOff + P.β₀) + P.α₀ * (P.kTerm + P.β₀)⟩
  have hβ : 0 < P.β₀ := by simpa [hb] using h.2.2.2.2.2.2
  have hden (x : ℝ) : g.den x = P.denom x := by
    simp only [g, den, denom, kOn, kRel, hb]
    ring
  refine ⟨g, ?_, ?_, ?_⟩
  · have he : g.det = P.kTerm ^ 2 * P.α₁ * P.β₀ * (P.kOff + P.β₀) := by
      simp only [g, Mobius.det]
      ring
    rw [he]
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos h.1) h.2.2.2.1) hβ)
      (add_pos_of_nonneg_of_pos h.2.1 hβ)
  · intro i j
    rw [hden, hden]
    exact mul_pos (h.denom_pos (hu i)) (h.denom_pos (hu j))
  · intro i
    change _ / P.denom (u i) = _ / g.den (u i)
    rw [hden]
    congr 1
    simp only [g, kOn, kRel, hb]
    ring

theorem Admissible.injective {ι : Type*} {u : ι → ℝ} (h : P.Admissible)
    (hin : Function.Injective u) (hu : ∀ i, 0 < u i) :
    Function.Injective (fun i => P.flux (u i)) := by
  intro i j he
  apply hin
  rcases lt_trichotomy (u i) (u j) with hlt | heq | hgt
  · exact ((h.increases (hu i) hlt).ne he).elim
  · exact heq
  exact ((h.increases (hu j) hgt).ne' he).elim

theorem tier {ι κ : Type*} {u : ι → ℝ} {F : κ → PolIIParams}
    (h : ∀ p, (F p).Admissible) (hu : ∀ i, 0 < u i) :
    (fun e p => (F p).flux (u e)) ∈ (Tier2B : Set (Matrix ι κ ℝ)) := by
  refine ⟨fun e => Real.log (u e), fun p v => (F p).flux (Real.exp v), fun p => ⟨?_,?_⟩, ?_⟩
  · exact fun a b hab => (h p).increases (Real.exp_pos _) (Real.exp_strictMono hab)
  · exact fun v => (h p).flux_pos (Real.exp_pos v)
  · intro i p
    simp only [Real.exp_log (hu i)]

end PolIIParams

end EnhancerChannels
