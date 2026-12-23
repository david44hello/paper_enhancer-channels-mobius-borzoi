-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Equivalence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

namespace EnhancerChannels

open Matrix

variable {ι κ : Type*} 

open Mobius

/-- A map fixing three different values has scalar coefficient matrix. -/
theorem fixed_scalar {X : ι → ℝ} {g : Mobius}
    (h : Carries g X X) (ht : ∃ i j k, X i < X j ∧ X j < X k) :
    g.β = 0 ∧ g.δ = g.α ∧ g.γ = 0 := by
  have he (i : ι) : X i * g.den (X i) = g.α * X i + g.β := (eq_div_iff (h.ne i)).mp (h.value i)
  obtain ⟨hβ,hδ,hγ⟩ := quadratic_zero ht (a := -g.β) (b := g.δ - g.α) (c := g.γ) (by
    intro i
    have hi := he i
    unfold den at hi
    linear_combination hi)
  exact ⟨neg_eq_zero.mp hβ,sub_eq_zero.mp hδ,hγ⟩

theorem proj_unique {X Y : ι → ℝ} {f g : Mobius}
    (hf : Carries f X Y) (hg : Carries g X Y)
    (ht : ∃ i j k, X i < X j ∧ X j < X k) : f.ProjEq g := by
  have h := hf.inverse.comp hg
  obtain ⟨hβ,hδ,hγ⟩ := fixed_scalar h ht
  have hn : (f.inv.comp g).α ≠ 0 := by
    intro he
    have hd := h.pos
    rw [Mobius.det, he, hβ, zero_mul, zero_mul, sub_zero] at hd
    exact lt_irrefl _ hd
  refine ⟨(f.inv.comp g).α / f.det, div_ne_zero hn hf.pos.ne', ?_, ?_, ?_, ?_⟩
  all_goals
    rw [div_mul_eq_mul_div, eq_div_iff hf.pos.ne']
    simp only [Mobius.comp, Mobius.inv, Mobius.det] at hβ hδ hγ ⊢
  · linear_combination f.β * hγ
  · linear_combination f.α * hβ + f.β * hδ
  · linear_combination f.δ * hγ
  · linear_combination f.γ * hβ + f.δ * hδ

theorem thm1B_three_consequences_proved [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (_hpos : IsPositive Y)
    (hcol : ∀ p, ColumnHasDistinct Y 4 p) (g : κ → κ → Mobius)
    (hg : ∀ p q, IsOrientedNullMap Y p q (g p q)) :
    (∀ p q e₁ e₂, Y e₁ p < Y e₂ p ↔ Y e₁ q < Y e₂ q) ∧
    ∀ p q r, Mobius.ProjEq ((g q r).comp (g p q)) (g p r) := by
  have h (p q : κ) := oriented_iff_carries.mp (hg p q)
  refine ⟨fun p q i j => (h p q).order i j, fun p q r => ?_⟩
  exact proj_unique ((h q r).comp (h p q)) (h p r) (three_samples (hcol p))

theorem thm1B_identification_proved [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (_hpos : IsPositive Y)
    (_hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (_hcol : ∀ p, ColumnHasDistinct Y 4 p)
    (u u' : ι → ℝ) (g g' : κ → Mobius)
    (hg : ∀ p, 0 < (g p).det ∧ (g p).PoleFreeOn (sampleHull u))
    (hg' : ∀ p, 0 < (g' p).det ∧ (g' p).PoleFreeOn (sampleHull u'))
    (hY : ∀ e p, Y e p = (g p).eval (u e)) (hY' : ∀ e p, Y e p = (g' p).eval (u' e)) :
    ∃ φ : Mobius, 0 < φ.det ∧ φ.PoleFreeOn (sampleHull u) ∧ ∀ e, u' e = φ.eval (u e) := by
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card κ by omega)
  have h : Carries (g p) u (fun e => Y e p) :=
    Carries.of_poleFree (hg p).1 (hg p).2 (fun e => hY e p)
  have h' : Carries (g' p) u' (fun e => Y e p) :=
    Carries.of_poleFree (hg' p).1 (hg' p).2 (fun e => hY' e p)
  have hφ := h'.inverse.comp h
  exact ⟨_, hφ.pos, hφ.poleFree, hφ.value⟩

end EnhancerChannels
