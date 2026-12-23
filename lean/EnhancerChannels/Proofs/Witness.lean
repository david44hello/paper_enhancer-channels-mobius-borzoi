-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Response
public import EnhancerChannels.Proofs.Quadratic
public import EnhancerChannels.Proofs.Equivalence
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

namespace PolIIParams

open Polynomial

theorem dual_rank {ι : Type*} [Fintype ι] (hE : 4 ≤ Fintype.card ι)
    {u : ι → ℝ} (hu : Function.Injective u) (hupos : ∀ e, 0 < u e)
    {P : PolIIParams} (h : P.Admissible) (hq : 0 < P.β₁)
    (hnc₁ : P.kOff + P.kRel (-P.α₀ / P.α₁) ≠ 0)
    (hnc₂ : P.kOff + P.kOn (-P.β₀ / P.β₁) ≠ 0) :
    (Mobius.lift u (fun i => P.flux (u i))).rank = 4 := by
  let A := C P.α₁ * X + C P.α₀
  let B := C P.β₁ * X + C P.β₀
  let D := C P.kTerm * (C P.kOff + B) + A * (C P.kTerm + B)
  have hA : A.natDegree = 1 := natDegree_linear h.2.2.2.1.ne'
  have hB : B.natDegree = 1 := natDegree_linear hq.ne'
  have hA0 : A ≠ 0 := fun he => by simp [he] at hA
  have hB0 : B ≠ 0 := fun he => by simp [he] at hB
  have evalA (x : ℝ) : A.eval x = P.kOn x := by simp [A,kOn,add_comm]
  have evalB (x : ℝ) : B.eval x = P.kRel x := by simp [B,kRel,add_comm]
  have evalD (x : ℝ) : D.eval x = P.denom x := by
    simp only [D, eval_add, eval_mul, eval_C, evalA, evalB, denom]
  apply Quadratic.rank_four hE hu h.1.ne' (N := A * B) (D := D)
  · rw [natDegree_mul hA0 hB0,hA,hB]
  · unfold D A B
    compute_degree
  · apply IsCoprime.mul_left
    · apply Quadratic.coprime_linear h.2.2.2.1.ne'
      have hz : P.kOn (-P.α₀ / P.α₁) = 0 := by
        rw [kOn, mul_div_cancel₀ _ h.2.2.2.1.ne', add_neg_cancel]
      rw [evalD, denom, hz, zero_mul, add_zero]
      exact mul_ne_zero h.1.ne' hnc₁
    · apply Quadratic.coprime_linear hq.ne'
      have hz : P.kRel (-P.β₀ / P.β₁) = 0 := by
        rw [kRel, mul_div_cancel₀ _ hq.ne', add_neg_cancel]
      rw [evalD, denom, hz, add_zero, add_zero, mul_comm (P.kOn _), ← mul_add]
      exact mul_ne_zero h.1.ne' hnc₂
  · intro e
    rw [evalD, eval_mul, evalA, evalB, ← mul_assoc]
    exact div_mul_cancel₀ _ (h.denom_pos (hupos e)).ne'

theorem in_y4 {ι κ : Type*} [Fintype ι] {u : ι → ℝ} {P : κ → PolIIParams}
    (hE : 4 ≤ Fintype.card ι) (hu : Function.Injective u) (hupos : ∀ e, 0 < u e)
    (hadm : ∀ p, (P p).Admissible) :
    (fun e p => (P p).flux (u e)) ∈ (Y4 : Set (Matrix ι κ ℝ)) := by
  refine ⟨fun e p => (hadm p).flux_pos (hupos e), fun p => ?_⟩
  exact hE.trans (by
    change Fintype.card ι ≤ (Set.range fun i => (P p).flux (u i)).ncard
    rw [Set.ncard_range_of_injective ((hadm p).injective hu hupos), Nat.card_eq_fintype_card])

end PolIIParams

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem thm2_polII_witness_proved (hE : 4 ≤ Fintype.card ι) (u : ι → ℝ) (hu : Function.Injective u)
    (hupos : ∀ e, 0 < u e) (P : κ → PolIIParams) (hadm : ∀ p, (P p).Admissible) (p q : κ)
    (hp : (P p).β₁ = 0) (hq : 0 < (P q).β₁) (_hqoff : 0 < (P q).kOff)
    (hnc₁ : (P q).kOff + (P q).kRel (-(P q).α₀ / (P q).α₁) ≠ 0)
    (hnc₂ : (P q).kOff + (P q).kOn (-(P q).β₀ / (P q).β₁) ≠ 0) :
    (fun e p' => (P p').flux (u e)) ∈ (Tier2B : Set (Matrix ι κ ℝ)) ∧
    (hadamardLift (fun e p' => (P p').flux (u e)) p q).rank = 4 ∧
    (fun e p' => (P p').flux (u e)) ∉ (Tier2 : Set (Matrix ι κ ℝ)) := by
  have ht := PolIIParams.tier hadm hupos
  obtain ⟨g,hg⟩ := (hadm p).single hp hupos
  have h4 : (hadamardLift (fun e p' => (P p').flux (u e)) p q).rank = 4 :=
    (hg.rank_eq (Mobius.Carries.identity _)).trans
      (PolIIParams.dual_rank hE hu hupos (hadm q) hq hnc₁ hnc₂)
  refine ⟨ht,h4,fun h₂ => ?_⟩
  have hY := PolIIParams.in_y4 hE hu hupos hadm
  have hpq : p ≠ q := fun he => hq.ne (by rw [← he, hp])
  have hP : 2 ≤ Fintype.card κ := Fintype.one_lt_card_iff_nontrivial.mpr ⟨p,q,hpq⟩
  have h₁ := (tier2_iff_thm1B_proved _ hY hE hP).mp h₂
  have hRank : HadamardRankThreeOriented (fun e p' => (P p').flux (u e)) :=
    ((thm1B_equivalence_proved _ hY.1 hE hP hY.2).out 1 3).mp h₁
  have h3 := (hRank p q).1
  exact absurd (h3.symm.trans h4) (by decide)

end EnhancerChannels
