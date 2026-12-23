-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Witness
public import EnhancerChannels.Proofs.TierCharacterizations
import Mathlib.Tactic.Linarith

/-! # Theorem 2: the Pol II witness with arbitrary increasing further columns -/

@[expose] public section

namespace EnhancerChannels

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem thm2_witness_proved (hE : 4 ≤ Fintype.card ι) (u : ι → ℝ) (hu : Function.Injective u) (hupos : ∀ e, 0 < u e)
    (Y : Matrix ι κ ℝ) (p q : κ) (P Q : PolIIParams) (hP : P.Admissible) (hQ : Q.Admissible) (hp : P.β₁ = 0)
    (hq : 0 < Q.β₁) (_hqoff : 0 < Q.kOff) (hnc₁ : Q.kOff + Q.kRel (-Q.α₀ / Q.α₁) ≠ 0)
    (hnc₂ : Q.kOff + Q.kOn (-Q.β₀ / Q.β₁) ≠ 0) (hYp : ∀ e, Y e p = P.flux (u e)) (hYq : ∀ e, Y e q = Q.flux (u e))
    (hrest : ∀ p', p' ≠ p → p' ≠ q → (∀ e, 0 < Y e p') ∧ ∀ e₁ e₂, u e₁ < u e₂ → Y e₁ p' < Y e₂ p') :
    Y ∈ (Y4 ∩ Tier2B : Set (Matrix ι κ ℝ)) ∧ (hadamardLift Y p q).rank = 4 ∧ Y ∉ (Tier2 : Set (Matrix ι κ ℝ)) := by
  have hcol : ∀ p', (∀ e, 0 < Y e p') ∧ ∀ e₁ e₂, u e₁ < u e₂ → Y e₁ p' < Y e₂ p' := by
    intro p'
    by_cases h1 : p' = p
    · subst h1
      refine ⟨fun e => by rw [hYp]; exact hP.flux_pos (hupos e), fun e₁ e₂ h => ?_⟩
      rw [hYp, hYp]
      exact hP.increases (hupos e₁) h
    by_cases h2 : p' = q
    · subst h2
      refine ⟨fun e => by rw [hYq]; exact hQ.flux_pos (hupos e), fun e₁ e₂ h => ?_⟩
      rw [hYq, hYq]
      exact hQ.increases (hupos e₁) h
    exact hrest p' h1 h2
  have hpos : IsPositive Y := fun e p' => (hcol p').1 e
  have hiff : ∀ e₁ e₂ p', Y e₁ p' < Y e₂ p' ↔ u e₁ < u e₂ := by
    intro e₁ e₂ p'
    refine ⟨fun h => ?_, (hcol p').2 e₁ e₂⟩
    by_contra hn
    rcases (not_lt.mp hn).lt_or_eq with hlt | heq
    · exact lt_asymm h ((hcol p').2 _ _ hlt)
    · rw [hu heq] at h
      exact lt_irrefl _ h
  have ht : Y ∈ (Tier2B : Set (Matrix ι κ ℝ)) :=
    (tier2B_iff_comonotone_proved Y hpos).2 fun e₁ e₂ p' q' => (hiff e₁ e₂ p').trans (hiff e₁ e₂ q').symm
  have hY4 : Y ∈ (Y4 : Set (Matrix ι κ ℝ)) := by
    refine ⟨hpos, fun p' => hE.trans ?_⟩
    have hinj : Function.Injective fun e => Y e p' := by
      intro e₁ e₂ he
      by_contra hne
      rcases lt_or_gt_of_ne (hu.ne hne) with h | h
      · exact ((hcol p').2 _ _ h).ne he
      · exact ((hcol p').2 _ _ h).ne he.symm
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  obtain ⟨g, hg⟩ := hP.single hp hupos
  have hlift : hadamardLift Y p q = Mobius.lift (fun e => P.flux (u e)) fun e => Q.flux (u e) := by
    funext e
    simp [hadamardLift, Mobius.lift, hYp, hYq]
  have h4 : (hadamardLift Y p q).rank = 4 := by
    rw [hlift]
    exact (hg.rank_eq (Mobius.Carries.identity _)).trans (PolIIParams.dual_rank hE hu hupos hQ hq hnc₁ hnc₂)
  refine ⟨⟨hY4, ht⟩, h4, fun h₂ => ?_⟩
  have hpq : p ≠ q := by
    rintro rfl
    have h3 : (hadamardLift Y p p).rank = 3 := by
      obtain ⟨i, j, k, hij, hjk⟩ := Mobius.three_samples (hY4.2 p)
      exact Mobius.rank_self ⟨i, j, k, hij, hjk⟩
    exact absurd (h3.symm.trans h4) (by decide)
  have hP' : 2 ≤ Fintype.card κ := Fintype.one_lt_card_iff_nontrivial.mpr ⟨p, q, hpq⟩
  have h₁ := (tier2_iff_thm1B_proved _ hY4 hE hP').mp h₂
  have hRank : HadamardRankThreeOriented Y := ((thm1B_equivalence_proved _ hY4.1 hE hP' hY4.2).out 1 3).mp h₁
  exact absurd ((hRank p q).1.symm.trans h4) (by decide)

end EnhancerChannels
