-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
import EnhancerChannels.External.CslibFrontier.Computability.Communication.Forster

/-! # Forster's theorem, in the form that Theorem 3B uses

The theorem is due to Forster (J. Comput. System Sci. 65 (2002), 612–625). The Lean proof is the one of
`Cslib.Communication.sqrt_card_mul_card_le_l2_opNorm_mul_signRank` in cslib-frontier, by Samuel Schlesinger. The files that it
needs are in `EnhancerChannels/External/`. This file only translates: a sign matrix is the matrix `(-1) ^ f` of a Boolean
function `f`, and the two definitions of the sign-rank agree. -/

@[expose] public section

namespace EnhancerChannels

open Matrix

/-- **Forster's theorem**: every `m × n` matrix with entries `1` and `-1` has sign-rank at least `√(mn)` divided by its spectral
norm. -/
theorem forster_bound {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (hS : ∀ i j, S i j = 1 ∨ S i j = -1) :
    Real.sqrt (m * n) / specNorm S ≤ signRank S := by
  let f : Fin m → Fin n → Bool := fun i j => decide (S i j = -1)
  have hf : Cslib.Communication.signMatrix ℝ f = S := by
    ext i j
    rw [Cslib.Communication.signMatrix_apply]
    rcases hS i j with h | h
    · have : ¬ ((1 : ℝ) = -1) := by norm_num
      simp [f, h, this]
    · simp [f, h]
  have hrep : ∀ M : Matrix (Fin m) (Fin n) ℝ, Cslib.Communication.SignRepresents M f ↔
      ∀ i j, SignType.sign (M i j) = SignType.sign (S i j) := by
    intro M
    refine forall₂_congr fun i j => ?_
    rw [hf]
    rcases hS i j with h | h
    · rw [h, one_mul, sign_one, sign_eq_one_iff]
    · rw [h, sign_neg (by norm_num : (-1 : ℝ) < 0), sign_eq_neg_one_iff]
      constructor <;> intro hh <;> linarith
  have hrank : Cslib.Communication.signRank f = signRank S := by
    unfold Cslib.Communication.signRank signRank
    congr 1
    ext k
    constructor
    · rintro ⟨A, hA, hk⟩; exact ⟨A, hk, (hrep A).1 hA⟩
    · rintro ⟨A, hk, hA⟩; exact ⟨A, (hrep A).2 hA, hk⟩
  have key := Cslib.Communication.sqrt_card_mul_card_le_l2_opNorm_mul_signRank f
  rw [hf, hrank, Fintype.card_fin, Fintype.card_fin] at key
  have hnorm : (0 : ℝ) ≤ specNorm S := norm_nonneg _
  have key2 : Real.sqrt (m * n) ≤ specNorm S * signRank S := key
  exact div_le_of_le_mul₀ hnorm (Nat.cast_nonneg _) (key2.trans_eq (mul_comm _ _))

end EnhancerChannels
