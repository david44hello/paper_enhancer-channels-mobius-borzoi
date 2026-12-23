/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- Taken from https://github.com/cslib-community/cslib-frontier, commit f0eaf35eb76b91b54f5f62da8358e3f423a724d5,
-- file CslibFrontier/Computability/Communication/SignRank.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.

module

public import Mathlib
public import EnhancerChannels.External.CslibFrontier.Computability.Communication.Rank
import EnhancerChannels.External.CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-! # Sign-rank -/

open Finset Matrix Filter Topology

public section

namespace Cslib.Communication

variable {X Y X' Y' : Type*}

/-- A real matrix `A` *sign-represents* a Boolean function `f` when each of its entries has the
sign of the corresponding entry of the sign matrix of `f`: negative where `f` is true and positive
where `f` is false. In particular every entry is nonzero. -/
@[expose] def SignRepresents (A : Matrix X Y ℝ) (f : X → Y → Bool) : Prop :=
  ∀ x y, 0 < signMatrix ℝ f x y * A x y

/-- The sign matrix of `f` sign-represents `f`. -/
theorem signRepresents_signMatrix (f : X → Y → Bool) : SignRepresents (signMatrix ℝ f) f := by
  intro x y
  by_cases h : f x y <;> simp [h]

/-- The *sign-rank* of a Boolean function `f` on a finite column set `Y`: the least rank of a real
matrix that sign-represents `f` [Sherstov and Wu, §2.8]. The sign matrix itself is
such a matrix, so the infimum is attained (`exists_signRepresents_rank_eq`), and `[Fintype Y]`
ensures every `Matrix X Y ℝ` has finite rank so `Matrix.rank` (`cRank.toNat`) never collapses
infinite-rank representations to `0`. -/
-- Finiteness restricts the public domain; `Matrix.rank` (`cRank.toNat`) itself does not require it.
@[expose, nolint unusedArguments]
noncomputable def signRank [Fintype Y] (f : X → Y → Bool) : ℕ :=
  sInf {r | ∃ A : Matrix X Y ℝ, SignRepresents A f ∧ A.rank = r}

variable {f : X → Y → Bool}

theorem signRank_le_rank [Fintype Y] {A : Matrix X Y ℝ} (hA : SignRepresents A f) :
    signRank f ≤ A.rank :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- Some sign-representation has rank exactly the sign-rank. -/
theorem exists_signRepresents_rank_eq [Fintype Y] (f : X → Y → Bool) :
    ∃ A : Matrix X Y ℝ, SignRepresents A f ∧ A.rank = signRank f :=
  Nat.sInf_mem (s := {r | ∃ A : Matrix X Y ℝ, SignRepresents A f ∧ A.rank = r})
    ⟨_, signMatrix ℝ f, signRepresents_signMatrix f, rfl⟩

/-- **Sign-rank factorization**: `f` is sign-represented by a product through `signRank f`
dimensions. -/
theorem exists_mul_signRepresents [Fintype Y] (f : X → Y → Bool) :
    ∃ (U : Matrix X (Fin (signRank f)) ℝ) (V : Matrix (Fin (signRank f)) Y ℝ),
      SignRepresents (U * V) f := by
  obtain ⟨A, hA, hr⟩ := exists_signRepresents_rank_eq f
  obtain ⟨C, D, hCD⟩ := Matrix.exists_eq_mul_rank A
  let e : Fin (signRank f) ≃ Fin A.rank := finCongr hr.symm
  refine ⟨C.submatrix id e, D.submatrix e id, ?_⟩
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, ← hCD]
  exact hA

/-- The sign-rank is at most the rank of the sign matrix. -/
theorem signRank_le_rank_signMatrix [Fintype Y] (f : X → Y → Bool) :
    signRank f ≤ (signMatrix ℝ f).rank :=
  signRank_le_rank (signRepresents_signMatrix f)

/-- The sign-rank is at most the number of columns. -/
theorem signRank_le_card_right [Fintype Y] (f : X → Y → Bool) : signRank f ≤ Fintype.card Y :=
  (signRank_le_rank_signMatrix f).trans (Matrix.rank_le_card_width _)

/-- The sign-rank is at most the number of rows. -/
theorem signRank_le_card_left [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    signRank f ≤ Fintype.card X :=
  (signRank_le_rank_signMatrix f).trans (Matrix.rank_le_card_height _)

end Cslib.Communication

end
