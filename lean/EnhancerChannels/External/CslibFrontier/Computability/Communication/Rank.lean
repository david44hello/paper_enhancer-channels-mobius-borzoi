/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- Taken from https://github.com/cslib-community/cslib-frontier, commit f0eaf35eb76b91b54f5f62da8358e3f423a724d5,
-- file CslibFrontier/Computability/Communication/Rank.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.

module

public import Mathlib
import EnhancerChannels.External.CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-! # The rank bound and the log-rank conjecture -/

public section

namespace Cslib.Communication

open Finset

variable {X Y Z : Type*}

/-! ### Sign matrices -/

/-- The sign matrix of a Boolean function `f` over `R`: rows are indexed by Alice's inputs,
columns by Bob's inputs, and the entry at `x` and `y` is `-1` if `f x y` and `1` otherwise. -/
@[expose] def signMatrix (R : Type*) [One R] [Neg R] (f : X → Y → Bool) : Matrix X Y R :=
  Matrix.of fun x y => if f x y then -1 else 1

/-- The entries of the sign matrix. -/
@[simp] theorem signMatrix_apply (R : Type*) [One R] [Neg R] (f : X → Y → Bool) (x : X) (y : Y) :
    signMatrix R f x y = if f x y then -1 else 1 :=
  rfl

end Cslib.Communication
