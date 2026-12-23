/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Sam McGuire
-/
-- Taken from https://github.com/cslib-community/cslib-frontier, commit f0eaf35eb76b91b54f5f62da8358e3f423a724d5,
-- file CslibFrontier/Foundations/LinearAlgebra/Matrix/Rank.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.

module

public import Mathlib

/-! # Subadditivity of matrix rank and rank factorization -/

public section

namespace Matrix

variable {m n K : Type*} [Fintype n]

variable [Field K]

/-- **Rank factorization**: a matrix with finitely many columns is the product of a matrix with
`A.rank` columns and a matrix with `A.rank` rows. The first factor lists a basis of the column
space; the second records the coordinates of each column in that basis. -/
theorem exists_eq_mul_rank (A : Matrix m n K) :
    ∃ (C : Matrix m (Fin A.rank) K) (D : Matrix (Fin A.rank) n K), A = C * D := by
  classical
  have := Module.Finite.span_of_finite K (Set.finite_range A.col)
  let b := (Module.finBasis K (Submodule.span K (Set.range A.col))).reindex
    (finCongr A.rank_eq_finrank_span_cols.symm)
  let col (j : n) : Submodule.span K (Set.range A.col) := ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨of fun i k => (b k : m → K) i, of fun k j => b.repr (col j) k, ?_⟩
  ext i j
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm, Matrix.mul_apply, of_apply, Matrix.col_apply, col] using
    (congrFun (congrArg Subtype.val (b.sum_repr (col j))) i).symm

end Matrix

