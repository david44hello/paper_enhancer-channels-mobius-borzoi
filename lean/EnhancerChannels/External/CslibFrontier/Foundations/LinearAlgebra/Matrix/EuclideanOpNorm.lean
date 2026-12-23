/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- Taken from https://github.com/cslib-community/cslib-frontier, commit f0eaf35eb76b91b54f5f62da8358e3f423a724d5,
-- file CslibFrontier/Foundations/LinearAlgebra/Matrix/EuclideanOpNorm.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.

module

public import Mathlib

/-! # Euclidean operator-norm bounds for real matrices -/

public section

namespace Matrix

open Finset

/-- Cauchy–Schwarz for a finite real matrix bilinear form. Extracted from Samuel Schlesinger's
Forster proof, and shared by the operator-norm and Hadamard-matrix bounds. -/
theorem abs_sum_mul_le_sqrt_mul_sqrt {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (p : X → ℝ) (q : Y → ℝ) :
    |∑ x, ∑ y, p x * M x y * q y| ≤
      √(∑ x, p x ^ 2) * √(∑ x, (M *ᵥ q) x ^ 2) := by
  have hcs := abs_real_inner_le_norm
    (WithLp.toLp 2 p : EuclideanSpace ℝ X)
    (WithLp.toLp 2 (M *ᵥ q) : EuclideanSpace ℝ X)
  simp only [EuclideanSpace.inner_toLp_toLp, star_trivial, EuclideanSpace.norm_eq,
    Real.norm_eq_abs, sq_abs] at hcs
  rw [dotProduct_comm] at hcs
  have heq : ∑ x, ∑ y, p x * M x y * q y = p ⬝ᵥ (M *ᵥ q) := by
    simp only [dotProduct, mulVec, mul_sum, mul_assoc]
  rw [heq]
  exact hcs

open scoped Matrix.Norms.L2Operator in
/-- The bilinear form of a finite real rectangular matrix is bounded by its Euclidean
operator norm. Extracted from Samuel Schlesinger's proof of Forster's sign-rank bound. -/
theorem abs_sum_mul_le_l2_opNorm {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (M : Matrix X Y ℝ) (p : X → ℝ) (q : Y → ℝ) :
    |∑ x, ∑ y, p x * M x y * q y| ≤
      ‖M‖ * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) := by
  have hop := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 q)
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] at hop
  calc _ ≤ _ := abs_sum_mul_le_sqrt_mul_sqrt M p q
    _ ≤ √(∑ x, p x ^ 2) * (‖M‖ * √(∑ y, q y ^ 2)) :=
      mul_le_mul_of_nonneg_left (by simpa using hop) (Real.sqrt_nonneg _)
    _ = _ := by ring

end Matrix
