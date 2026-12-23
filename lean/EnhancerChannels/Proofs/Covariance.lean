-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Fractional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Theorem 5(2): the null line under calibration links -/

@[expose] public section

namespace EnhancerChannels

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem calibrationMatrix_det (hp hq : Mobius) : (calibrationMatrix hp hq).det = hp.det ^ 2 * hq.det ^ 2 := by
  simp only [calibrationMatrix, Mobius.inv, Mobius.det]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

omit [Fintype ι] [Fintype κ] in
theorem hadamardLift_mulVec_apply (Y : Matrix ι κ ℝ) (p q : κ) (c : Fin 4 → ℝ) (e : ι) :
    (hadamardLift Y p q *ᵥ c) e = c 0 + Y e p * c 1 + Y e q * c 2 + Y e p * Y e q * c 3 := by
  simp [mulVec, dotProduct, Fin.sum_univ_four, hadamardLift]

/-- The row identity behind the covariance, with the denominators cleared. -/
theorem calibration_row (α β γ δ α' β' γ' δ' x y X Z c₀ c₁ c₂ c₃ : ℝ) (hX : X * (γ * x + δ) = α * x + β)
    (hZ : Z * (γ' * y + δ') = α' * y + β') :
    ((α * α' * c₀ - β * α' * c₁ - α * β' * c₂ + β * β' * c₃) + X * (-γ * α' * c₀ + δ * α' * c₁ + γ * β' * c₂ - δ * β' * c₃) +
      Z * (-α * γ' * c₀ + β * γ' * c₁ + α * δ' * c₂ - β * δ' * c₃) +
      X * Z * (γ * γ' * c₀ - δ * γ' * c₁ - γ * δ' * c₂ + δ * δ' * c₃)) * ((γ * x + δ) * (γ' * y + δ')) =
      (α * δ - β * γ) * (α' * δ' - β' * γ') * (c₀ + x * c₁ + y * c₂ + x * y * c₃) := by
  linear_combination ((-γ * α' * c₀ + δ * α' * c₁ + γ * β' * c₂ - δ * β' * c₃) * (γ' * y + δ') +
      (γ * γ' * c₀ - δ * γ' * c₁ - γ * δ' * c₂ + δ * δ' * c₃) * Z * (γ' * y + δ')) * hX +
    ((-α * γ' * c₀ + β * γ' * c₁ + α * δ' * c₂ - β * δ' * c₃) * (γ * x + δ) +
      (γ * γ' * c₀ - δ * γ' * c₁ - γ * δ' * c₂ + δ * δ' * c₃) * (α * x + β)) * hZ

theorem thm5_kernel_covariance_proved (Y : Matrix ι κ ℝ) (h : κ → Mobius) (hdet : ∀ p, 0 < (h p).det)
    (hpole : ∀ p, (h p).PoleFreeOn (sampleHull fun e => Y e p)) (p q : κ) :
    IsUnit (calibrationMatrix (h p) (h q)).det ∧
    ∀ c : Fin 4 → ℝ, hadamardLift Y p q *ᵥ c = 0 ↔
      hadamardLift (fun e p => (h p).eval (Y e p)) p q *ᵥ (calibrationMatrix (h p) (h q) *ᵥ c) = 0 := by
  refine ⟨?_, fun c => ?_⟩
  · rw [calibrationMatrix_det]
    exact (mul_pos (pow_pos (hdet p) 2) (pow_pos (hdet q) 2)).ne'.isUnit
  have hden (p : κ) (e : ι) : (h p).γ * Y e p + (h p).δ ≠ 0 := hpole p _ ⟨e, e, le_rfl, le_rfl⟩
  have key (e : ι) : (hadamardLift (fun e p => (h p).eval (Y e p)) p q *ᵥ (calibrationMatrix (h p) (h q) *ᵥ c)) e =
      ((h p).det / ((h p).γ * Y e p + (h p).δ)) * ((h q).det / ((h q).γ * Y e q + (h q).δ)) *
        (hadamardLift Y p q *ᵥ c) e := by
    have h1 := hden p e
    have h2 := hden q e
    refine (hadamardLift_mulVec_apply _ p q _ e).trans ?_
    rw [hadamardLift_mulVec_apply Y]
    have hrow := calibration_row (h p).α (h p).β (h p).γ (h p).δ (h q).α (h q).β (h q).γ (h q).δ (Y e p) (Y e q)
      ((h p).eval (Y e p)) ((h q).eval (Y e q)) (c 0) (c 1) (c 2) (c 3) (div_mul_cancel₀ _ h1) (div_mul_cancel₀ _ h2)
    rw [div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h1 h2)]
    simp only [calibrationMatrix, Mobius.inv, Mobius.det, mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hrow
  constructor
  · intro h0
    funext e
    rw [key e, h0]
    simp
  · intro h0
    funext e
    have := congrFun h0 e
    rw [key e] at this
    exact (mul_eq_zero.mp this).resolve_left
      (mul_ne_zero (div_ne_zero (hdet p).ne' (hden p e)) (div_ne_zero (hdet q).ne' (hden q e)))

end EnhancerChannels
