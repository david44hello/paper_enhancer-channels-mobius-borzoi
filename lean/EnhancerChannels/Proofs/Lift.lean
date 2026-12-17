-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Fractional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

namespace EnhancerChannels

open Matrix

namespace Mobius

variable {ι : Type*} {X Y U V : ι → ℝ} {f g : Mobius}

/-- The four columns of the bilinear lift of a pair of vectors. -/
def lift (X Y : ι → ℝ) : Matrix ι (Fin 4) ℝ :=
  fun i => ![1, X i, Y i, X i * Y i]

theorem lift_mul (X Y : ι → ℝ) (v : Fin 4 → ℝ) (i : ι) :
    (lift X Y *ᵥ v) i = v 0 + X i * v 1 + Y i * v 2 + X i * Y i * v 3 := by
  simp [mulVec, dotProduct, Fin.sum_univ_four, lift]

theorem Carries.identity (X : ι → ℝ) : Carries ⟨1,0,0,1⟩ X X := by
  constructor <;> simp [det, den, eval]

/-- After clearing the denominators, changing both coordinates amounts to a
linear combination of the four columns. The inverse changes give equality. -/
theorem Carries.rank_le [Fintype ι] (hx : Carries f X U) (hy : Carries g Y V) :
    (lift U V).rank ≤ (lift X Y).rank := by
  classical
  let D := diagonal (fun i => (f.den (X i) * g.den (Y i))⁻¹)
  let C : Matrix (Fin 4) (Fin 4) ℝ :=
    !![f.δ * g.δ, f.β * g.δ, f.δ * g.β, f.β * g.β;
       f.γ * g.δ, f.α * g.δ, f.γ * g.β, f.α * g.β;
       f.δ * g.γ, f.β * g.γ, f.δ * g.α, f.β * g.α;
       f.γ * g.γ, f.α * g.γ, f.γ * g.α, f.α * g.α]
  have he : lift U V = D * (lift X Y * C) := by
    ext i j
    unfold D
    rw [diagonal_mul, Matrix.mul_apply, Fin.sum_univ_four, ← div_eq_inv_mul]
    apply (eq_div_iff (mul_ne_zero (hx.ne i) (hy.ne i))).2
    have hi : U i * f.den (X i) = f.α * X i + f.β := (eq_div_iff (hx.ne i)).mp (hx.value i)
    have hj : V i * g.den (Y i) = g.α * Y i + g.β := (eq_div_iff (hy.ne i)).mp (hy.value i)
    fin_cases j <;> simp [lift, C]
    · unfold den
      ring
    · rw [← mul_assoc, hi]
      unfold den
      ring
    · rw [mul_left_comm, hj]
      unfold den
      ring
    · rw [mul_mul_mul_comm, hi, hj]
      ring
  rw [he]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

theorem Carries.rank_eq [Fintype ι] (hx : Carries f X U) (hy : Carries g Y V) :
    (lift U V).rank = (lift X Y).rank :=
  le_antisymm (hx.rank_le hy) (hx.inverse.rank_le hy.inverse)

theorem three_samples [Fintype ι] (h : 4 ≤ (Set.range X).ncard) :
    ∃ i j k, X i < X j ∧ X j < X k := by
  obtain ⟨_,_,_,⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩,hij,hik,hjk⟩ :=
    (Set.two_lt_ncard_iff (Set.finite_range X)).mp (show 2 < (Set.range X).ncard by omega)
  rcases lt_or_gt_of_ne hij with h₁ | h₁
  · rcases lt_or_gt_of_ne hjk with h₂ | h₂
    · exact ⟨i,j,k,h₁,h₂⟩
    rcases lt_or_gt_of_ne hik with h₃ | h₃
    · exact ⟨i,k,j,h₃,h₂⟩
    exact ⟨k,i,j,h₃,h₁⟩
  rcases lt_or_gt_of_ne hik with h₂ | h₂
  · exact ⟨j,i,k,h₁,h₂⟩
  rcases lt_or_gt_of_ne hjk with h₃ | h₃
  · exact ⟨j,k,i,h₃,h₂⟩
  exact ⟨k,j,i,h₃,h₁⟩

theorem quadratic_zero (h : ∃ i j k, X i < X j ∧ X j < X k) {a b c : ℝ}
    (hz : ∀ i, a + X i * b + X i * X i * c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨i,j,k,hij,hjk⟩ := h
  have diff {s t} (hst : X s < X t) : b + (X s + X t) * c = 0 := by
    apply (mul_eq_zero.mp (show (X t - X s) * (b + (X s + X t) * c) = 0 by
      linear_combination hz t - hz s)).resolve_left (sub_pos.mpr hst).ne'
  have hc : c = 0 :=
    (mul_eq_zero.mp (show (X k - X i) * c = 0 by
      linear_combination diff hjk - diff hij)).resolve_left (sub_pos.mpr (hij.trans hjk)).ne'
  have hb : b = 0 := by simpa [hc] using diff hij
  exact ⟨by simpa [hb,hc] using hz i, hb, hc⟩

theorem rank_nullity (M : Matrix ι (Fin 4) ℝ) :
    M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 4 := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi, Fintype.card_fin]

theorem rank_self (h : ∃ i j k, X i < X j ∧ X j < X k) : (lift X X).rank = 3 := by
  let v : Fin 4 → ℝ := ![0,1,-1,0]
  have hn : v ≠ 0 := by
    intro he
    simpa [v] using congrFun he 1
  have hk : LinearMap.ker (lift X X).mulVecLin = Submodule.span ℝ {v} := by
    apply le_antisymm
    · intro w hw
      rw [LinearMap.mem_ker, mulVecLin_apply] at hw
      obtain ⟨h0,h12,h3⟩ := quadratic_zero h (a := w 0) (b := w 1 + w 2) (c := w 3) (by
        intro i
        have he := congrFun hw i
        rw [lift_mul, Pi.zero_apply] at he
        linear_combination he)
      refine Submodule.mem_span_singleton.mpr ⟨w 1, ?_⟩
      funext i
      fin_cases i <;> simp [v, h0, h3]
      linarith
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, mulVecLin_apply]
      funext i
      simp [lift_mul, v]
  have hd := rank_nullity (lift X X)
  rw [hk, finrank_span_singleton hn] at hd
  omega

end Mobius

end EnhancerChannels
