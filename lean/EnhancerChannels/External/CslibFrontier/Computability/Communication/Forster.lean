/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- Taken from https://github.com/cslib-community/cslib-frontier, commit f0eaf35eb76b91b54f5f62da8358e3f423a724d5,
-- file CslibFrontier/Computability/Communication/Forster.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.

module

public import Mathlib
public import EnhancerChannels.External.CslibFrontier.Computability.Communication.SignRank
import EnhancerChannels.External.CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import EnhancerChannels.External.CslibFrontier.Foundations.LinearAlgebra.Matrix.IsotropicPosition

/-! # Forster's sign-rank lower bound -/

open Finset Matrix Filter Topology
open Cslib.ForMathlib.Matrix (eventually_det_submatrix_add_smul_ne_zero exists_isotropic_weights
  dotProduct_sum_smul_vecMulVec_mulVec)

public section

namespace Cslib.Communication

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The double-counting step of Forster's argument, with entrywise deficits `Δ`: unit vectors
`aₓ, bᵧ` correlated with `M` (`μ ⟨aₓ, bᵧ⟩² - Δ x y ≤ Mₓᵧ ⟨aₓ, bᵧ⟩`) and spread out
(`∑ₓ ⟨aₓ, bᵧ⟩² ≥ c`) force `|Y| μ c - ∑ₓᵧ Δ x y ≤ λ √|X| √|Y|`. -/
private theorem card_mul_le_of_unit_vectors {K : Type*} [Fintype K] (M : Matrix X Y ℝ)
    (Δ : X → Y → ℝ) {lam μ c : ℝ}
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x, ∑ y, p x * M x y * q y| ≤ lam * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2))
    (a : X → K → ℝ) (b : Y → K → ℝ) (ha : ∀ x, a x ⬝ᵥ a x = 1) (hb : ∀ y, b y ⬝ᵥ b y = 1)
    (hM : ∀ x y, μ * (a x ⬝ᵥ b y) ^ 2 - Δ x y ≤ M x y * (a x ⬝ᵥ b y)) (hμ : 0 ≤ μ)
    (hc : ∀ y, c ≤ ∑ x, (a x ⬝ᵥ b y) ^ 2) (hlam : 0 ≤ lam) :
    Fintype.card Y * (μ * c) - ∑ x, ∑ y, Δ x y ≤
      lam * √(Fintype.card X) * √(Fintype.card Y) := by
  calc (Fintype.card Y : ℝ) * (μ * c) - ∑ x, ∑ y, Δ x y
      = (∑ _y : Y, μ * c) - ∑ y, ∑ x, Δ x y := by
        rw [sum_const, card_univ, nsmul_eq_mul, sum_comm]
    _ ≤ (∑ y, ∑ x, μ * (a x ⬝ᵥ b y) ^ 2) - ∑ y, ∑ x, Δ x y :=
        sub_le_sub_right (sum_le_sum fun y _ => by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hc y) hμ) _
    _ = ∑ y, ∑ x, (μ * (a x ⬝ᵥ b y) ^ 2 - Δ x y) := by
        simp only [← sum_sub_distrib]
    _ ≤ ∑ y, ∑ x, M x y * (a x ⬝ᵥ b y) := sum_le_sum fun y _ => sum_le_sum fun x _ => hM x y
    _ = ∑ k, ∑ x, ∑ y, a x k * M x y * b y k := by
        simp only [dotProduct, mul_sum]
        rw [sum_comm, sum_congr rfl fun x _ => sum_comm, sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ ≤ ∑ k, lam * √(∑ x, a x k ^ 2) * √(∑ y, b y k ^ 2) :=
        sum_le_sum fun k _ => (le_abs_self _).trans (hspec (fun x => a x k) (fun y => b y k))
    _ = lam * ∑ k, √(∑ x, a x k ^ 2) * √(∑ y, b y k ^ 2) := by simp only [mul_sum, mul_assoc]
    _ ≤ lam * (√(∑ k, ∑ x, a x k ^ 2) * √(∑ k, ∑ y, b y k ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _
          (fun k => sum_nonneg fun x _ => sq_nonneg _)
          (fun k => sum_nonneg fun y _ => sq_nonneg _)) hlam
    _ = lam * √(Fintype.card X) * √(Fintype.card Y) := by
        have hX : ∑ k, ∑ x, a x k ^ 2 = Fintype.card X := by
          rw [sum_comm]
          simp only [sq, ← dotProduct.eq_1, ha, sum_const, card_univ, nsmul_eq_mul, mul_one]
        have hY : ∑ k, ∑ y, b y k ^ 2 = Fintype.card Y := by
          rw [sum_comm]
          simp only [sq, ← dotProduct.eq_1, hb, sum_const, card_univ, nsmul_eq_mul, mul_one]
        rw [hX, hY, mul_assoc]

omit [Fintype X] [Fintype Y] in
/-- A sign-representation `U V` can be perturbed in `U` to one whose rows are in general
position. -/
theorem exists_generalPosition_of_mul [Fintype X] [Fintype Y] {d : ℕ}
    (U : Matrix X (Fin d) ℝ) (V : Matrix (Fin d) Y ℝ) (s : X → Y → ℝ)
    (hUV : ∀ x y, 0 < s x y * (U * V) x y) :
    ∃ U' : Matrix X (Fin d) ℝ, (∀ e : Fin d ↪ X, (U'.submatrix e id).det ≠ 0) ∧
      ∀ x y, 0 < s x y * (U' * V) x y := by
  obtain ⟨W, hdet⟩ := eventually_det_submatrix_add_smul_ne_zero U
  have hsign : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x y, 0 < s x y * ((U + ε • W) * V) x y := by
    refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
    have hc : Continuous fun ε : ℝ => s x y * ((U + ε • W) * V) x y := by
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hUV x y))
  obtain ⟨ε, hε1, hε2⟩ := (hdet.and (hsign.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨U + ε • W, hε1, hε2⟩

/-- **Robust Forster sign-rank bound, bilinear form with margin deficits.** Let `M` be a real
`X × Y` matrix with `|∑ₓᵧ pₓ Mₓᵧ qᵧ| ≤ λ ‖p‖₂ ‖q‖₂` for all real vectors `p, q`, and let `μ : ℝ`.
Measuring entrywise shortfalls below margin `μ` by `Δ x y = max 0 (μ - (-1)^{f x y} M x y)`, we
have `μ |X| |Y| ≤ (λ √(|X| |Y|) + ∑ₓᵧ Δ x y) · signRank f`. This subsumes both the uniform-margin
bound (`mul_sqrt_card_mul_card_le_mul_signRank`, when `Δ = 0`) and Razborov–Sherstov's
exceptional-entries bound [Razborov and Sherstov, Theorem 5.1]. -/
theorem mul_card_mul_card_le_add_mul_signRank (f : X → Y → Bool) (M : Matrix X Y ℝ) {μ lam : ℝ}
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x, ∑ y, p x * M x y * q y| ≤ lam * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2)) :
    μ * (Fintype.card X : ℝ) * Fintype.card Y ≤
      (lam * √(Fintype.card X * Fintype.card Y) +
        ∑ x, ∑ y, max 0 (μ - signMatrix ℝ f x y * M x y)) * signRank f := by
  classical
  set Δ : X → Y → ℝ := fun x y => max 0 (μ - signMatrix ℝ f x y * M x y) with hΔ
  have hΔ_nonneg : ∀ x y, 0 ≤ Δ x y := fun x y => le_max_left _ _
  have hΔ_sum_nonneg : 0 ≤ ∑ x, ∑ y, Δ x y :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => hΔ_nonneg x y
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simp [Nat.le_zero.1 ((signRank_le_card_left f).trans_eq Fintype.card_eq_zero)]
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · simp [Nat.le_zero.1 ((signRank_le_card_right f).trans_eq Fintype.card_eq_zero)]
  have hm : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x₀⟩
  have hn : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos_iff.2 ⟨y₀⟩
  have hm' : 0 < √(Fintype.card X : ℝ) := Real.sqrt_pos.2 hm
  have hn' : 0 < √(Fintype.card Y : ℝ) := Real.sqrt_pos.2 hn
  have hlam : 0 ≤ lam := by
    have h := (abs_nonneg _).trans (hspec (fun _ => 1) (fun _ => 1))
    simp only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    nlinarith [mul_pos hm' hn']
  rcases le_or_gt μ 0 with hμ0 | hμ0
  · have hK : 0 ≤ lam * √(Fintype.card X * Fintype.card Y) + ∑ x, ∑ y, Δ x y := by positivity
    nlinarith [mul_nonneg hm.le hn.le, mul_nonneg hK (Nat.cast_nonneg (α := ℝ) (signRank f))]
  have hdm : signRank f ≤ Fintype.card X := signRank_le_card_left f
  obtain ⟨U, V, hUV⟩ := exists_mul_signRepresents f
  obtain ⟨U', hgen, hU'V⟩ := exists_generalPosition_of_mul U V (signMatrix ℝ f) hUV
  set K : ℝ := lam * √(Fintype.card X : ℝ) * √(Fintype.card Y : ℝ) + ∑ x, ∑ y, Δ x y with hK
  have hK0 : 0 ≤ K := by positivity
  -- For every `ε > 0`: `|Y| μ ≤ (d / |X| + ε) K`.
  have key : ∀ ε > 0, (Fintype.card Y : ℝ) * μ ≤
      ((signRank f : ℝ) / Fintype.card X + ε) * K := by
    intro ε hε
    obtain ⟨p, hp, hApd, hlev⟩ := exists_isotropic_weights U' hgen hdm hε
    set R : ℝ := (signRank f : ℝ) / Fintype.card X + ε with hR
    have hR0 : 0 < R := by positivity
    set A := ∑ x, p x • vecMulVec (U' x) (U' x) with hA
    set B := A⁻¹ with hB
    have hBpd : B.PosDef := hApd.inv
    have hAB : A * B = 1 := mul_nonsing_inv A hApd.det_pos.ne'.isUnit
    have hAsymm : Aᵀ = A := (conjTranspose_eq_transpose_of_trivial A).symm.trans hApd.isHermitian.eq
    let v : Y → Fin (signRank f) → ℝ := fun y j => V j y
    have hUv : ∀ x y, (U' * V) x y = U' x ⬝ᵥ v y := fun x y => rfl
    have hbil : ∀ u w : Fin (signRank f) → ℝ,
        u ⬝ᵥ (A *ᵥ w) = ∑ z, p z * (U' z ⬝ᵥ u) * (U' z ⬝ᵥ w) :=
      fun u w => dotProduct_sum_smul_vecMulVec_mulVec univ p U' u w
    have hcross : ∀ u w : Fin (signRank f) → ℝ, (B *ᵥ u) ⬝ᵥ (A *ᵥ w) = u ⬝ᵥ w := by
      intro u w
      rw [dotProduct_mulVec, ← mulVec_transpose, hAsymm, mulVec_mulVec, hAB, one_mulVec]
    set g : X → ℝ := fun x => U' x ⬝ᵥ (B *ᵥ U' x) with hg
    set h : Y → ℝ := fun y => v y ⬝ᵥ (A *ᵥ v y) with hh
    have hU0 : ∀ x, U' x ≠ 0 := fun x h0 => by simpa [hUv, h0] using hU'V x y₀
    have hv0 : ∀ y, v y ≠ 0 := fun y h0 => by simpa [hUv, h0] using hU'V x₀ y
    have hg0 : ∀ x, 0 < g x := fun x => by simpa using hBpd.dotProduct_mulVec_pos (hU0 x)
    have hh0 : ∀ y, 0 < h y := fun y => by simpa using hApd.dotProduct_mulVec_pos (hv0 y)
    have hsq : ∀ z, √(p z) * √(p z) = p z := fun z => Real.mul_self_sqrt (hp z).le
    have hpair : ∀ (F G : X → ℝ) (s s' : ℝ),
        ∑ z, √(p z) * F z / s * (√(p z) * G z / s') = (∑ z, p z * F z * G z) / (s * s') := by
      intro F G s s'
      rw [sum_div]
      refine sum_congr rfl fun z _ => ?_
      rw [div_mul_div_comm]
      congr 1
      linear_combination F z * G z * hsq z
    -- The normalized vectors of the isotropic configuration.
    let a : X → X → ℝ := fun x z => √(p z) * (U' z ⬝ᵥ (B *ᵥ U' x)) / √(g x)
    let b : Y → X → ℝ := fun y z => √(p z) * (U' z ⬝ᵥ v y) / √(h y)
    have hab : ∀ x y, a x ⬝ᵥ b y = (U' x ⬝ᵥ v y) / (√(g x) * √(h y)) := fun x y =>
      (hpair _ _ _ _).trans <| by rw [← hbil, hcross]
    have haa : ∀ x, a x ⬝ᵥ a x = 1 := fun x => (hpair _ _ _ _).trans <| by
      rw [← hbil, hcross, Real.mul_self_sqrt (hg0 x).le]
      exact div_self (hg0 x).ne'
    have hbb : ∀ y, b y ⬝ᵥ b y = 1 := fun y => (hpair _ _ _ _).trans <| by
      rw [← hbil, Real.mul_self_sqrt (hh0 y).le]
      exact div_self (hh0 y).ne'
    have hc : ∀ y, 1 / R ≤ ∑ x, (a x ⬝ᵥ b y) ^ 2 := by
      intro y
      have hterm : ∀ x, p x * (U' x ⬝ᵥ v y) ^ 2 / (R * h y) ≤ (a x ⬝ᵥ b y) ^ 2 := by
        intro x
        rw [hab, div_pow, mul_pow, Real.sq_sqrt (hg0 x).le, Real.sq_sqrt (hh0 y).le,
          div_le_div_iff₀ (mul_pos hR0 (hh0 y)) (mul_pos (hg0 x) (hh0 y))]
        have hlev' : p x * g x ≤ R := hlev x
        nlinarith [mul_le_mul_of_nonneg_left hlev'
          (mul_nonneg (sq_nonneg (U' x ⬝ᵥ v y)) (hh0 y).le)]
      have hsum : ∑ x, p x * (U' x ⬝ᵥ v y) ^ 2 = h y := by
        change _ = v y ⬝ᵥ (A *ᵥ v y)
        rw [hbil]
        exact sum_congr rfl fun x _ => by ring
      have hhy := (hh0 y).ne'
      calc 1 / R = ∑ x, p x * (U' x ⬝ᵥ v y) ^ 2 / (R * h y) := by
            rw [← sum_div, hsum]
            field_simp
        _ ≤ ∑ x, (a x ⬝ᵥ b y) ^ 2 := sum_le_sum fun x _ => hterm x
    have hMab : ∀ x y, μ * (a x ⬝ᵥ b y) ^ 2 - Δ x y ≤ M x y * (a x ⬝ᵥ b y) := by
      intro x y
      set w := a x ⬝ᵥ b y with hw
      set s := signMatrix ℝ f x y with hs
      have hs2 : s * s = 1 := by
        rw [hs, signMatrix_apply]
        split_ifs <;> norm_num
      have hsw : 0 < s * w := by
        rw [hw, hab, mul_div_assoc']
        exact div_pos (hU'V x y)
          (mul_pos (Real.sqrt_pos.2 (hg0 x)) (Real.sqrt_pos.2 (hh0 y)))
      have hw1 : w ^ 2 ≤ 1 := by
        simpa only [sq, ← dotProduct.eq_1, haa, hbb, mul_one] using
          sum_mul_sq_le_sq_mul_sq univ (a x) (b y)
      have e : (s * w) ^ 2 = w ^ 2 := by linear_combination w ^ 2 * hs2
      have e' : (s * M x y) * (s * w) = M x y * w := by linear_combination M x y * w * hs2
      have hsw1 : s * w ≤ 1 := by nlinarith
      have hΔ1 : μ - s * M x y ≤ Δ x y := le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_left hsw1 (mul_nonneg hμ0.le hsw.le),
        mul_le_mul_of_nonneg_left hsw1 (hΔ_nonneg x y),
        mul_le_mul_of_nonneg_right hΔ1 hsw.le]
    have hcore := card_mul_le_of_unit_vectors (K := X) M Δ hspec a b haa hbb hMab hμ0.le hc hlam
    have hcore' : (Fintype.card Y : ℝ) * μ / R ≤ K := by
      have : (Fintype.card Y : ℝ) * (μ * (1 / R)) = (Fintype.card Y : ℝ) * μ / R := by ring
      linarith
    rw [div_le_iff₀ hR0] at hcore'
    linarith
  -- Let `ε → 0`.
  have hlim : (Fintype.card Y : ℝ) * μ ≤ (signRank f : ℝ) / Fintype.card X * K := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h0 := key (ε / (K + 1)) (by positivity)
    have h1 : ε / (K + 1) * K ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith [h0, h1]
  rw [div_mul_eq_mul_div, le_div_iff₀ hm] at hlim
  rw [Real.sqrt_mul hm.le]
  calc μ * (Fintype.card X : ℝ) * Fintype.card Y
      = (Fintype.card Y : ℝ) * μ * Fintype.card X := by ring
    _ ≤ signRank f * K := hlim
    _ = _ := by
        rw [hK]
        ring

/-- **Forster's sign-rank bound, bilinear form.** Let `M` be a real `X × Y` matrix with
`μ ≤ (-1)^{f x y} M x y` for all `x, y` (so for `μ > 0`, `M` sign-represents `f` with margin `μ`)
and `|∑ₓᵧ pₓ Mₓᵧ qᵧ| ≤ λ ‖p‖₂ ‖q‖₂` for all real vectors `p, q`. Then
`μ √(|X| |Y|) ≤ λ · signRank f` [Sherstov and Wu, Theorem A.2]; the proof follows
[Alon, Moran and Yehudayoff, proof of Theorem 23], with an approximate
isotropic position (`Cslib.ForMathlib.Matrix.exists_isotropic_weights`) in place of Forster's exact
one. -/
theorem mul_sqrt_card_mul_card_le_mul_signRank (f : X → Y → Bool) (M : Matrix X Y ℝ) {μ lam : ℝ}
    (hμ : ∀ x y, μ ≤ signMatrix ℝ f x y * M x y)
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x, ∑ y, p x * M x y * q y| ≤ lam * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2)) :
    μ * √(Fintype.card X * Fintype.card Y) ≤ lam * signRank f := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simp [Nat.le_zero.1 ((signRank_le_card_left f).trans_eq Fintype.card_eq_zero)]
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · simp [Nat.le_zero.1 ((signRank_le_card_right f).trans_eq Fintype.card_eq_zero)]
  have h := mul_card_mul_card_le_add_mul_signRank f M (μ := μ) hspec
  have hzero : ∑ x, ∑ y, max 0 (μ - signMatrix ℝ f x y * M x y) = 0 :=
    sum_eq_zero fun x _ => sum_eq_zero fun y _ => max_eq_left (sub_nonpos.2 (hμ x y))
  rw [hzero, add_zero] at h
  have hXY : (0 : ℝ) < Fintype.card X * Fintype.card Y := by
    exact_mod_cast Nat.mul_pos (Fintype.card_pos_iff.2 ⟨x₀⟩) (Fintype.card_pos_iff.2 ⟨y₀⟩)
  have hspos : 0 < √(Fintype.card X * Fintype.card Y : ℝ) := Real.sqrt_pos.2 hXY
  refine le_of_mul_le_mul_right ?_ hspos
  calc μ * √(Fintype.card X * Fintype.card Y) * √(Fintype.card X * Fintype.card Y)
      = μ * (Fintype.card X : ℝ) * Fintype.card Y := by
        rw [mul_assoc, Real.mul_self_sqrt hXY.le, mul_assoc]
    _ ≤ lam * √(Fintype.card X * Fintype.card Y) * signRank f := h
    _ = lam * signRank f * √(Fintype.card X * Fintype.card Y) := by ring

open scoped Matrix.Norms.L2Operator in
/-- **Forster's bound for matrices without zero entries** [Sherstov and Wu, Theorem A.2]: if `μ ≤ (-1)^{f x y} M x y` for all `x, y`, then
`μ √(|X| |Y|) ≤ ‖M‖ · signRank f`, where `‖M‖` is the spectral norm. For `M` without zero entries
and `f` its sign pattern, `μ = minₓᵧ |Mₓᵧ|`. -/
theorem mul_sqrt_card_mul_card_le_l2_opNorm_mul_signRank [DecidableEq Y] (f : X → Y → Bool)
    (M : Matrix X Y ℝ) {μ : ℝ} (hμ : ∀ x y, μ ≤ signMatrix ℝ f x y * M x y) :
    μ * √(Fintype.card X * Fintype.card Y) ≤ ‖M‖ * signRank f :=
  mul_sqrt_card_mul_card_le_mul_signRank f M hμ (Matrix.abs_sum_mul_le_l2_opNorm M)

open scoped Matrix.Norms.L2Operator in
/-- **Forster's theorem** [Forster, 2002]: the sign-rank of an `X × Y` sign matrix is
at least `√(|X| |Y|) / ‖S‖`, where `‖S‖` is its spectral norm. -/
theorem sqrt_card_mul_card_le_l2_opNorm_mul_signRank [DecidableEq Y] (f : X → Y → Bool) :
    √(Fintype.card X * Fintype.card Y) ≤ ‖signMatrix ℝ f‖ * signRank f := by
  simpa using mul_sqrt_card_mul_card_le_l2_opNorm_mul_signRank f (signMatrix ℝ f) (μ := 1)
    fun x y => by rw [signMatrix_apply]; split_ifs <;> norm_num

end Cslib.Communication

end
