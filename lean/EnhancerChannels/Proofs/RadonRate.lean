-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.GaussianTables
public import EnhancerChannels.Proofs.SwapSearch
public import EnhancerChannels.Proofs.CofactorDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Theorem 4B(2): the detection threshold for `r* ≥ d` -/

@[expose] public section

namespace EnhancerChannels

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-! ## One dependent configuration of `m + 2` points in `ℝ^m` -/

/-- The points `0, e_1, …, e_m` and one more, chosen so that `∑ v_i u_i = 0`. -/
noncomputable def dependentPoints {m : ℕ} (v : Fin (m + 2) → ℝ) : Fin (m + 2) → Latent m :=
  Fin.cons 0 (Fin.snoc (fun i : Fin m => EuclideanSpace.single i (1 : ℝ))
    (WithLp.toLp 2 fun i : Fin m => -(v i.castSucc.succ / v (Fin.last (m + 1)))))

/-- Every `y` with `∑ v_i y_i = 0` is an affine function of these points. -/
theorem affine_of_orthogonal {m : ℕ} {v y : Fin (m + 2) → ℝ} (hlast : v (Fin.last (m + 1)) ≠ 0) (hv : ∑ i, v i = 0)
    (hy : ∑ i, v i * y i = 0) (i : Fin (m + 2)) :
    inner ℝ (WithLp.toLp 2 fun j : Fin m => y j.castSucc.succ - y 0 : Latent m) (dependentPoints v i) + y 0 = y i := by
  have hv' : v 0 + (∑ j : Fin m, v j.castSucc.succ + v (Fin.last (m + 1))) = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hv
    simpa using hv
  have hy' : v 0 * y 0 + (∑ j : Fin m, v j.castSucc.succ * y j.castSucc.succ +
      v (Fin.last (m + 1)) * y (Fin.last (m + 1))) = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hy
    simpa using hy
  refine Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i
  · simp [dependentPoints]
  · have h1 : dependentPoints v (Fin.last m).succ =
        WithLp.toLp 2 fun i : Fin m => -(v i.castSucc.succ / v (Fin.last (m + 1))) := by
      simp [dependentPoints]
    rw [h1, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have h2 : ∑ j : Fin m, -(v j.castSucc.succ / v (Fin.last (m + 1))) * (y j.castSucc.succ - y 0) =
        -(∑ j : Fin m, v j.castSucc.succ * y j.castSucc.succ - y 0 * ∑ j : Fin m, v j.castSucc.succ) /
          v (Fin.last (m + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h2, Fin.succ_last]
    field_simp
    linear_combination -hy' + y 0 * hv'
  · simp [dependentPoints, EuclideanSpace.inner_single_right]

/-- A sign pattern `T` that is neither `S` nor its complement is attained by a `y` orthogonal to the weights of `S`. -/
theorem pattern_attained {n : ℕ} {S T : Finset (Fin n)} {v : Fin n → ℝ} (hpos : ∀ i ∈ S, 0 < v i) (hneg : ∀ i ∉ S, v i < 0)
    (h1 : T ≠ S) (h2 : T ≠ Sᶜ) : ∃ y : Fin n → ℝ, ∑ i, v i * y i = 0 ∧ (∀ i ∈ T, 0 < y i) ∧ ∀ i ∉ T, y i < 0 := by
  classical
  have hv0 (i : Fin n) : v i ≠ 0 := by
    by_cases h : i ∈ S
    · exact (hpos i h).ne'
    · exact (hneg i h).ne
  let Q := Finset.univ.filter fun i => (i ∈ T ↔ i ∈ S)
  let R := Finset.univ.filter fun i => ¬ (i ∈ T ↔ i ∈ S)
  have hQ : Q.Nonempty := by
    by_contra h
    apply h2
    ext i
    have : i ∉ Q := fun hi => h ⟨i, hi⟩
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at this
    rw [Finset.mem_compl]
    tauto
  have hR : R.Nonempty := by
    by_contra h
    apply h1
    ext i
    have : i ∉ R := fun hi => h ⟨i, hi⟩
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
    exact this
  have hQ0 : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hR0 : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  refine ⟨fun i => if (i ∈ T ↔ i ∈ S) then 1 / (v i * Q.card) else -(1 / (v i * R.card)), ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have h3 (i : Fin n) : v i * (if (i ∈ T ↔ i ∈ S) then 1 / (v i * Q.card) else -(1 / (v i * R.card))) =
        if (i ∈ T ↔ i ∈ S) then 1 / (Q.card : ℝ) else -(1 / (R.card : ℝ)) := by
      have := hv0 i
      split_ifs <;> field_simp
    simp only [h3]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    change (Q.card : ℝ) * (1 / Q.card) + R.card * (-(1 / R.card)) = 0
    field_simp
    ring
  · by_cases h : i ∈ S
    · have := hpos i h
      simp only [hi, h, iff_self, ite_true]
      positivity
    · have := hneg i h
      simp only [hi, h, iff_false, not_true_eq_false, ite_false]
      have h4 : v i * R.card < 0 := mul_neg_of_neg_of_pos this hR0
      exact neg_pos.2 (one_div_neg.2 h4)
  · by_cases h : i ∈ S
    · have := hpos i h
      simp only [hi, h, iff_true, ite_false]
      have h4 : 0 < v i * R.card := mul_pos this hR0
      exact neg_neg_of_pos (one_div_pos.2 h4)
    · have := hneg i h
      simp only [hi, h, iff_self, ite_true]
      exact one_div_neg.2 (mul_neg_of_neg_of_pos this hQ0)

/-! ## Tables of two values as limits of Model A tables -/

/-- The table with `δ/2` on the pattern `T j` in column `j` and `-δ/2` off it. -/
noncomputable def patternTable {n N : ℕ} (δ : ℝ) (T : Fin N → Finset (Fin n)) : Fin n → Fin N → ℝ :=
  fun i j => if i ∈ T j then δ / 2 else -(δ / 2)

/-- If no column has the pattern `S` or its complement, the table is a limit of Model A tables with `d - 1` cofactors. -/
theorem patternTable_limit {d N : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) {S : Finset (Fin (d + 1))} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) (T : Fin N → Finset (Fin (d + 1))) (hT : ∀ j, T j ≠ S ∧ T j ≠ Sᶜ) :
    ∃ F : ℕ → Fin (d + 1) → Fin N → ℝ, (∀ M, F M ∈ modelANull d) ∧
      ∀ i j, Tendsto (fun M => F M i j) atTop (𝓝 (patternTable δ T i j)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h1 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h2 : (0 : ℝ) < Sᶜ.card := by exact_mod_cast hSc.card_pos
  let v : Fin (m + 2) → ℝ := fun i => if i ∈ S then 1 / (S.card : ℝ) else -(1 / (Sᶜ.card : ℝ))
  have hpos : ∀ i ∈ S, 0 < v i := fun i hi => by
    simp only [v, hi, ite_true]
    positivity
  have hneg : ∀ i ∉ S, v i < 0 := fun i hi => by
    simp only [v, hi, ite_false]
    exact neg_neg_of_pos (by positivity)
  have hsum : ∑ i, v i = 0 := by
    simp only [v]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have e1 : (Finset.univ.filter fun i => i ∈ S) = S := by ext; simp
    have e2 : (Finset.univ.filter fun i => i ∉ S) = Sᶜ := by ext; simp
    rw [e1, e2]
    field_simp
    ring
  have hlast : v (Fin.last (m + 1)) ≠ 0 := by
    by_cases h : Fin.last (m + 1) ∈ S
    · exact (hpos _ h).ne'
    · exact (hneg _ h).ne
  choose y hy hyT hyF using fun j => pattern_attained hpos hneg (hT j).1 (hT j).2
  let g : ℝ → ℝ := fun t => δ / 2 * (2 / Real.pi * Real.arctan t)
  have hg : StrictMono g := fun s t hst => by
    have := Real.arctan_strictMono hst
    have hpi := Real.pi_pos
    simp only [g]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left this (by positivity)) (by positivity)
  refine ⟨fun M i j => g ((M + 1 : ℝ) * y j i), fun M => ⟨m, by omega, dependentPoints v,
    fun j => WithLp.toLp 2 fun l : Fin m => y j l.castSucc.succ - y j 0,
    fun j z => Real.exp (g ((M + 1 : ℝ) * (z + y j 0))), fun j => ⟨fun s t hst => ?_, fun _ => Real.exp_pos _⟩,
    fun i j => ?_⟩, fun i j => ?_⟩
  · have hM : (0 : ℝ) < M + 1 := by positivity
    exact Real.exp_lt_exp.2 (hg (mul_lt_mul_of_pos_left (by linarith) hM))
  · simp only
    rw [affine_of_orthogonal hlast hsum (hy j) i]
  · have hM : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hpi := Real.pi_pos.ne'
    by_cases h : i ∈ T j
    · have h3 : Tendsto (fun M : ℕ => Real.arctan (((M : ℝ) + 1) * y j i)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (hM.atTop_mul_const (hyT j i h))
      have h4 := (h3.const_mul (2 / Real.pi)).const_mul (δ / 2)
      have h5 : δ / 2 * (2 / Real.pi * (Real.pi / 2)) = patternTable δ T i j := by
        simp only [patternTable, h, ite_true]
        field_simp
      rw [h5] at h4
      exact h4
    · have h3 : Tendsto (fun M : ℕ => Real.arctan (((M : ℝ) + 1) * y j i)) atTop (𝓝 (-(Real.pi / 2))) :=
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp (hM.atTop_mul_const_of_neg (hyF j i h))
      have h4 := (h3.const_mul (2 / Real.pi)).const_mul (δ / 2)
      have h5 : δ / 2 * (2 / Real.pi * -(Real.pi / 2)) = patternTable δ T i j := by
        simp only [patternTable, h, ite_false]
        field_simp
      rw [h5] at h4
      exact h4

/-- The error of a test at a limit of null tables is at most `α`, too. -/
theorem integral_le_of_limit {ι κ : Type*} [Fintype ι] [Fintype κ] {v : ℝ≥0} (hv : v ≠ 0) {H₀ : Set (ι → κ → ℝ)} {α : ℝ}
    {φ : (ι → κ → ℝ) → ℝ} (hφm : Measurable φ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (h0 : ∀ L ∈ H₀, ∫ x, φ x ∂(tableLaw v L) ≤ α) {F : ℕ → ι → κ → ℝ} (hF : ∀ M, F M ∈ H₀) {Q : ι → κ → ℝ}
    (hlim : ∀ i j, Tendsto (fun M => F M i j) atTop (𝓝 (Q i j))) : ∫ x, φ x ∂(tableLaw v Q) ≤ α := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h1 : Tendsto (fun M => Real.exp (tableInner (F M - Q) (F M - Q) / v) - 1) atTop (𝓝 0) := by
    have h2 : Tendsto (fun M => tableInner (F M - Q) (F M - Q)) atTop (𝓝 (∑ i : ι, ∑ j : κ, (0 : ℝ) * 0)) := by
      refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
      have h3 : Tendsto (fun M => (F M - Q) i j) atTop (𝓝 0) := by
        have := (hlim i j).sub_const (Q i j)
        rwa [sub_self] at this
      exact h3.mul h3
    have h4 := ((Real.continuous_exp.tendsto _).comp (h2.div_const (v : ℝ))).sub_const 1
    simpa using h4
  obtain ⟨M, hM⟩ := ((tendsto_order.1 h1).2 (η ^ 2) (by positivity)).exists
  have h2 := shift_bound hv Q (F M - Q) hφm hφ hη hM.le
  rw [add_sub_cancel] at h2
  have h3 := h0 _ (hF M)
  have h4 := (abs_le.1 h2).1
  linarith

/-! ## The theorem -/

theorem cutSystem_card {d N : ℕ} {A : Fin N → Finset (Fin (d + 1))} (hA : IsOrientedCutSystem A) : N = 2 ^ d - 1 := by
  classical
  let X := (Finset.univ : Finset (Finset (Fin (d + 1)))).filter fun S => S.Nonempty ∧ Sᶜ.Nonempty
  have h1 : X.card = 2 ^ (d + 1) - 2 := by
    have h2 : X = (Finset.univ.erase ∅).erase Finset.univ := by
      ext S
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, Finset.nonempty_iff_ne_empty]
      rw [and_comm, Ne, Ne, Finset.compl_eq_empty_iff]
    rw [h2, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
    · omega
    · exact Finset.mem_erase.2 ⟨Finset.univ_nonempty.ne_empty, Finset.mem_univ _⟩
  have h3 : X.card = N + N := by
    have h4 : X = (Finset.univ.image A) ∪ (Finset.univ.image fun k => (A k)ᶜ) := by
      ext S
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hS, hSc⟩
        obtain ⟨k, hk | hk, -⟩ := hA.2 S hS hSc
        · exact Or.inl ⟨k, hk⟩
        · exact Or.inr ⟨k, by rw [hk, compl_compl]⟩
      · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · exact hA.1 k
        · exact ⟨(hA.1 k).2, by rw [compl_compl]; exact (hA.1 k).1⟩
    have huniq (k l : Fin N) (h : A k = A l ∨ A k = (A l)ᶜ) : k = l :=
      (hA.2 (A l) (hA.1 l).1 (hA.1 l).2).unique h (Or.inl rfl)
    have h5 : Function.Injective A := fun k l h => huniq k l (Or.inl h)
    have h6 : Function.Injective fun k => (A k)ᶜ := fun k l h => h5 (compl_injective h)
    rw [h4, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ h5, Finset.card_image_of_injective _ h6,
      Finset.card_univ, Fintype.card_fin]
    rw [Finset.disjoint_left]
    intro S hS hS'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS hS'
    obtain ⟨k, rfl⟩ := hS
    obtain ⟨l, hl⟩ := hS'
    have hkl := huniq k l (Or.inr hl.symm)
    subst hkl
    obtain ⟨i, hi⟩ := (hA.1 k).1
    have := hl ▸ hi
    exact (Finset.mem_compl.1 this) hi
  have h7 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  omega

/-- Positive margins in all pre-selected columns give a Radon witness. -/
theorem witness_of_margins {d N : ℕ} {A : Fin N → Finset (Fin (d + 1))} (hA : IsOrientedCutSystem A)
    {L : Fin (d + 1) → Fin N → ℝ} (h : ∀ k, ∀ a ∈ A k, ∀ b ∉ A k, L b k < L a k) :
    RadonWitness (fun e p => Real.exp (L e p) : Matrix (Fin (d + 1)) (Fin N) ℝ) Finset.univ := by
  classical
  intro S _ hS hSc
  rw [← Finset.compl_eq_univ_sdiff] at hSc ⊢
  obtain ⟨k, hk | hk, -⟩ := hA.2 S hS hSc
  · exact ⟨k, Or.inl fun a ha b hb => Real.exp_lt_exp.2 (h k a (hk ▸ ha) b (by rw [hk]; exact Finset.mem_compl.1 hb))⟩
  · exact ⟨k, Or.inr fun a ha b hb => Real.exp_lt_exp.2 (h k b (hk ▸ hb) a (by
      rw [hk]
      exact fun h' => Finset.mem_compl.1 h' ha))⟩

/-- A null table fails in some column. -/
theorem null_fails {d N : ℕ} (hd : 2 ≤ d) {A : Fin N → Finset (Fin (d + 1))} (hA : IsOrientedCutSystem A)
    {L : Fin (d + 1) → Fin N → ℝ} (hL : L ∈ modelANull d) : ∃ k, ∃ a ∈ A k, ∃ b ∉ A k, L a k ≤ L b k := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨r, hr, hmod⟩ := hL
  exact thm3A_radon_bound_proved _ d hd Finset.univ (by simp) (witness_of_margins hA hn) r hr
    (modelA_quasilinear_proved r _ hmod)

theorem radon_upper {d N : ℕ} {A : Fin N → Finset (Fin (d + 1))} {σ : ℝ} {B : ℕ} {α δ : ℝ} (hd : 2 ≤ d)
    (hA : IsOrientedCutSystem A) (hσ : 0 < σ) (hB : 1 ≤ B) (hα : 0 < α) (hα4 : α < 1 / 4)
    (hδ : 8 * (σ * Real.sqrt ((d + Real.log (1 / α)) / B)) ≤ δ) :
    HasTest σ B (modelANull d) (radonAlternative A δ) α := by
  classical
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hl1 : 0 ≤ Real.log (1 / α) := (Real.log_nonneg (by norm_num)).trans (log_four_le hα hα4)
  set rate := σ * Real.sqrt ((d + Real.log (1 / α)) / B) with hrate
  have hr0 : 0 ≤ rate := by positivity
  have hrsq : rate ^ 2 = (σ ^ 2 / B) * (d + Real.log (1 / α)) := by
    rw [hrate, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  refine hasTest_of_region hσ hB (s := 2 * rate) (by positivity) ?_
    (R := ⋂ k, ⋂ a, ⋂ b, {x | a ∈ A k → b ∉ A k → 4 * rate ≤ x a k - x b k}) ?_ ?_ ?_
  · have h1 : -(2 * rate) ^ 2 / (2 * (σ ^ 2 / B)) = -(2 * d) + 2 * Real.log α := by
      have e1 : Real.log (1 / α) = -Real.log α := by rw [one_div, Real.log_inv]
      rw [mul_pow, hrsq, e1]
      field_simp
      try ring
    have h2 : Real.exp (-(2 * (d : ℝ)) + 2 * Real.log α) ≤ (1 / 4) ^ d * α ^ 2 := by
      rw [Real.exp_add]
      have e1 : Real.exp (2 * Real.log α) = α ^ 2 := by
        rw [mul_comm, Real.exp_mul, Real.exp_log hα]
        norm_cast
      have e2 : Real.exp (-(2 * (d : ℝ))) ≤ (1 / 4) ^ d := by
        have e3 : Real.exp (-(2 * (d : ℝ))) = Real.exp (-2) ^ d := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        rw [e3]
        refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ d
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (by norm_num) ?_
        have e4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have e5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]
          norm_num
        rw [e5]
        nlinarith
      rw [e1]
      exact mul_le_mul_of_nonneg_right e2 (by positivity)
    rw [h1, Fintype.card_fin, Fintype.card_fin]
    have h3 : ((d + 1 : ℕ) : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self
    have h4 : (N : ℝ) ≤ 2 ^ d := by
      rw [cutSystem_card hA]
      exact_mod_cast Nat.sub_le _ _
    have h5 : ((d + 1 : ℕ) : ℝ) * N ≤ 4 ^ d := by
      calc _ ≤ (2 : ℝ) ^ d * 2 ^ d := mul_le_mul h3 h4 (Nat.cast_nonneg _) (by positivity)
        _ = 4 ^ d := by rw [← mul_pow]; norm_num
    calc _ ≤ (4 : ℝ) ^ d * (2 * ((1 / 4) ^ d * α ^ 2)) := by
          refine mul_le_mul h5 (by linarith) (by positivity) (by positivity)
      _ = 2 * α ^ 2 * (4 * (1 / 4)) ^ d := by
          rw [mul_pow]
          ring
      _ ≤ α := by
          norm_num
          nlinarith
  · refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    by_cases h1 : a ∈ A k
    · by_cases h2 : b ∉ A k
      · simp only [h1, h2, forall_const, not_false_eq_true]
        exact measurableSet_le (f := fun _ => 4 * rate) (g := fun x : Fin (d + 1) → Fin N → ℝ => x a k - x b k)
          measurable_const (by fun_prop)
      · simp [h2]
    · simp [h1]
  · intro L hL x hx hxR
    obtain ⟨k, a, ha, b, hb, hle⟩ := null_fails hd hA hL
    simp only [Set.mem_iInter] at hxR
    have h1 : 4 * rate ≤ x a k - x b k := hxR k a b ha hb
    have a1 := abs_lt.1 (hx a k)
    have a2 := abs_lt.1 (hx b k)
    linarith
  · rintro L ⟨-, hL⟩ x hx
    simp only [Set.mem_iInter]
    intro k a b ha hb
    have h1 := hL k a ha b hb
    have a1 := abs_lt.1 (hx a k)
    have a2 := abs_lt.1 (hx b k)
    change 4 * rate ≤ x a k - x b k
    linarith

theorem radon_lower {d N : ℕ} {A : Fin N → Finset (Fin (d + 1))} {σ : ℝ} {B : ℕ} {α δ : ℝ} (hd : 2 ≤ d)
    (hA : IsOrientedCutSystem A) (hσ : 0 < σ) (hB : 1 ≤ B) (hα : 0 < α) (hα4 : α < 1 / 4) (hδ : 0 < δ)
    (ht : HasTest σ B (modelANull d) (radonAlternative A δ) α) :
    1 / 4 * (σ * Real.sqrt ((d + Real.log (1 / α)) / B)) ≤ δ := by
  classical
  obtain ⟨φ, hφm, hφ, h0, h1⟩ := ht
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hv0 : 0 < σ ^ 2 / (B : ℝ) := by positivity
  set v := Real.toNNReal (σ ^ 2 / B)
  have hv : v ≠ 0 := (Real.toNNReal_pos.2 hv0).ne'
  have hvc : (v : ℝ) = σ ^ 2 / B := Real.coe_toNNReal _ hv0.le
  have hN := cutSystem_card hA
  have hpow : 4 ≤ 2 ^ d := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  -- the alternative
  have hmem : patternTable δ A ∈ radonAlternative A δ := by
    have hm : ∀ k, ∀ a ∈ A k, ∀ b ∉ A k, patternTable δ A a k - patternTable δ A b k = δ := by
      intro k a ha b hb
      simp only [patternTable, ha, hb, ite_true, ite_false]
      ring
    refine ⟨thm3A_cofactorDim_proved _ d hd Finset.univ (by simp) (witness_of_margins hA fun k a ha b hb => ?_),
      fun k a ha b hb => (hm k a ha b hb).ge⟩
    linarith [hm k a ha b hb]
  have halt : 1 - α ≤ ∫ x, φ x ∂(tableLaw v (patternTable δ A)) := by
    have h2 := h1 _ hmem
    rw [observationLaw_eq, integral_sub (integrable_const _) (Integrable.of_bound hφm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ x).1]; exact (hφ x).2))] at h2
    simp only [integral_const, probReal_univ, one_smul] at h2
    change 1 - ∫ x, φ x ∂(tableLaw v (patternTable δ A)) ≤ α at h2
    linarith
  -- one entry changed
  choose st hst using fun k => (hA.1 k).1
  let a : Fin N → Fin (d + 1) → Fin N → ℝ := fun k i j => if i = st k ∧ j = k then -δ else 0
  let T : Fin N → Fin N → Finset (Fin (d + 1)) := fun k j => if j = k then (A k).erase (st k) else A j
  have hshift (k : Fin N) : patternTable δ A + a k = patternTable δ (T k) := by
    funext i j
    simp only [Pi.add_apply, patternTable, a, T]
    by_cases hj : j = k
    · subst hj
      by_cases hi : i = st j
      · subst hi
        simp only [hst, ite_true, and_self, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ite_false]
        ring
      · simp [hi]
    · simp [hj]
  have hnull (k : Fin N) : ∫ x, φ x ∂(tableLaw v (patternTable δ A + a k)) ≤ α := by
    rw [hshift k]
    obtain ⟨F, hF, hlim⟩ := patternTable_limit hd hδ (hA.1 k).1 (hA.1 k).2 (T k) (fun j => by
      by_cases hj : j = k
      · subst hj
        simp only [T, ite_true]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := h ▸ hst j
          simp at this
        · obtain ⟨b, hb⟩ := (hA.1 j).2
          have h2 : b ∈ (A j).erase (st j) := by
            rw [h]
            exact hb
          exact (Finset.mem_compl.1 hb) (Finset.mem_of_mem_erase h2)
      · simp only [T, hj, ite_false]
        have huniq := (hA.2 (A k) (hA.1 k).1 (hA.1 k).2).unique (y₁ := j) (y₂ := k)
        exact ⟨fun h => hj (huniq (Or.inl h) (Or.inl rfl)), fun h => hj (huniq (Or.inr h) (Or.inl rfl))⟩)
    exact integral_le_of_limit hv hφm hφ (fun L hL => h0 L hL) hF hlim
  have hinner (k l : Fin N) : tableInner (a k) (a l) = if k = l then δ ^ 2 else 0 := by
    unfold tableInner
    rw [Finset.sum_eq_single (st k) (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [a, hi])
      (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single k (fun j _ hj => by simp [a, hj])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h : k = l
    · subst h
      simp only [a, and_self, ite_true]
      ring
    · simp [a, h]
  -- one null table
  obtain ⟨k₀⟩ := this
  have hs := by
    have h2 := single_bound hv (patternTable δ A + a k₀) (-a k₀) hφm hφ hα hα4 (hnull k₀)
      (by rw [add_neg_cancel_right]; exact halt)
    have h3 : tableInner (-a k₀) (-a k₀) = δ ^ 2 := by
      have h4 := hinner k₀ k₀
      rw [ite_eq_left rfl] at h4
      rw [← h4]
      simp [tableInner]
    rw [h3] at h2
    exact half_log_le hα hα4 h2
  -- the mixture
  have : Nonempty (Fin N) := ⟨k₀⟩
  have hNpos : (0 : ℝ) < Fintype.card (Fin N) := by exact_mod_cast Fintype.card_pos
  have havg : (∑ k, ∫ x, φ x ∂(tableLaw v (patternTable δ A + a k))) / Fintype.card (Fin N) ≤ α := by
    rw [div_le_iff₀ hNpos]
    calc _ ≤ ∑ _k : Fin N, α := Finset.sum_le_sum fun k _ => hnull k
      _ = α * Fintype.card (Fin N) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hm := orthogonal_mixture hv (patternTable δ A) a (D := δ ^ 2) (fun i j h => by rw [hinner, ite_eq_right h])
    (fun i => by rw [hinner, ite_eq_left rfl]) hφm hφ (by
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _))
  have hl2 := Real.log_two_gt_d9
  have hlog : ((d : ℝ) - 3) * Real.log 2 ≤ δ ^ 2 / v := by
    have h2 : (2 : ℝ) ^ d / 8 ≤ Real.exp (δ ^ 2 / v) := by
      refine le_trans ?_ hm
      rw [Fintype.card_fin, hN, Nat.cast_sub (by omega)]
      push_cast
      have h3 : (4 : ℝ) ≤ 2 ^ d := by exact_mod_cast hpow
      linarith
    have h3 := (Real.log_le_iff_le_exp (by positivity)).2 h2
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h3
    push_cast at h3
    linarith
  have h4 := log_four_le hα hα4
  have h5 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hfin : (d + Real.log (1 / α)) / 16 ≤ δ ^ 2 / v := by nlinarith
  rw [hvc, le_div_iff₀ hv0] at hfin
  have hnn : 0 ≤ (d + Real.log (1 / α)) / B := div_nonneg (by linarith) hB'.le
  have hsq : (1 / 4 * (σ * Real.sqrt ((d + Real.log (1 / α)) / B))) ^ 2 ≤ δ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hnn]
    have h8 : σ ^ 2 * ((d + Real.log (1 / α)) / B) = (d + Real.log (1 / α)) * (σ ^ 2 / B) := by ring
    rw [h8]
    linarith
  exact le_of_sq_le_sq hsq hδ.le

theorem thm4B_radon_proved : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (d N : ℕ) (A : Fin N → Finset (Fin (d + 1))) (σ : ℝ) (B : ℕ)
    (α : ℝ), 2 ≤ d → IsOrientedCutSystem A → 0 < σ → 1 ≤ B → 0 < α → α < 1 / 4 →
      let rate := σ * Real.sqrt ((d + Real.log (1 / α)) / B)
      N = 2 ^ d - 1 ∧
      c * rate ≤ detectionThreshold σ B (modelANull d) (radonAlternative A) α ∧
      detectionThreshold σ B (modelANull d) (radonAlternative A) α ≤ C * rate ∧
      ∀ δ, C * rate ≤ δ → HasTest σ B (modelANull d) (radonAlternative A δ) α := by
  refine ⟨1 / 4, 8, by norm_num, by norm_num, fun d N A σ B α hd hA hσ hB hα hα4 => ⟨cutSystem_card hA, ?_⟩⟩
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 : 0 < Real.log (1 / α) := (Real.log_pos (by norm_num)).trans_le (log_four_le hα hα4)
  exact threshold_bounds (by positivity) (fun δ hδ h => radon_lower hd hA hσ hB hα hα4 hδ h)
    fun δ h => radon_upper hd hA hσ hB hα hα4 h

end EnhancerChannels
