-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.GaussianTables
public import EnhancerChannels.Proofs.TierCharacterizations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! # Theorem 4B(1): the detection threshold for swaps -/

@[expose] public section

namespace EnhancerChannels

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The threshold lies between two bounds if no test exists below the first and one exists above the second. -/
theorem threshold_bounds {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ℝ} {B : ℕ} {H₀ : Set (ι → κ → ℝ)}
    {H₁ : ℝ → Set (ι → κ → ℝ)} {α lo hi : ℝ} (hhi : 0 < hi) (hlow : ∀ δ, 0 < δ → HasTest σ B H₀ (H₁ δ) α → lo ≤ δ)
    (hup : ∀ δ, hi ≤ δ → HasTest σ B H₀ (H₁ δ) α) :
    lo ≤ detectionThreshold σ B H₀ H₁ α ∧ detectionThreshold σ B H₀ H₁ α ≤ hi ∧
      ∀ δ, hi ≤ δ → HasTest σ B H₀ (H₁ δ) α :=
  ⟨le_csInf ⟨hi, hhi, hup hi le_rfl⟩ fun δ h => hlow δ h.1 h.2,
    csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨hhi, hup hi le_rfl⟩, hup⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Both nulls forbid strict reversals of the table. -/
theorem no_swap_of_null {H₀ : Set (ι → κ → ℝ)} (h : H₀ = activatingNull ∨ H₀ = activatingNullWeak) {L : ι → κ → ℝ}
    (hL : L ∈ H₀) {e₁ e₂ : ι} {p q : κ} (hp : L e₂ p < L e₁ p) (hq : L e₁ q < L e₂ q) : False := by
  have hrev : HasStrictReversal (fun e p => Real.exp (L e p)) :=
    ⟨e₁, e₂, p, q, Real.exp_lt_exp.2 hp, Real.exp_lt_exp.2 hq⟩
  rcases h with rfl | rfl
  · exact (tier3_reversal_excludes_proved _ hrev).1 hL
  · exact (tier3_reversal_excludes_proved _ hrev).2 hL

/-- The zero table lies in both nulls. -/
theorem zero_mem_null {H₀ : Set (ι → κ → ℝ)} (h : H₀ = activatingNull ∨ H₀ = activatingNullWeak) :
    (0 : ι → κ → ℝ) ∈ H₀ := by
  have hpos : IsPositive (fun (_ : ι) (_ : κ) => Real.exp ((0 : ι → κ → ℝ) ‹ι› ‹κ›)) := fun _ _ => Real.exp_pos _
  rcases h with rfl | rfl
  · exact (tier2B_iff_comonotone_proved _ hpos).2 fun _ _ _ _ => by simp
  · exact (tier2BWeak_iff_no_reversal_proved _ hpos).2 fun _ _ _ _ => by simp

/-- The table with entry `δ` at `(x, y)` and at `(x', y')` and `0` elsewhere. -/
def blockTable [DecidableEq ι] [DecidableEq κ] (δ : ℝ) (x x' : ι) (y y' : κ) : ι → κ → ℝ :=
  fun e p => (if e = x ∧ p = y then δ else 0) + if e = x' ∧ p = y' then δ else 0

omit [Fintype ι] [Fintype κ] in
theorem blockTable_swap [DecidableEq ι] [DecidableEq κ] (δ : ℝ) {x x' : ι} {y y' : κ} (hx : x ≠ x') (hy : y ≠ y') :
    SwapWithMargin (blockTable δ x x' y y') δ x x' y y' := by
  simp [SwapWithMargin, blockTable, hx, hy, hx.symm, hy.symm]

theorem blockTable_inner [DecidableEq ι] [DecidableEq κ] (δ : ℝ) {x x' : ι} {y y' : κ} (hx : x ≠ x') :
    tableInner (blockTable δ x x' y y') (blockTable δ x x' y y') = 2 * δ ^ 2 := by
  have h (e : ι) (p : κ) : blockTable δ x x' y y' e p * blockTable δ x x' y y' e p =
      (if e = x then if p = y then δ ^ 2 else 0 else 0) + if e = x' then if p = y' then δ ^ 2 else 0 else 0 := by
    unfold blockTable
    by_cases h1 : e = x
    · subst h1
      by_cases h2 : p = y <;> simp [h2, hx, sq]
    · by_cases h2 : e = x'
      · subst h2
        by_cases h3 : p = y' <;> simp [h1, h3, sq]
      · simp [h1, h2]
  unfold tableInner
  simp only [h, Finset.sum_add_distrib]
  have h1 (z : ι) (w : κ) : ∑ e, ∑ p, (if e = z then if p = w then δ ^ 2 else 0 else 0) = δ ^ 2 := by
    rw [Finset.sum_eq_single z (fun e _ he => by simp [he]) (fun h => absurd (Finset.mem_univ z) h)]
    simp
  rw [h1, h1]
  ring

/-- From `D/v ≥ log(1/(2α))` with `α < 1/4`. -/
theorem half_log_le {α t : ℝ} (hα : 0 < α) (hα4 : α < 1 / 4) (h : 1 / (2 * α) ≤ Real.exp t) :
    Real.log (1 / α) / 2 ≤ t := by
  have h1 : Real.log (1 / (2 * α)) ≤ t := (Real.log_le_iff_le_exp (by positivity)).2 h
  have h2 : Real.log (1 / (2 * α)) = Real.log (1 / α) - Real.log 2 := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    congr 1
    field_simp
  have h3 : Real.log 4 ≤ Real.log (1 / α) := Real.log_le_log (by norm_num) (by
    rw [le_div_iff₀ hα]
    linarith)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

theorem log_four_le {α : ℝ} (hα : 0 < α) (hα4 : α < 1 / 4) : Real.log 4 ≤ Real.log (1 / α) :=
  Real.log_le_log (by norm_num) (by
    rw [le_div_iff₀ hα]
    linarith)

theorem search_lower {E P : ℕ} {σ : ℝ} {B : ℕ} {α δ : ℝ} (hE : 2 ≤ E) (hP : 2 ≤ P) (hσ : 0 < σ) (hB : 1 ≤ B) (hα : 0 < α)
    (hα4 : α < 1 / 4) {H₀ : Set (Fin E → Fin P → ℝ)} (hH : H₀ = activatingNull ∨ H₀ = activatingNullWeak) (hδ : 0 < δ)
    (ht : HasTest σ B H₀ {L | ∃ e₁ e₂ p q, SwapWithMargin L δ e₁ e₂ p q} α) :
    1 / 6 * (σ * Real.sqrt ((Real.log (1 / α) + Real.log (E * P)) / B)) ≤ δ := by
  obtain ⟨φ, hφm, hφ, h0, h1⟩ := ht
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hv0 : 0 < σ ^ 2 / (B : ℝ) := by positivity
  set v := Real.toNNReal (σ ^ 2 / B)
  have hv : v ≠ 0 := (Real.toNNReal_pos.2 hv0).ne'
  have hvc : (v : ℝ) = σ ^ 2 / B := Real.coe_toNNReal _ hv0.le
  have hnull : ∫ x, φ x ∂(tableLaw v 0) ≤ α := h0 0 (zero_mem_null hH)
  let J := Fin (E / 2) × Fin (P / 2)
  have hE2 : 0 < E / 2 := by omega
  have hP2 : 0 < P / 2 := by omega
  have : Nonempty J := ⟨⟨⟨0, hE2⟩, ⟨0, hP2⟩⟩⟩
  let lo (n : ℕ) (i : Fin (n / 2)) : Fin n := ⟨2 * i, by omega⟩
  let up (n : ℕ) (i : Fin (n / 2)) : Fin n := ⟨2 * i + 1, by omega⟩
  have hlu (n : ℕ) (i j : Fin (n / 2)) : lo n i ≠ up n j := fun h => by
    have := congrArg Fin.val h
    simp only [lo, up] at this
    omega
  let a : J → Fin E → Fin P → ℝ := fun j => blockTable δ (lo E j.1) (up E j.1) (lo P j.2) (up P j.2)
  have halt (j : J) : 1 - α ≤ ∫ x, φ x ∂(tableLaw v (0 + a j)) := by
    have h2 := h1 (a j) ⟨_, _, _, _, blockTable_swap δ (hlu E _ _) (hlu P _ _)⟩
    rw [observationLaw_eq, integral_sub (integrable_const _) (Integrable.of_bound hφm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ x).1]; exact (hφ x).2))] at h2
    simp only [integral_const, probReal_univ, one_smul] at h2
    rw [zero_add]
    change 1 - ∫ x, φ x ∂(tableLaw v (a j)) ≤ α at h2
    linarith
  have hD (j : J) : tableInner (a j) (a j) = 2 * δ ^ 2 := blockTable_inner δ (hlu E _ _)
  have horth : ∀ i j : J, i ≠ j → tableInner (a i) (a j) = 0 := by
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ hij
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun p _ => ?_
    simp only [a, blockTable]
    by_contra hne
    apply hij
    have h2 := left_ne_zero_of_mul hne
    have h3 := right_ne_zero_of_mul hne
    have key (i : Fin (E / 2)) (k : Fin (P / 2)) (h : ((if e = lo E i ∧ p = lo P k then δ else 0) +
        if e = up E i ∧ p = up P k then δ else 0) ≠ 0) : (i : ℕ) = e / 2 ∧ (k : ℕ) = p / 2 := by
      by_cases c1 : e = lo E i ∧ p = lo P k
      · have e1 := congrArg Fin.val c1.1
        have e2 := congrArg Fin.val c1.2
        simp only [lo] at e1 e2
        omega
      · by_cases c2 : e = up E i ∧ p = up P k
        · have e1 := congrArg Fin.val c2.1
          have e2 := congrArg Fin.val c2.2
          simp only [up] at e1 e2
          omega
        · simp [c1, c2] at h
    have k1 := key _ _ h2
    have k2 := key _ _ h3
    exact Prod.ext (Fin.ext (k1.1.trans k2.1.symm)) (Fin.ext (k1.2.trans k2.2.symm))
  -- one alternative
  have hs := half_log_le hα hα4 (single_bound hv 0 (a (Classical.arbitrary J)) hφm hφ hα hα4 hnull (halt _))
  rw [hD] at hs
  -- the mixture
  have hNpos : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have havg : 1 - α ≤ (∑ j, ∫ x, φ x ∂(tableLaw v (0 + a j))) / Fintype.card J := by
    rw [le_div_iff₀ hNpos]
    calc (1 - α) * Fintype.card J = ∑ _j : J, (1 - α) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun j _ => halt j
  have hm := orthogonal_mixture hv 0 a horth hD hφm hφ (lt_of_lt_of_le (by linarith) (le_abs_self _))
  have hcard : ((E : ℝ) * P) / 9 ≤ Fintype.card J := by
    have e1 : (E : ℝ) ≤ 3 * (E / 2 : ℕ) := by exact_mod_cast (by omega : E ≤ 3 * (E / 2))
    have e2 : (P : ℝ) ≤ 3 * (P / 2 : ℕ) := by exact_mod_cast (by omega : P ≤ 3 * (P / 2))
    have e3 : (Fintype.card J : ℝ) = (E / 2 : ℕ) * (P / 2 : ℕ) := by simp [J]
    rw [e3]
    have := mul_le_mul e1 e2 (Nat.cast_nonneg P) (by positivity)
    linarith
  have hEP : (0 : ℝ) < (E : ℝ) * P := by
    have : 0 < E * P := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hl : Real.log (E * P) - 3 * Real.log (1 / α) ≤ 2 * δ ^ 2 / v := by
    have h2 : (E : ℝ) * P / 36 ≤ Real.exp (2 * δ ^ 2 / v) := by linarith
    have h3 := (Real.log_le_iff_le_exp (by positivity)).2 h2
    rw [Real.log_div hEP.ne' (by norm_num)] at h3
    have h4 : Real.log 36 ≤ 3 * Real.log 4 := by
      rw [show 3 * Real.log 4 = Real.log (4 ^ 3) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith [log_four_le hα hα4]
  have hfin : (Real.log (1 / α) + Real.log (E * P)) / 16 ≤ 2 * δ ^ 2 / v := by
    have hl0 : 0 ≤ Real.log (E * P) := Real.log_nonneg (by
      have : 1 ≤ E * P := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this)
    linarith
  rw [hvc, le_div_iff₀ hv0] at hfin
  have hsq : (1 / 6 * (σ * Real.sqrt ((Real.log (1 / α) + Real.log (E * P)) / B))) ^ 2 ≤ δ ^ 2 := by
    have hnn : 0 ≤ (Real.log (1 / α) + Real.log (E * P)) / B := by
      have h5 : 0 ≤ Real.log (E * P) := Real.log_nonneg (by
        have : 1 ≤ E * P := Nat.mul_pos (by omega) (by omega)
        exact_mod_cast this)
      have h6 := log_four_le hα hα4
      have h7 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      exact div_nonneg (by linarith) hB'.le
    rw [mul_pow, mul_pow, Real.sq_sqrt hnn]
    have h8 : σ ^ 2 * ((Real.log (1 / α) + Real.log (E * P)) / B) =
        (Real.log (1 / α) + Real.log (E * P)) * (σ ^ 2 / B) := by ring
    rw [h8]
    nlinarith
  exact le_of_sq_le_sq hsq hδ.le

theorem search_upper {E P : ℕ} {σ : ℝ} {B : ℕ} {α δ : ℝ} (hE : 2 ≤ E) (hP : 2 ≤ P) (hσ : 0 < σ) (hB : 1 ≤ B) (hα : 0 < α)
    (hα4 : α < 1 / 4) {H₀ : Set (Fin E → Fin P → ℝ)} (hH : H₀ = activatingNull ∨ H₀ = activatingNullWeak)
    (hδ : 8 * (σ * Real.sqrt ((Real.log (1 / α) + Real.log (E * P)) / B)) ≤ δ) :
    HasTest σ B H₀ {L | ∃ e₁ e₂ p q, SwapWithMargin L δ e₁ e₂ p q} α := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hEP1 : (1 : ℝ) ≤ (E : ℝ) * P := by
    have : 1 ≤ E * P := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hl1 : 0 ≤ Real.log (1 / α) := (Real.log_nonneg (by norm_num)).trans (log_four_le hα hα4)
  have hl2 : 0 ≤ Real.log (E * P) := Real.log_nonneg hEP1
  set rate := σ * Real.sqrt ((Real.log (1 / α) + Real.log (E * P)) / B) with hrate
  have hr0 : 0 ≤ rate := by positivity
  have hrsq : rate ^ 2 = (σ ^ 2 / B) * (Real.log (1 / α) + Real.log (E * P)) := by
    rw [hrate, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  refine hasTest_of_region hσ hB (s := 2 * rate) (by positivity) ?_
    (R := ⋃ e₁, ⋃ e₂, ⋃ p, ⋃ q, {x | 4 * rate ≤ x e₁ p - x e₂ p ∧ 4 * rate ≤ x e₂ q - x e₁ q}) ?_ ?_ ?_
  · have h1 : -(2 * rate) ^ 2 / (2 * (σ ^ 2 / B)) = -(2 * (Real.log (1 / α) + Real.log (E * P))) := by
      rw [mul_pow, hrsq]
      field_simp
      try ring
    have h2 : Real.exp (-(2 * (Real.log (1 / α) + Real.log (E * P)))) = α ^ 2 / ((E : ℝ) * P) ^ 2 := by
      have h3 : -(2 * (Real.log (1 / α) + Real.log (E * P))) = Real.log (α ^ 2 / ((E : ℝ) * P) ^ 2) := by
        have e1 : Real.log (1 / α) = -Real.log α := by rw [one_div, Real.log_inv]
        have e2 : Real.log (α ^ 2 / ((E : ℝ) * P) ^ 2) = 2 * Real.log α - 2 * Real.log (E * P) := by
          rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast
          ring
        rw [e1, e2]
        ring
      rw [h3, Real.exp_log (by positivity)]
    rw [h1, h2, Fintype.card_fin, Fintype.card_fin]
    have h4 : (E : ℝ) * P * (2 * (α ^ 2 / ((E : ℝ) * P) ^ 2)) = 2 * α ^ 2 / ((E : ℝ) * P) := by field_simp
    rw [h4, div_le_iff₀ (by positivity)]
    nlinarith
  · refine MeasurableSet.iUnion fun e₁ => MeasurableSet.iUnion fun e₂ => MeasurableSet.iUnion fun p =>
      MeasurableSet.iUnion fun q => ?_
    exact (measurableSet_le (f := fun _ => 4 * rate) (g := fun x : Fin E → Fin P → ℝ => x e₁ p - x e₂ p)
      measurable_const (by fun_prop)).inter (measurableSet_le (f := fun _ => 4 * rate)
      (g := fun x : Fin E → Fin P → ℝ => x e₂ q - x e₁ q) measurable_const (by fun_prop))
  · intro L hL x hx hxR
    simp only [Set.mem_iUnion] at hxR
    obtain ⟨e₁, e₂, p, q, h1, h2⟩ := hxR
    have a1 := abs_lt.1 (hx e₁ p)
    have a2 := abs_lt.1 (hx e₂ p)
    have a3 := abs_lt.1 (hx e₁ q)
    have a4 := abs_lt.1 (hx e₂ q)
    exact no_swap_of_null hH hL (e₁ := e₁) (e₂ := e₂) (p := p) (q := q) (by linarith) (by linarith)
  · rintro L ⟨e₁, e₂, p, q, h1, h2⟩ x hx
    simp only [Set.mem_iUnion]
    have a1 := abs_lt.1 (hx e₁ p)
    have a2 := abs_lt.1 (hx e₂ p)
    have a3 := abs_lt.1 (hx e₁ q)
    have a4 := abs_lt.1 (hx e₂ q)
    exact ⟨e₁, e₂, p, q, by linarith, by linarith⟩

theorem thm4B_search_proved : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (E P : ℕ) (σ : ℝ) (B : ℕ) (α : ℝ), 2 ≤ E → 2 ≤ P → 0 < σ →
    1 ≤ B → 0 < α → α < 1 / 4 → ∀ H₀ : Set (Fin E → Fin P → ℝ), H₀ = activatingNull ∨ H₀ = activatingNullWeak →
      let rate := σ * Real.sqrt ((Real.log (1 / α) + Real.log (E * P)) / B)
      let H₁ := fun δ : ℝ => {L : Fin E → Fin P → ℝ | ∃ e₁ e₂ p q, SwapWithMargin L δ e₁ e₂ p q}
      c * rate ≤ detectionThreshold σ B H₀ H₁ α ∧ detectionThreshold σ B H₀ H₁ α ≤ C * rate ∧
      ∀ δ, C * rate ≤ δ → HasTest σ B H₀ (H₁ δ) α := by
  refine ⟨1 / 6, 8, by norm_num, by norm_num, fun E P σ B α hE hP hσ hB hα hα4 H₀ hH => ?_⟩
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 : 0 < Real.log (1 / α) := (Real.log_pos (by norm_num)).trans_le (log_four_le hα hα4)
  have h2 : 0 ≤ Real.log (E * P) := Real.log_nonneg (by
    have : 1 ≤ E * P := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this)
  exact threshold_bounds (by positivity) (fun δ hδ h => search_lower hE hP hσ hB hα hα4 hH hδ h)
    fun δ h => search_upper hE hP hσ hB hα hα4 hH h

theorem thm4B_swap_proved : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (σ : ℝ) (B : ℕ) (α : ℝ), 0 < σ → 1 ≤ B → 0 < α → α < 1 / 4 →
    ∀ H₀ : Set (Fin 2 → Fin 2 → ℝ), H₀ = activatingNull ∨ H₀ = activatingNullWeak →
      let rate := σ * Real.sqrt (Real.log (1 / α) / B)
      let H₁ := fun δ : ℝ => {L : Fin 2 → Fin 2 → ℝ | SwapWithMargin L δ 0 1 0 1 ∨ SwapWithMargin L δ 1 0 0 1}
      c * rate ≤ detectionThreshold σ B H₀ H₁ α ∧ detectionThreshold σ B H₀ H₁ α ≤ C * rate ∧
      ∀ δ, C * rate ≤ δ → HasTest σ B H₀ (H₁ δ) α := by
  refine ⟨1 / 6, 16, by norm_num, by norm_num, fun σ B α hσ hB hα hα4 H₀ hH => ?_⟩
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h4 := log_four_le hα hα4
  have h1 : 0 < Real.log (1 / α) := (Real.log_pos (by norm_num)).trans_le h4
  have hset (δ : ℝ) (hδ : 0 < δ) : {L : Fin 2 → Fin 2 → ℝ | SwapWithMargin L δ 0 1 0 1 ∨ SwapWithMargin L δ 1 0 0 1} =
      {L | ∃ e₁ e₂ p q, SwapWithMargin L δ e₁ e₂ p q} := by
    ext L
    constructor
    · rintro (h | h)
      · exact ⟨_, _, _, _, h⟩
      · exact ⟨_, _, _, _, h⟩
    · intro h
      simp only [Set.mem_setOf_eq, Fin.exists_fin_two, SwapWithMargin] at h ⊢
      rcases h with (((h | h) | (h | h)) | ((h | h) | (h | h))) | (((h | h) | (h | h)) | ((h | h) | (h | h))) <;>
        obtain ⟨h1, h2⟩ := h <;>
        first
          | (exfalso; linarith)
          | (left; exact ⟨by linarith, by linarith⟩)
          | (right; exact ⟨by linarith, by linarith⟩)
  have hlog : Real.log ((2 : ℕ) * (2 : ℕ)) = Real.log 4 := by norm_num
  have hr1 : σ * Real.sqrt (Real.log (1 / α) / B) ≤
      σ * Real.sqrt ((Real.log (1 / α) + Real.log ((2 : ℕ) * (2 : ℕ))) / B) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hB'.le)) hσ.le
    rw [hlog]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have hr2 : σ * Real.sqrt ((Real.log (1 / α) + Real.log ((2 : ℕ) * (2 : ℕ))) / B) ≤
      2 * (σ * Real.sqrt (Real.log (1 / α) / B)) := by
    have : Real.sqrt ((Real.log (1 / α) + Real.log ((2 : ℕ) * (2 : ℕ))) / B) ≤ 2 * Real.sqrt (Real.log (1 / α) / B) := by
      rw [show (2 : ℝ) * Real.sqrt (Real.log (1 / α) / B) = Real.sqrt (2 ^ 2 * (Real.log (1 / α) / B)) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_le_sqrt ?_
      rw [hlog, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hB'.le
    nlinarith
  refine threshold_bounds (by positivity) (fun δ hδ h => ?_) fun δ h => ?_
  · rw [hset δ hδ] at h
    have := search_lower le_rfl le_rfl hσ hB hα hα4 hH hδ h
    linarith
  · have hδ : 0 < δ := lt_of_lt_of_le (by positivity) h
    rw [hset δ hδ]
    exact search_upper le_rfl le_rfl hσ hB hα hα4 hH (by linarith)

end EnhancerChannels
