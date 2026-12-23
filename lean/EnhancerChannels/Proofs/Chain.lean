-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Witness
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

namespace EnhancerChannels

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Hierarchy

/-- Extend the fractional curve to negative arguments using a positive
exponential branch with the same value at zero. -/
theorem extension {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < b - a*c) :
    ∃ f : ℝ → ℝ, (StrictMono f ∧ ∀ x, 0 < f x) ∧
      ∀ x, 0 ≤ x → f x = (a + b*x) / (1 + c*x) := by
  let f (x : ℝ) := if x < 0 then a * Real.exp x else (a + b*x) / (1 + c*x)
  have hleft (x : ℝ) (hx : x ≤ 0) : f x = a * Real.exp x := by
    rcases hx.eq_or_lt with rfl | h
    · simp [f]
    simp [f,h]
  have hright (x : ℝ) (hx : 0 ≤ x) : f x = (a + b*x) / (1 + c*x) :=
    by simp [f, hx.not_gt]
  refine ⟨f, ⟨StrictMonoOn.Iic_union_Ici (a := 0) ?_ ?_, ?_⟩, hright⟩
  · intro x hx y hy hxy
    rw [hleft x hx, hleft y hy]
    exact mul_lt_mul_of_pos_left (Real.exp_strictMono hxy) ha
  · intro x hx y hy hxy
    rw [hright x hx, hright y hy]
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_pos hd (sub_pos.mpr hxy)]
  · intro x
    rcases le_total x 0 with hx | hx
    · rw [hleft x hx]
      exact mul_pos ha (Real.exp_pos x)
    rw [hright x hx]
    positivity

omit [Fintype ι] [Fintype κ] in
theorem inclusion_one (Y : Matrix ι κ ℝ) (h : Y ∈ Tier1) : Y ∈ Tier2 := by
  obtain ⟨u,v,hu,hv,hY⟩ := h
  refine ⟨u,fun _ => 0,v,fun _ => 0,fun i => (hu i).le, fun p => ?_, fun e p => ?_⟩
  · simpa using And.intro (hv p).le (hv p)
  · simp [hY, mul_comm]

theorem inclusion_two (hE : 4 ≤ Fintype.card ι) (hP : 4 ≤ Fintype.card κ)
    (Y : Matrix ι κ ℝ) (hY : Y ∈ Y4) (h : Y ∈ Tier2) : Y ∈ Tier2B := by
  obtain ⟨u,a,b,c,hu,hf,he⟩ := (tier2_iff_thm1B_proved _ hY hE (by omega)).mp h
  choose f hf' he' using fun p =>
    extension (hf p).1 (hf p).2.1 (hf p).2.2.1 (hf p).2.2.2
  exact ⟨u,f,hf',fun e p => (he e p).trans (he' p _ (hu e)).symm⟩

theorem positive_samples (ι : Type*) [Fintype ι] :
    ∃ u : ι → ℝ, Function.Injective u ∧ ∀ e, 0 < u e := by
  refine ⟨fun e => (((Fintype.equivFin ι) e).val : ℝ) + 1, ?_, fun _ => by positivity⟩
  intro i j he
  apply (Fintype.equivFin ι).injective
  apply Fin.ext
  exact_mod_cast (add_right_cancel he)

omit [Fintype κ] in
theorem full_columns {Y : Matrix ι κ ℝ} (hE : 4 ≤ Fintype.card ι)
    (hpos : IsPositive Y) (hin : ∀ p, Function.Injective fun e => Y e p) : Y ∈ Y4 := by
  refine ⟨hpos, fun p => ?_⟩
  unfold ColumnHasDistinct
  rw [Set.ncard_range_of_injective (hin p), Nat.card_eq_fintype_card]
  exact hE

end Hierarchy

open Hierarchy

theorem thm2_strict_chain_proved (hE : 4 ≤ Fintype.card ι) (hP : 4 ≤ Fintype.card κ) :
    Tier1 ∩ Y4 ⊂ (Tier2 ∩ Y4 : Set (Matrix ι κ ℝ)) ∧
    Tier2 ∩ Y4 ⊂ (Tier2B ∩ Y4 : Set (Matrix ι κ ℝ)) ∧
    Tier2B ∩ Y4 ⊂ (Y4 : Set (Matrix ι κ ℝ)) := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  obtain ⟨p,q,hpq⟩ := exists_pair_ne κ
  obtain ⟨u,hin,hu⟩ := positive_samples ι
  have hne := hin.ne hij
  have h12 : Tier1 ∩ Y4 ⊆ (Tier2 ∩ Y4 : Set (Matrix ι κ ℝ)) :=
    fun {Y} h => ⟨inclusion_one Y h.1,h.2⟩
  have h23 : Tier2 ∩ Y4 ⊆ (Tier2B ∩ Y4 : Set (Matrix ι κ ℝ)) :=
    fun {Y} h => ⟨inclusion_two hE hP Y h.2 h.1,h.2⟩
  refine ⟨(Set.ssubset_iff_of_subset h12).mpr ?_,
    (Set.ssubset_iff_of_subset h23).mpr ?_,
    (Set.ssubset_iff_of_subset Set.inter_subset_right).mpr ?_⟩
  · let a (r : κ) : ℝ := if r = p then 0 else 1
    let Y : Matrix ι κ ℝ := fun e r => a r + u e
    have ha (r : κ) : 0 ≤ a r := by unfold a; split <;> norm_num
    have h4 : Y ∈ Y4 := full_columns hE (fun i r => add_pos_of_nonneg_of_pos (ha r) (hu i))
      (fun _ _ _ h => hin (add_left_cancel h))
    have h2 : Y ∈ Tier2 := by
      refine ⟨u,a,fun _ => 1,fun _ => 0,fun e => (hu e).le,fun r => ?_,fun e r => ?_⟩
      · simp [ha]
      simp [Y]
    refine ⟨Y,⟨h2,h4⟩,fun h => ?_⟩
    obtain ⟨v,w,_,_,he⟩ := h.1
    have minor : Y i p * Y j q = Y i q * Y j p := by simp only [he]; ring
    simp [Y,a,Ne.symm hpq] at minor
    exact hne (by linarith)
  · let P (r : κ) : PolIIParams := if r = p then ⟨0,1,1,0,1,1⟩ else ⟨0,1,0,1,1,1⟩
    have hadm (r : κ) : (P r).Admissible := by
      unfold P
      split <;> norm_num [PolIIParams.Admissible]
    have hw := thm2_polII_witness_proved hE u hin hu P hadm p q
      (by simp [P]) (by simp [P,Ne.symm hpq]) (by simp [P,Ne.symm hpq])
      (by norm_num [P,Ne.symm hpq,PolIIParams.kRel])
      (by norm_num [P,Ne.symm hpq,PolIIParams.kOn])
    exact ⟨_,⟨hw.1, PolIIParams.in_y4 hE hin hu hadm⟩,fun h => hw.2.2 h.1⟩
  · let Y : Matrix ι κ ℝ := fun e r => if r = p then u e else (u e)⁻¹
    have h4 : Y ∈ Y4 := by
      apply full_columns hE
      · intro e r
        unfold Y
        split
        · exact hu e
        exact inv_pos.mpr (hu e)
      intro r
      by_cases h : r = p
      · simpa only [Y,h,ite_true] using hin
      intro s t he
      exact hin (by simpa [Y, h] using he)
    refine ⟨Y,h4,fun h => ?_⟩
    obtain ⟨v,f,hf,he⟩ := h.1
    have ho : Y i p < Y j p ↔ Y i q < Y j q := by
      simp only [he, (hf p).1.lt_iff_lt, (hf q).1.lt_iff_lt]
    simp only [Y, Ne.symm hpq, ite_false, ite_true, inv_lt_inv₀ (hu i) (hu j)] at ho
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt.not_gt (ho.mp hlt)
    exact hgt.not_gt (ho.mpr hgt)

end EnhancerChannels
