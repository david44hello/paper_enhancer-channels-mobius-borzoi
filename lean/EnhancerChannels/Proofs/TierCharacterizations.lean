-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import Mathlib.Order.Monotone.Extension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The tier characterizations of Section 3

* `tier1_iff_minors_proved`: Tier 1 is the vanishing of all `2 × 2` minors (positive `Y`).
* `tier2B_iff_comonotone_proved`: Tier 2B is strict comonotonicity with matching tie classes.
* `tier2BWeak_iff_no_reversal_proved`: weak Tier 2B is the absence of strict `2 × 2` reversals.
* `tier3_reversal_excludes_proved`: a strict reversal excludes Tier 2B and weak Tier 2B.

Route for the Tier 2B characterizations: put `u_e := ∑_p Y e p`. On the sample, each column is a
function of `u_e` (strictly increasing, resp. non-decreasing). Its logarithm is extended from the
finite sample to all of `ℝ` (Mathlib's `MonotoneOn.exists_monotone_extension`; in the strict case
after subtracting `δ x` for `δ` the least sample slope, then adding it back), and `f_p := exp ∘ _`
is then positive.
-/

@[expose] public section

namespace EnhancerChannels

namespace TierAux

/-- A function monotone on a finite set of reals extends to a monotone function on `ℝ`. -/
theorem exists_monotone_extension_finset (S : Finset ℝ) (g : ℝ → ℝ)
    (hg : MonotoneOn g (S : Set ℝ)) : ∃ F : ℝ → ℝ, Monotone F ∧ ∀ x ∈ S, F x = g x := by
  obtain ⟨F, hF, hEq⟩ := hg.exists_monotone_extension (S.finite_toSet.image _).bddBelow
    (S.finite_toSet.image _).bddAbove
  exact ⟨F, hF, fun x hx => (hEq (Finset.mem_coe.2 hx)).symm⟩

/-- A positive lower bound `δ` for the slopes of a function strictly increasing on a finite set. -/
theorem exists_pos_slope_bound (S : Finset ℝ) (g : ℝ → ℝ) (hg : StrictMonoOn g (S : Set ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → δ * (b - a) ≤ g b - g a := by
  classical
  set D : Finset ℝ := insert 1 (((S ×ˢ S).filter (fun x => x.1 < x.2)).image
    (fun x => (g x.2 - g x.1) / (x.2 - x.1))) with hD
  have hDne : D.Nonempty := Finset.insert_nonempty _ _
  refine ⟨D.min' hDne, ?_, ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rw [hD, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨x, hx, rfl⟩
    · exact one_pos
    · rw [Finset.mem_filter, Finset.mem_product] at hx
      exact div_pos (sub_pos.2 (hg hx.1.1 hx.1.2 hx.2)) (sub_pos.2 hx.2)
  · intro a ha b hb hab
    have hmem : (g b - g a) / (b - a) ∈ D := by
      rw [hD]
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      exact ⟨(a, b), by simp [Finset.mem_filter, ha, hb, hab], rfl⟩
    have hle := Finset.min'_le D _ hmem
    rwa [le_div_iff₀ (sub_pos.2 hab)] at hle

/-- A function strictly increasing on a finite set of reals extends to a strictly increasing
function on `ℝ`. -/
theorem exists_strictMono_extension_finset (S : Finset ℝ) (g : ℝ → ℝ)
    (hg : StrictMonoOn g (S : Set ℝ)) : ∃ F : ℝ → ℝ, StrictMono F ∧ ∀ x ∈ S, F x = g x := by
  obtain ⟨δ, hδ, hslope⟩ := exists_pos_slope_bound S g hg
  have hmono : MonotoneOn (fun x => g x - δ * x) (S : Set ℝ) := by
    intro a ha b hb hab
    rcases hab.lt_or_eq with h | rfl
    · have hs := hslope a ha b hb h
      rw [mul_sub] at hs
      simp only
      linarith
    · exact le_rfl
  obtain ⟨M, hM, hEq⟩ := exists_monotone_extension_finset S _ hmono
  refine ⟨fun x => M x + δ * x, fun x y hxy => ?_, fun x hx => ?_⟩
  · exact add_lt_add_of_le_of_lt (hM hxy.le) (mul_lt_mul_of_pos_left hxy hδ)
  · simp only [hEq x hx]
    ring

section Links

variable {ι : Type*} [Fintype ι]

/-- The logarithm of `v`, read as a function of the latent value `u`. -/
noncomputable def logLink (u v : ι → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ e, u e = x then Real.log (v h.choose) else 0

theorem logLink_apply (u v : ι → ℝ) (hwd : ∀ e₁ e₂, u e₁ = u e₂ → v e₁ = v e₂) (e : ι) :
    logLink u v (u e) = Real.log (v e) := by
  have h : ∃ e', u e' = u e := ⟨e, rfl⟩
  rw [logLink, dite_eq_left h, hwd _ _ h.choose_spec]

theorem mem_image_univ {u : ι → ℝ} {x : ℝ} [DecidableEq ℝ] :
    x ∈ (Finset.univ.image u : Finset ℝ) ↔ ∃ e, u e = x := by
  simp

/-- A positive sample column `v` that is a non-decreasing function of `u` on the sample is
`f ∘ u` for a monotone positive `f : ℝ → ℝ`. -/
theorem exists_monotone_link (u v : ι → ℝ) (hv : ∀ e, 0 < v e)
    (hmono : ∀ e₁ e₂, u e₁ ≤ u e₂ → v e₁ ≤ v e₂) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ x, 0 < f x) ∧ ∀ e, v e = f (u e) := by
  classical
  have hwd : ∀ e₁ e₂, u e₁ = u e₂ → v e₁ = v e₂ := fun e₁ e₂ h =>
    le_antisymm (hmono _ _ h.le) (hmono _ _ h.ge)
  have hg : MonotoneOn (logLink u v) ((Finset.univ.image u : Finset ℝ) : Set ℝ) := by
    intro x hx y hy hxy
    obtain ⟨e₁, rfl⟩ := mem_image_univ.1 (Finset.mem_coe.1 hx)
    obtain ⟨e₂, rfl⟩ := mem_image_univ.1 (Finset.mem_coe.1 hy)
    rw [logLink_apply u v hwd, logLink_apply u v hwd]
    exact Real.log_le_log (hv _) (hmono _ _ hxy)
  obtain ⟨F, hF, hFeq⟩ := exists_monotone_extension_finset _ _ hg
  refine ⟨fun x => Real.exp (F x), Real.exp_monotone.comp hF, fun x => Real.exp_pos _,
    fun e => ?_⟩
  show v e = Real.exp (F (u e))
  rw [hFeq _ (mem_image_univ.2 ⟨e, rfl⟩), logLink_apply u v hwd, Real.exp_log (hv e)]

/-- A positive sample column `v` that is a strictly increasing function of `u` on the sample is
`f ∘ u` for a strictly increasing positive `f : ℝ → ℝ`. -/
theorem exists_strictMono_link (u v : ι → ℝ) (hv : ∀ e, 0 < v e)
    (hmono : ∀ e₁ e₂, u e₁ ≤ u e₂ → v e₁ ≤ v e₂)
    (hstrict : ∀ e₁ e₂, u e₁ < u e₂ → v e₁ < v e₂) :
    ∃ f : ℝ → ℝ, StrictMono f ∧ (∀ x, 0 < f x) ∧ ∀ e, v e = f (u e) := by
  classical
  have hwd : ∀ e₁ e₂, u e₁ = u e₂ → v e₁ = v e₂ := fun e₁ e₂ h =>
    le_antisymm (hmono _ _ h.le) (hmono _ _ h.ge)
  have hg : StrictMonoOn (logLink u v) ((Finset.univ.image u : Finset ℝ) : Set ℝ) := by
    intro x hx y hy hxy
    obtain ⟨e₁, rfl⟩ := mem_image_univ.1 (Finset.mem_coe.1 hx)
    obtain ⟨e₂, rfl⟩ := mem_image_univ.1 (Finset.mem_coe.1 hy)
    rw [logLink_apply u v hwd, logLink_apply u v hwd]
    exact Real.log_lt_log (hv _) (hstrict _ _ hxy)
  obtain ⟨F, hF, hFeq⟩ := exists_strictMono_extension_finset _ _ hg
  refine ⟨fun x => Real.exp (F x), Real.exp_strictMono.comp hF, fun x => Real.exp_pos _,
    fun e => ?_⟩
  show v e = Real.exp (F (u e))
  rw [hFeq _ (mem_image_univ.2 ⟨e, rfl⟩), logLink_apply u v hwd, Real.exp_log (hv e)]

end Links

end TierAux

section Tiers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open TierAux

-- The section binders are kept so that the type matches the statement exactly.
set_option linter.unusedSectionVars false in
/-- **Section 3**, Tier 1 is characterized by vanishing `2 × 2` minors (for positive `Y`). -/
theorem tier1_iff_minors_proved (Y : Matrix ι κ ℝ) (hpos : IsPositive Y) [Nonempty ι]
    [Nonempty κ] :
    Y ∈ Tier1 ↔ ∀ e₁ e₂ p q, Y e₁ p * Y e₂ q = Y e₁ q * Y e₂ p := by
  constructor
  · rintro ⟨u, v, -, -, hY⟩ e₁ e₂ p q
    simp only [hY]
    ring
  · intro h
    obtain ⟨e₀⟩ := ‹Nonempty ι›
    obtain ⟨p₀⟩ := ‹Nonempty κ›
    have h0 : Y e₀ p₀ ≠ 0 := (hpos e₀ p₀).ne'
    refine ⟨fun e => Y e p₀, fun p => Y e₀ p / Y e₀ p₀, fun e => hpos e p₀,
      fun p => div_pos (hpos e₀ p) (hpos e₀ p₀), fun e p => ?_⟩
    have hm : Y e p * Y e₀ p₀ = Y e p₀ * Y e₀ p := (h e e₀ p₀ p).symm
    calc Y e p = Y e p * Y e₀ p₀ / Y e₀ p₀ := by rw [mul_div_assoc, div_self h0, mul_one]
      _ = Y e p₀ * Y e₀ p / Y e₀ p₀ := by rw [hm]
      _ = Y e p₀ * (Y e₀ p / Y e₀ p₀) := by ring

/-- **Section 3**, Tier 2B is characterized by strict comonotonicity with identical tie classes
(for positive `Y`). -/
theorem tier2B_iff_comonotone_proved (Y : Matrix ι κ ℝ) (hpos : IsPositive Y) :
    Y ∈ Tier2B ↔ StrictlyComonotone Y := by
  constructor
  · rintro ⟨u, f, hf, hY⟩ e₁ e₂ p q
    simp only [hY, (hf p).1.lt_iff_lt, (hf q).1.lt_iff_lt]
  · intro hc
    set u : ι → ℝ := fun e => ∑ q, Y e q with hu
    have hmono : ∀ p e₁ e₂, u e₁ ≤ u e₂ → Y e₁ p ≤ Y e₂ p := by
      intro p e₁ e₂ hle
      by_contra hlt
      rw [not_le] at hlt
      have hsum : u e₂ < u e₁ :=
        Finset.sum_lt_sum_of_nonempty ⟨p, Finset.mem_univ p⟩
          (fun q _ => (hc e₂ e₁ p q).1 hlt)
      linarith
    have hstrict : ∀ p e₁ e₂, u e₁ < u e₂ → Y e₁ p < Y e₂ p := by
      intro p e₁ e₂ hlt
      by_contra hle
      rw [not_lt] at hle
      have hall : ∀ q, Y e₂ q ≤ Y e₁ q := by
        intro q
        by_contra hq
        rw [not_le] at hq
        exact absurd ((hc e₁ e₂ q p).1 hq) (not_lt.2 hle)
      have hsum : u e₂ ≤ u e₁ := Finset.sum_le_sum (fun q _ => hall q)
      linarith
    have hlink := fun p => exists_strictMono_link u (fun e => Y e p) (fun e => hpos e p)
      (hmono p) (hstrict p)
    choose f hf using hlink
    exact ⟨u, f, fun p => ⟨(hf p).1, (hf p).2.1⟩, fun e p => (hf p).2.2 e⟩

/-- **Section 3**, weakly non-decreasing `f_p` relax Tier 2B to the absence of strict `2 × 2`
reversals: `(Y_{e₁p} - Y_{e₂p})(Y_{e₁q} - Y_{e₂q}) ≥ 0` (for positive `Y`). -/
theorem tier2BWeak_iff_no_reversal_proved (Y : Matrix ι κ ℝ) (hpos : IsPositive Y) :
    Y ∈ Tier2BWeak ↔ ∀ e₁ e₂ p q, 0 ≤ (Y e₁ p - Y e₂ p) * (Y e₁ q - Y e₂ q) := by
  constructor
  · rintro ⟨u, f, hf, hY⟩ e₁ e₂ p q
    simp only [hY]
    rcases le_total (u e₁) (u e₂) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ((hf p).1 h))
        (sub_nonpos.2 ((hf q).1 h))
    · exact mul_nonneg (sub_nonneg.2 ((hf p).1 h)) (sub_nonneg.2 ((hf q).1 h))
  · intro hno
    set u : ι → ℝ := fun e => ∑ q, Y e q with hu
    have hcol : ∀ e₁ e₂ p q, Y e₁ p < Y e₂ p → Y e₁ q ≤ Y e₂ q := by
      intro e₁ e₂ p q hp
      by_contra hq
      rw [not_le] at hq
      have hneg : (Y e₁ p - Y e₂ p) * (Y e₁ q - Y e₂ q) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.2 hp) (sub_pos.2 hq)
      exact absurd (hno e₁ e₂ p q) (not_le.2 hneg)
    have hmono : ∀ p e₁ e₂, u e₁ ≤ u e₂ → Y e₁ p ≤ Y e₂ p := by
      intro p e₁ e₂ hle
      by_contra hlt
      rw [not_le] at hlt
      have hsum : u e₂ < u e₁ :=
        Finset.sum_lt_sum (fun q _ => hcol e₂ e₁ p q hlt) ⟨p, Finset.mem_univ p, hlt⟩
      linarith
    have hlink := fun p => exists_monotone_link u (fun e => Y e p) (fun e => hpos e p) (hmono p)
    choose f hf using hlink
    exact ⟨u, f, fun p => ⟨(hf p).1, (hf p).2.1⟩, fun e p => (hf p).2.2 e⟩

-- The section binders are kept so that the type matches the statement exactly.
set_option linter.unusedSectionVars false in
/-- **Section 3**, Tier 3: a strict `2 × 2` rank reversal falsifies every activating
one-dimensional model in Tier 2B and every weakly non-decreasing one. -/
theorem tier3_reversal_excludes_proved (Y : Matrix ι κ ℝ) (h : HasStrictReversal Y) :
    Y ∉ Tier2B ∧ Y ∉ Tier2BWeak := by
  obtain ⟨e₁, e₂, p, q, h₁, h₂⟩ := h
  have hweak : Y ∉ Tier2BWeak := by
    rintro ⟨u, f, hf, hY⟩
    rw [hY e₂ p, hY e₁ p] at h₁
    rw [hY e₁ q, hY e₂ q] at h₂
    exact lt_asymm ((hf p).1.reflect_lt h₁) ((hf q).1.reflect_lt h₂)
  refine ⟨fun hB => hweak ?_, hweak⟩
  obtain ⟨u, f, hf, hY⟩ := hB
  exact ⟨u, f, fun p => ⟨(hf p).1.monotone, (hf p).2⟩, hY⟩

end Tiers

end EnhancerChannels
