-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Lift
public import EnhancerChannels.Proofs.Interpolate
import Mathlib.Tactic.TFAE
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

open Mobius

omit [Fintype κ] in
theorem oriented_iff_carries {Y : Matrix ι κ ℝ} {p q : κ} {g : Mobius} :
    IsOrientedNullMap Y p q g ↔ Carries g (fun i => Y i p) (fun i => Y i q) := by
  have point (i : ι) :
      (hadamardLift Y p q *ᵥ nullVector g) i =
        Y i q * g.den (Y i p) - (g.α * Y i p + g.β) := by
    change (Mobius.lift (fun e => Y e p) (fun e => Y e q) *ᵥ nullVector g) i = _
    simp [lift_mul, nullVector, den]
    ring
  constructor
  · rintro ⟨hd, hker, hsign⟩
    have same (i j : ι) : 0 < g.den (Y i p) * g.den (Y j p) := by
      rcases hsign with hp | hn
      · exact mul_pos (hp i) (hp j)
      exact mul_pos_of_neg_of_neg (hn i) (hn j)
    refine ⟨hd, same, fun i => (eq_div_iff (left_ne_zero_of_mul (same i i).ne')).mpr ?_⟩
    apply sub_eq_zero.mp
    rw [← point, hker, Pi.zero_apply]
  intro h
  refine ⟨h.pos, ?_, ?_⟩
  · funext i
    rw [point, Pi.zero_apply, sub_eq_zero]
    exact (eq_div_iff (h.ne i)).mp (h.value i)
  by_cases hp : ∀ e, 0 < g.den (Y e p)
  · exact Or.inl hp
  push Not at hp
  obtain ⟨i, hi⟩ := hp
  right
  intro j
  exact ((mul_pos_iff.mp (h.same i j)).resolve_left (fun h => hi.not_gt h.1)).2

omit [Fintype ι] [Fintype κ] in
theorem tier2_to_pgl {Y : Matrix ι κ ℝ} (h : Y ∈ Tier2) : PoleFreePGLRealization Y := by
  obtain ⟨u,a,b,c,hu,hp,he⟩ := h
  refine ⟨u, fun p => ⟨b p,a p,c p,1⟩, fun p => ⟨?_,?_⟩, ?_⟩
  · simpa [Mobius.det] using (hp p).2.2.2
  · rintro x ⟨i,_,hi,_⟩
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (hp p).2.2.1 ((hu i).trans hi))
      zero_lt_one).ne'
  · intro e p
    rw [he]
    simp only [eval, add_comm (a p), add_comm (1 : ℝ)]

omit [Fintype ι] [Fintype κ] in
theorem activating_to_tier2 {Y : Matrix ι κ ℝ} (h : ActivatingKARealization Y) : Y ∈ Tier2 := by
  obtain ⟨u,a,b,c,hu,hp,he⟩ := h
  refine ⟨u,a,b,c,hu,fun p => ?_,he⟩
  obtain ⟨ha,hb,hc,hd⟩ := hp p
  exact ⟨ha.le,hb.le,hc.le,hd⟩

omit [Fintype κ] in
theorem pgl_to_rank {Y : Matrix ι κ ℝ} (hc : ∀ p, ColumnHasDistinct Y 4 p)
    (h : PoleFreePGLRealization Y) : HadamardRankThreeOriented Y := by
  obtain ⟨u,g,hg,hY⟩ := h
  have hv (p : κ) : Carries (g p) u (fun i => Y i p) :=
    Carries.of_poleFree (hg p).1 (hg p).2 (fun i => hY i p)
  intro p q
  have hpq := (hv q).comp (hv p).inverse
  exact ⟨((Carries.identity _).rank_eq hpq).trans
    (rank_self (three_samples (X := fun i => Y i p) (hc p))),
    _, oriented_iff_carries.mpr hpq⟩

omit [Fintype κ] in
theorem rank_to_cross {Y : Matrix ι κ ℝ} (h : HadamardRankThreeOriented Y) :
    CrossRatioInvariant Y := by
  constructor
  · intro i j p q
    obtain ⟨g,hg⟩ := (h p q).2
    exact (oriented_iff_carries.mp hg).order i j
  intro p q a b c d _
  obtain ⟨g,hg⟩ := (h p q).2
  have ha := oriented_iff_carries.mp hg
  rw [ha.value a, ha.value b, ha.value c, ha.value d]
  exact (g.cross_eq ha.pos.ne' (ha.ne a) (ha.ne b) (ha.ne c) (ha.ne d)).symm

theorem cross_to_activating {Y : Matrix ι κ ℝ} (hp : IsPositive Y)
    (hP : 2 ≤ Fintype.card κ) (hc : ∀ p, ColumnHasDistinct Y 4 p)
    (h : CrossRatioInvariant Y) : ActivatingKARealization Y := by
  have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p⟩ := hne
  have : Nonempty κ := ⟨p⟩
  refine Interpolation.of_cross_ratios (X := fun i => Y i p) (Y := fun i q => Y i q)
    (three_samples (hc p)) hp (fun q i j => h.1 i j p q) ?_
  intro q a b c d hab hac had hbc hbd hcd
  exact h.2 p q a b c d (by simp [hab,hac,had,hbc,hbd,hcd])

theorem thm1B_equivalence_proved (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (_hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (hcol : ∀ p, ColumnHasDistinct Y 4 p) :
    List.TFAE [ActivatingKARealization Y, PoleFreePGLRealization Y,
      HadamardRankThreeOriented Y, CrossRatioInvariant Y] := by
  tfae_have 1 → 2 := fun h => tier2_to_pgl (activating_to_tier2 h)
  tfae_have 2 → 3 := pgl_to_rank hcol
  tfae_have 3 → 4 := rank_to_cross
  tfae_have 4 → 1 := cross_to_activating hpos hP hcol
  tfae_finish

theorem tier2_iff_thm1B_proved (Y : Matrix ι κ ℝ) (hY : Y ∈ Y4)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) :
    Y ∈ Tier2 ↔ ActivatingKARealization Y := by
  exact ⟨fun h => ((thm1B_equivalence_proved Y hY.1 hE hP hY.2).out 2 1).mp
    (tier2_to_pgl h), activating_to_tier2⟩

end EnhancerChannels
