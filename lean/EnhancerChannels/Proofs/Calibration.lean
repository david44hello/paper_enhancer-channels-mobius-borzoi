-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Equivalence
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
theorem transfer_rank {Y Z : Matrix ι κ ℝ} {f : κ → Mobius}
    (h : ∀ p, Carries (f p) (fun i => Y i p) (fun i => Z i p))
    (hY : HadamardRankThreeOriented Y) : HadamardRankThreeOriented Z := by
  intro p q
  obtain ⟨hr,g,hg⟩ := hY p q
  exact ⟨((h p).rank_eq (h q)).trans hr, _,
    oriented_iff_carries.mpr ((h q).comp ((oriented_iff_carries.mp hg).comp (h p).inverse))⟩

omit [Fintype κ] in
theorem transfer_distinct {Y Z : Matrix ι κ ℝ} {f : Mobius} {p : κ}
    (h : Carries f (fun i => Y i p) (fun i => Z i p))
    (hc : ColumnHasDistinct Y 4 p) : ColumnHasDistinct Z 4 p := by
  refine le_trans hc (Set.ncard_le_ncard_of_injOn f.eval ?_ ?_ (Set.finite_range _))
  · rintro _ ⟨i,rfl⟩
    exact ⟨i,h.value i⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
  exact (f.inv_eval _ h.pos.ne' (h.ne i)).symm.trans
    ((congrArg f.inv.eval he).trans (f.inv_eval _ h.pos.ne' (h.ne j)))

theorem rank_iff_tier2 (Y : Matrix ι κ ℝ) (hY : Y ∈ Y4)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) :
    HadamardRankThreeOriented Y ↔ Y ∈ Tier2 := by
  rw [tier2_iff_thm1B_proved Y hY hE hP]
  exact (thm1B_equivalence_proved Y hY.1 hE hP hY.2).out 3 1

theorem thm5_projective_invariance_proved [DecidableEq ι] (Y : Matrix ι κ ℝ) (hY : Y ∈ Y4)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (h : κ → Mobius)
    (hdet : ∀ p, 0 < (h p).det) (hpole : ∀ p, (h p).PoleFreeOn (sampleHull fun e => Y e p))
    (hpos' : IsPositive (fun e p => (h p).eval (Y e p))) :
    ((fun e p => (h p).eval (Y e p)) ∈ (Tier2 : Set (Matrix ι κ ℝ)) ↔ Y ∈ Tier2) ∧
    (∀ p q, (hadamardLift (fun e p => (h p).eval (Y e p)) p q).rank = 3 ↔
      (hadamardLift Y p q).rank = 3) ∧
    (∀ p q g, IsOrientedNullMap Y p q g →
      IsOrientedNullMap (fun e p => (h p).eval (Y e p)) p q ((h q).comp (g.comp (h p).inv))) := by
  let Z : Matrix ι κ ℝ := fun i p => (h p).eval (Y i p)
  have hv (p : κ) : Carries (h p) (fun i => Y i p) (fun i => Z i p) :=
    Carries.of_poleFree (hdet p) (hpole p) (fun _ => rfl)
  have hZ : Z ∈ Y4 := ⟨hpos', fun p => transfer_distinct (Y := Y) (Z := Z) (hv p) (hY.2 p)⟩
  refine ⟨?_, fun p q => ?_, fun p q g hg => ?_⟩
  · change Z ∈ Tier2 ↔ Y ∈ Tier2
    rw [← rank_iff_tier2 Z hZ hE hP, ← rank_iff_tier2 Y hY hE hP]
    exact ⟨transfer_rank (f := fun p => (h p).inv) (fun p => (hv p).inverse),
      transfer_rank hv⟩
  · have hr : (hadamardLift Z p q).rank = (hadamardLift Y p q).rank := (hv p).rank_eq (hv q)
    exact iff_of_eq (congrArg (fun r => r = 3) hr)
  · exact oriented_iff_carries.mpr
      ((hv q).comp ((oriented_iff_carries.mp hg).comp (hv p).inverse))

end EnhancerChannels
