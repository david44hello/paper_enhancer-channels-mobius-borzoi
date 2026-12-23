-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.RadonBound
public import EnhancerChannels.Proofs.OrdinalCrossRatio
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# The printed Radon witness tables (Tables 3 and 4)

Each table is first checked as a Radon witness on its printed log values (a finite case split
over the subsets of the enhancer rows, each separation by `norm_num` on the printed decimals);
Theorem 5(1) with the link `exp` transfers the witness to the activity matrix `exp(L)`, and
Theorem 3A (`d = 2` resp. `d = 3`) then excludes the quasilinear models.
-/

@[expose] public section

namespace EnhancerChannels

/-- Strict separation of a cut `{A, E₀ \ A}` on a concrete table: introduce the two enhancers
and decide every case by membership and `norm_num` on the printed entries. -/
local macro "separate_cut " tab:ident : tactic =>
  `(tactic| (intro a ha b hb
             simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hb
             fin_cases a <;> fin_cases b <;> simp_all [$tab:ident] <;> norm_num))

/-- Table 3 log values: all three bipartitions of `{E0, E1, E2}` are strictly separated. -/
private theorem human_log_witness : RadonWitness humanLogTable Finset.univ := by
  intro A _ hA hB
  by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
    by_cases h2 : (2 : Fin 3) ∈ A
  -- `A = {0, 1, 2}`: the complement is empty.
  · exfalso
    obtain ⟨x, hx⟩ := hB
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
    fin_cases x <;> simp_all
  -- `A = {0, 1}` vs `{2}`: column `P1`, `E2` on top.
  · exact ⟨1, Or.inr (by separate_cut humanLogTable)⟩
  -- `A = {0, 2}` vs `{1}`: column `P0`, `E1` at the bottom.
  · exact ⟨0, Or.inl (by separate_cut humanLogTable)⟩
  -- `A = {0}` vs `{1, 2}`: column `P0`, `E0` on top.
  · exact ⟨0, Or.inl (by separate_cut humanLogTable)⟩
  -- `A = {1, 2}` vs `{0}`: column `P0`, `E0` on top.
  · exact ⟨0, Or.inr (by separate_cut humanLogTable)⟩
  -- `A = {1}` vs `{0, 2}`: column `P0`, `E1` at the bottom.
  · exact ⟨0, Or.inr (by separate_cut humanLogTable)⟩
  -- `A = {2}` vs `{0, 1}`: column `P1`, `E2` on top.
  · exact ⟨1, Or.inl (by separate_cut humanLogTable)⟩
  -- `A = ∅`.
  · exfalso
    obtain ⟨x, hx⟩ := hA
    fin_cases x <;> simp_all

/-- Table 4 log values: all seven bipartitions of `{E017, E086, E170, E263}` are strictly
separated. -/
private theorem mouse_log_witness : RadonWitness mouseLogTable Finset.univ := by
  intro A _ hA hB
  by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h1 : (1 : Fin 4) ∈ A <;>
    by_cases h2 : (2 : Fin 4) ∈ A <;> by_cases h3 : (3 : Fin 4) ∈ A
  -- `A = {0, 1, 2, 3}`: the complement is empty.
  · exfalso
    obtain ⟨x, hx⟩ := hB
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
    fin_cases x <;> simp_all
  -- `A = {0, 1, 2}` vs `{3}`: column `P025`, `E263` at the bottom.
  · exact ⟨4, Or.inl (by separate_cut mouseLogTable)⟩
  -- `A = {0, 1, 3}` vs `{2}`: column `P007`, `E170` on top.
  · exact ⟨0, Or.inr (by separate_cut mouseLogTable)⟩
  -- `A = {0, 1}` vs `{2, 3}`: column `P033`, `A` on top.
  · exact ⟨5, Or.inl (by separate_cut mouseLogTable)⟩
  -- `A = {0, 2, 3}` vs `{1}`: column `P007`, `E086` at the bottom.
  · exact ⟨0, Or.inl (by separate_cut mouseLogTable)⟩
  -- `A = {0, 2}` vs `{1, 3}`: column `P012`, `A` on top.
  · exact ⟨1, Or.inl (by separate_cut mouseLogTable)⟩
  -- `A = {0, 3}` vs `{1, 2}`: column `P014`, `A` on top.
  · exact ⟨3, Or.inl (by separate_cut mouseLogTable)⟩
  -- `A = {0}` vs `{1, 2, 3}`: column `P012`, `E017` on top.
  · exact ⟨1, Or.inl (by separate_cut mouseLogTable)⟩
  -- `A = {1, 2, 3}` vs `{0}`: column `P012`, `E017` on top.
  · exact ⟨1, Or.inr (by separate_cut mouseLogTable)⟩
  -- `A = {1, 2}` vs `{0, 3}`: column `P014`, `{0, 3}` on top.
  · exact ⟨3, Or.inr (by separate_cut mouseLogTable)⟩
  -- `A = {1, 3}` vs `{0, 2}`: column `P012`, `{0, 2}` on top.
  · exact ⟨1, Or.inr (by separate_cut mouseLogTable)⟩
  -- `A = {1}` vs `{0, 2, 3}`: column `P007`, `E086` at the bottom.
  · exact ⟨0, Or.inr (by separate_cut mouseLogTable)⟩
  -- `A = {2, 3}` vs `{0, 1}`: column `P033`, `{0, 1}` on top.
  · exact ⟨5, Or.inr (by separate_cut mouseLogTable)⟩
  -- `A = {2}` vs `{0, 1, 3}`: column `P007`, `E170` on top.
  · exact ⟨0, Or.inl (by separate_cut mouseLogTable)⟩
  -- `A = {3}` vs `{0, 1, 2}`: column `P025`, `E263` at the bottom.
  · exact ⟨4, Or.inr (by separate_cut mouseLogTable)⟩
  -- `A = ∅`.
  · exfalso
    obtain ⟨x, hx⟩ := hA
    fin_cases x <;> simp_all

/-- **Section 5.2, Table 3**: the printed human K562 `3 × 3` point values separate all three
bipartitions of `{E0, E1, E2}`, so the activity matrix `exp(L)` admits no quasilinear model with
`r ≤ 1` (by Theorem 3A with `d = 2`). -/
theorem table3_human_radon_proved :
    RadonWitness (fun e p => Real.exp (humanLogTable e p)) Finset.univ ∧
    ∀ r : ℕ, r ≤ 1 → ¬ IsQuasilinear r (fun e p => Real.exp (humanLogTable e p)) := by
  have hW : RadonWitness (fun e p => Real.exp (humanLogTable e p)) Finset.univ :=
    ((thm5_ordinal_invariance_proved humanLogTable (fun _ => Real.exp)
      (fun _ => Real.exp_strictMono.strictMonoOn _)).2.2 Finset.univ).mpr human_log_witness
  exact ⟨hW, fun r hr =>
    thm3A_radon_bound_proved _ 2 le_rfl Finset.univ (by simp) hW r (by omega)⟩

/-- **Section 5.3, Table 4**: the printed native mouse *Tfcp2l1* `4 × 6` point values separate
all seven bipartitions of `{E017, E086, E170, E263}`, so the activity matrix `exp(L)` admits no
quasilinear model (in particular no Model A or B) with `r ≤ 2` (by Theorem 3A with `d = 3`). -/
theorem table4_mouse_radon_proved :
    RadonWitness (fun e p => Real.exp (mouseLogTable e p)) Finset.univ ∧
    ∀ r : ℕ, r ≤ 2 → ¬ IsQuasilinear r (fun e p => Real.exp (mouseLogTable e p)) := by
  have hW : RadonWitness (fun e p => Real.exp (mouseLogTable e p)) Finset.univ :=
    ((thm5_ordinal_invariance_proved mouseLogTable (fun _ => Real.exp)
      (fun _ => Real.exp_strictMono.strictMonoOn _)).2.2 Finset.univ).mpr mouse_log_witness
  exact ⟨hW, fun r hr =>
    thm3A_radon_bound_proved _ 3 (by norm_num) Finset.univ (by simp) hW r (by omega)⟩

end EnhancerChannels
