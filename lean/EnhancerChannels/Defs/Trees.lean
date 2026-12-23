-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic

/-!
# Tree sums of a Markov graph

These definitions occur in the proofs of Theorem 1A only. No compared statement uses them.
-/

@[expose] public section

namespace EnhancerChannels

namespace MarkovGraph

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- One step towards the root along a choice `T` of outgoing arcs. -/
def treeStep (G : MarkovGraph V A) (s : V) (T : {w // w ≠ s} → A) (w : V) : V :=
  if h : w = s then s else G.tgt (T ⟨w, h⟩)

/-- `T` is a directed spanning tree rooted at `s` (an in-arborescence): it picks one outgoing
arc at every state `w ≠ s`, and following the picked arcs from any state reaches `s`. -/
def IsInTree (G : MarkovGraph V A) (s : V) (T : {w // w ≠ s} → A) : Prop :=
  (∀ w, G.src (T w) = w.1) ∧ ∀ w, ∃ n : ℕ, (G.treeStep s T)^[n] w = s

open Classical in
/-- The King–Altman (Kirchhoff) tree weight
`ρ_s(k) = ∑_{T ∈ Θ_s} ∏_{ℓ ∈ T} k_ℓ` over the directed spanning trees rooted at `s`. -/
noncomputable def kingAltmanWeight (G : MarkovGraph V A) (s : V) (k : A → ℝ) : ℝ :=
  ∑ T ∈ Finset.univ.filter (fun T => G.IsInTree s T), ∏ w, k (T w)

/-- The normaliser `Z(k) = ∑_s ρ_s(k)`. -/
noncomputable def kingAltmanNormaliser (G : MarkovGraph V A) (k : A → ℝ) : ℝ :=
  ∑ s, G.kingAltmanWeight s k

/-- The Markov chain tree theorem (Kirchhoff's matrix-tree theorem for Markov chains; cited in the
paper as [KingAltman1956, Estrada2016]; for nonnegative rates with positive normaliser see
P. De Leenheer, SIAM Review 62 (2020), Theorem 3, doi:10.1137/19M1265193), on the graph `G`: for
nonnegative rates with positive normaliser, every stationary distribution is `π_s = ρ_s / Z`. -/
def MarkovChainTreeTheorem (G : MarkovGraph V A) : Prop :=
  ∀ k : A → ℝ, (∀ ℓ, 0 ≤ k ℓ) → 0 < G.kingAltmanNormaliser k →
    ∀ π : V → ℝ, G.IsStationary k π → ∀ s, π s = G.kingAltmanWeight s k / G.kingAltmanNormaliser k

end MarkovGraph

end EnhancerChannels
