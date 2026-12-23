-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.MarkovChainTree
public import EnhancerChannels.Proofs.Thm1A
public import EnhancerChannels.Proofs.Thm1AExamples
import Mathlib.Tactic.Linarith

/-! # Theorem 1A: the stationary distribution exists and is unique -/

@[expose] public section

namespace EnhancerChannels

open MarkovGraph MarkovChainTreeProof Thm1AProof

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- For nonnegative rates with positive normaliser, `ρ_s / Z` is the one stationary distribution. -/
theorem existsUnique_isStationary (G : MarkovGraph V A) (k : A → ℝ) (hk : ∀ ℓ, 0 ≤ k ℓ)
    (hZ : 0 < G.kingAltmanNormaliser k) : ∃! π, G.IsStationary k π := by
  refine ⟨fun s => G.kingAltmanWeight s k / G.kingAltmanNormaliser k,
    ⟨fun s => div_nonneg (kingAltmanWeight_nonneg G s k hk) hZ.le, ?_, fun s => ?_⟩,
    fun π hπ => funext fun s => markovChainTreeTheorem_proved G k hk hZ π hπ s⟩
  · rw [← Finset.sum_div]
    exact div_self hZ.ne'
  · have h := tree_balance G k s
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [h]

omit [DecidableEq A] in
/-- A strongly connected graph whose arcs outside one state `s` have positive rates has a positive normaliser. -/
theorem normaliser_pos_of_input (G : MarkovGraph V A) (hconn : G.StronglyConnected) (s : V) (k : A → ℝ)
    (hk : ∀ ℓ, 0 ≤ k ℓ) (hpos : ∀ ℓ, G.src ℓ ≠ s → 0 < k ℓ) : 0 < G.kingAltmanNormaliser k := by
  obtain ⟨T, hT⟩ := exists_isInTree G hconn s
  exact kingAltmanNormaliser_pos G k hk s
    (kingAltmanWeight_pos G s k hk T hT fun w => hpos _ (by rw [hT.1 w]; exact w.2))

theorem IsSingleStateInput.rate_nonneg {G : MarkovGraph V A} {uStar : V} {k₀ γ : A → ℝ} {r : V → ℝ} {φ : A → ℝ}
    (h : IsSingleStateInput G uStar k₀ γ r φ) {u : ℝ} (hu : 0 ≤ u) (ℓ : A) : 0 ≤ affineRate k₀ γ u ℓ := by
  unfold affineRate
  by_cases hs : G.src ℓ = uStar
  · exact add_nonneg (h.input ℓ hs).1 (mul_nonneg (h.input ℓ hs).2 hu)
  · rw [(h.other ℓ hs).2, zero_mul, add_zero]
    exact (h.other ℓ hs).1.le

theorem thm1A_stationary_proved (G : MarkovGraph V A) (uStar : V) (k₀ γ : A → ℝ) (r : V → ℝ) (φ : A → ℝ)
    (h : IsSingleStateInput G uStar k₀ γ r φ) (u : ℝ) (hu : 0 ≤ u) :
    ∃! π, G.IsStationary (affineRate k₀ γ u) π := by
  refine existsUnique_isStationary G _ (h.rate_nonneg hu)
    (normaliser_pos_of_input G h.connected uStar _ (h.rate_nonneg hu) fun ℓ hs => ?_)
  unfold affineRate
  rw [(h.other ℓ hs).2, zero_mul, add_zero]
  exact (h.other ℓ hs).1

theorem thm1A_stationary_pos_proved (G : MarkovGraph V A) (hconn : G.StronglyConnected) (hV : Nonempty V) (k : A → ℝ)
    (hk : ∀ ℓ, 0 < k ℓ) : ∃! π, G.IsStationary k π :=
  existsUnique_isStationary G k (fun ℓ => (hk ℓ).le)
    (normaliser_pos_of_input G hconn hV.some k (fun ℓ => (hk ℓ).le) fun ℓ _ => hk ℓ)

/-- The readout of a graph without loops stays bounded for `u ≥ 0`: what flows out of `uStar` equals what flows in, and the
inflow comes from the other states at constant rates. -/
theorem readout_le {G : MarkovGraph V A} {uStar : V} {k₀ γ : A → ℝ} {r : V → ℝ} {φ : A → ℝ}
    (h : IsSingleStateInput G uStar k₀ γ r φ) (hloop : ∀ ℓ, G.src ℓ ≠ G.tgt ℓ) {u : ℝ} (hu : 0 ≤ u) {π : V → ℝ}
    (hπ : G.IsStationary (affineRate k₀ γ u) π) :
    G.readout r φ (affineRate k₀ γ u) π ≤ ∑ s, r s + ∑ ℓ, φ ℓ * ∑ ℓ', |k₀ ℓ'| := by
  classical
  have hle : ∀ s, π s ≤ 1 := fun s => by
    rw [← hπ.2.1]
    exact Finset.single_le_sum (fun t _ => hπ.1 t) (Finset.mem_univ s)
  have hflux : ∀ ℓ, affineRate k₀ γ u ℓ * π (G.src ℓ) ≤ ∑ ℓ', |k₀ ℓ'| := by
    intro ℓ
    by_cases hs : G.src ℓ = uStar
    · calc affineRate k₀ γ u ℓ * π (G.src ℓ)
          ≤ ∑ ℓ' ∈ Finset.univ.filter (fun ℓ' => G.src ℓ' = uStar), affineRate k₀ γ u ℓ' * π uStar := by
            rw [hs]
            exact Finset.single_le_sum (f := fun ℓ' => affineRate k₀ γ u ℓ' * π uStar)
              (fun ℓ' _ => mul_nonneg (h.rate_nonneg hu ℓ') (hπ.1 _)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
        _ = ∑ ℓ' ∈ Finset.univ.filter (fun ℓ' => G.tgt ℓ' = uStar), affineRate k₀ γ u ℓ' * π (G.src ℓ') :=
            hπ.2.2 uStar
        _ ≤ ∑ ℓ' ∈ Finset.univ.filter (fun ℓ' => G.tgt ℓ' = uStar), |k₀ ℓ'| := by
            refine Finset.sum_le_sum fun ℓ' hℓ' => ?_
            have hne : G.src ℓ' ≠ uStar := fun he => hloop ℓ' (he.trans (Finset.mem_filter.mp hℓ').2.symm)
            have hr : affineRate k₀ γ u ℓ' = k₀ ℓ' := by simp [affineRate, (h.other ℓ' hne).2]
            rw [hr]
            exact (mul_le_of_le_one_right (h.other ℓ' hne).1.le (hle _)).trans (le_abs_self _)
        _ ≤ ∑ ℓ', |k₀ ℓ'| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
    · have hr : affineRate k₀ γ u ℓ = k₀ ℓ := by simp [affineRate, (h.other ℓ hs).2]
      rw [hr]
      exact ((mul_le_of_le_one_right (h.other ℓ hs).1.le (hle _)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun ℓ' => |k₀ ℓ'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ℓ))
  unfold readout
  refine add_le_add (Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (h.readout_nonneg.1 s) (hle s))
    (Finset.sum_le_sum fun ℓ _ => ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hflux ℓ) (h.readout_nonneg.2 ℓ)

/-- A family of bounded or restricted responses misses the function `u`. -/
theorem linear_mem_activating : (fun u : NNReal => (u : ℝ)) ∈ activatingResponses :=
  ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, fun u => by simp⟩

theorem linear_not_bounded {C : ℝ} (h : ∀ u : NNReal, (u : ℝ) ≤ C) : False := by
  have h1 := h ⟨|C| + 1, by positivity⟩
  have h2 : |C| + 1 ≤ C := h1
  linarith [le_abs_self C]

theorem thm1A_activating_subclass_proved :
    multiplicativeResponses ⊂ activatingResponses ∧ additiveResponses ⊂ activatingResponses ∧
    telegraphResponses ⊂ activatingResponses ∧ sheaAckersResponses ⊂ activatingResponses ∧
    cycleResponses ∩ activatingResponses ⊂ activatingResponses := by
  have hsat : (fun u : NNReal => (1 + 2 * (u : ℝ)) / (1 + 1 * u)) ∈ activatingResponses :=
    ⟨1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, fun u => rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (Set.ssubset_iff_of_subset ?_).2 ⟨_, hsat, ?_⟩
    · rintro f ⟨b, hb, hf⟩
      exact ⟨0, b, 0, le_rfl, hb.le, le_rfl, by simpa using hb, fun u => by simp [hf]⟩
    · rintro ⟨b, _, hf⟩
      have h0 := hf 0
      norm_num at h0
  · refine (Set.ssubset_iff_of_subset ?_).2 ⟨_, hsat, ?_⟩
    · rintro f ⟨a, b, ha, hb, hf⟩
      exact ⟨a, b, 0, ha, hb.le, le_rfl, by simpa using hb, fun u => by simp [hf]⟩
    · rintro ⟨a, b, _, _, hf⟩
      have h0 := hf 0
      have h1 := hf 1
      have h2 := hf 2
      norm_num at h0 h1 h2
      linarith
  · refine (Set.ssubset_iff_of_subset ?_).2 ⟨_, linear_mem_activating, ?_⟩
    · rintro f ⟨r, k₀, γ, kOff, hr, hk, hγ, hoff, hf⟩
      obtain ⟨a, b, c, ha, hb, hc, hd, h⟩ := thm1A_activating_examples_proved.2.2.1 r k₀ γ kOff hr hk hγ hoff
      exact ⟨a, b, c, ha, hb, hc, hd, fun u => (hf u).trans (h u u.2)⟩
    · rintro ⟨r, k₀, γ, kOff, hr, hk, hγ, hoff, hf⟩
      refine linear_not_bounded (C := r) fun u => ?_
      refine (hf u).le.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hγ.le u.2, mul_pos hr hoff]
  · refine (Set.ssubset_iff_of_subset ?_).2 ⟨_, linear_mem_activating, ?_⟩
    · rintro f ⟨r₀, r₁, K, h0, h1, hK, hf⟩
      exact ⟨r₀, r₁ * K, K, h0, by nlinarith, hK.le, by nlinarith, hf⟩
    · rintro ⟨r₀, r₁, K, h0, h1, hK, hf⟩
      refine linear_not_bounded (C := r₁) fun u => ?_
      have hu : 0 ≤ K * (u : ℝ) := mul_nonneg hK.le u.2
      refine (hf u).le.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  · refine (Set.ssubset_iff_of_subset Set.inter_subset_right).2 ⟨_, linear_mem_activating, ?_⟩
    rintro ⟨⟨S, N, G, uStar, k₀, γ, r, φ, hloop, h, hf⟩, -⟩
    refine linear_not_bounded (C := ∑ s, r s + ∑ ℓ, φ ℓ * ∑ ℓ', |k₀ ℓ'|) fun u => ?_
    obtain ⟨π, hπ, he⟩ := hf u
    exact he.le.trans (readout_le h hloop u.2 hπ)

end EnhancerChannels
