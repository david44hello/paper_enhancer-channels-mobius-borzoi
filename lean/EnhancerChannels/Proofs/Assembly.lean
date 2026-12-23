-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Calibration
public import EnhancerChannels.Proofs.CofactorDim
public import EnhancerChannels.Proofs.OrdinalCrossRatio
public import EnhancerChannels.Proofs.ProfileSymmetry
public import EnhancerChannels.Proofs.Quadruple
public import EnhancerChannels.Proofs.RadonTables
public import EnhancerChannels.Proofs.Stationary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The parts of Theorems 1A, 2 and 3A and of the two tables, joined to the compared statements -/

@[expose] public section

namespace EnhancerChannels

open Matrix MarkovGraph

section Collapse
variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

theorem thm1A_single_state_proved (G : MarkovGraph V A) (uStar : V) (k₀ γ : A → ℝ) (r : V → ℝ) (φ : A → ℝ)
    (h : IsSingleStateInput G uStar k₀ γ r φ) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      (∀ u : ℝ, 0 ≤ u → 0 < 1 + c * u ∧ (∃! π, G.IsStationary (affineRate k₀ γ u) π) ∧
        ∀ π, G.IsStationary (affineRate k₀ γ u) π →
          G.readout r φ (affineRate k₀ γ u) π = (a + b * u) / (1 + c * u)) ∧
      (0 < b - a * c → StrictMonoOn (fun u => (a + b * u) / (1 + c * u)) (Set.Ici 0)) ∧
      (b - a * c < 0 → StrictAntiOn (fun u => (a + b * u) / (1 + c * u)) (Set.Ici 0)) ∧
      (b - a * c = 0 → ∀ u : ℝ, 0 ≤ u → (a + b * u) / (1 + c * u) = a) := by
  obtain ⟨a, b, c, ha, hb, hc, hval, htri⟩ := thm1A_rational_collapse_proved G h.connected
    (markovChainTreeTheorem_proved G) uStar k₀ γ h.input h.other r φ h.readout_nonneg.1 h.readout_nonneg.2
  exact ⟨a, b, c, ha, hb, hc, fun u hu => ⟨(hval u hu).1, thm1A_stationary_proved G uStar k₀ γ r φ h u hu, (hval u hu).2⟩,
    htri⟩

theorem thm1A_multistate_proved (G : MarkovGraph V A) (hconn : G.StronglyConnected) (hV : Nonempty V) (U : Finset V)
    (k₀ γ : A → ℝ) (hin : ∀ ℓ, G.src ℓ ∈ U → 0 ≤ k₀ ℓ ∧ 0 ≤ γ ℓ) (hother : ∀ ℓ, G.src ℓ ∉ U → 0 < k₀ ℓ ∧ γ ℓ = 0)
    (r : V → ℝ) (φ : A → ℝ) (hr : ∀ s, 0 ≤ r s) (hφ : ∀ ℓ, 0 ≤ φ ℓ) :
    ∃ P Q : Polynomial ℝ, (∀ i, 0 ≤ P.coeff i) ∧ (∀ i, 0 ≤ Q.coeff i) ∧ P.natDegree ≤ U.card ∧ Q.natDegree ≤ U.card ∧
      ∀ u : ℝ, 0 ≤ u → (∀ ℓ, G.src ℓ ∈ U → 0 < k₀ ℓ + γ ℓ * u) →
        0 < Q.eval u ∧ (∃! π, G.IsStationary (affineRate k₀ γ u) π) ∧
        ∀ π, G.IsStationary (affineRate k₀ γ u) π → G.readout r φ (affineRate k₀ γ u) π = P.eval u / Q.eval u := by
  obtain ⟨P, Q, hP, hQ, hPd, hQd, hval⟩ := thm1A_multistate_degree_proved G hconn (markovChainTreeTheorem_proved G) U k₀ γ
    hin hother r φ hr hφ
  refine ⟨P, Q, hP, hQ, hPd, hQd, fun u hu hpos =>
    ⟨(hval u hu hpos).1, thm1A_stationary_pos_proved G hconn hV _ fun ℓ => ?_, (hval u hu hpos).2⟩⟩
  by_cases hs : G.src ℓ ∈ U
  · exact hpos ℓ hs
  · rw [affineRate, (hother ℓ hs).2, zero_mul, add_zero]
    exact (hother ℓ hs).1
end Collapse

/-- One step along an arc. -/
theorem reach_arc {V A : Type*} (G : MarkovGraph V A) (ℓ : A) :
    Relation.ReflTransGen (fun x y => ∃ ℓ, G.src ℓ = x ∧ G.tgt ℓ = y) (G.src ℓ) (G.tgt ℓ) :=
  .single ⟨ℓ, rfl, rfl⟩

theorem thm1A_repressing_proved (u : ℝ) (hu : 0 ≤ u) :
    (∃! π, (⟨![0, 1], ![1, 0]⟩ : MarkovGraph (Fin 2) (Fin 2)).IsStationary ![1 + u, 1] π) ∧
    ∀ π, (⟨![0, 1], ![1, 0]⟩ : MarkovGraph (Fin 2) (Fin 2)).IsStationary ![1 + u, 1] π → π 0 = 1 / (2 + u) := by
  refine ⟨thm1A_stationary_pos_proved _ (fun v w => ?_) ⟨0⟩ _ fun ℓ => ?_, thm1A_repressing_example_proved u hu⟩
  · have h01 := reach_arc (⟨![0, 1], ![1, 0]⟩ : MarkovGraph (Fin 2) (Fin 2)) 0
    have h10 := reach_arc (⟨![0, 1], ![1, 0]⟩ : MarkovGraph (Fin 2) (Fin 2)) 1
    fin_cases v <;> fin_cases w
    · exact .refl
    · exact h01
    · exact h10
    · exact .refl
  · fin_cases ℓ
    · change 0 < 1 + u
      linarith
    · exact one_pos

section Cofactor
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem thm3A_joined_proved [DecidableEq ι] (Y : Matrix ι κ ℝ) :
    IsQuasilinear (cofactorDim Y) Y ∧ (∀ r, IsQuasilinear r Y → cofactorDim Y ≤ r) ∧
    ∀ (d : ℕ) (E₀ : Finset ι), 2 ≤ d → E₀.card = d + 1 → RadonWitness Y E₀ → d ≤ cofactorDim Y :=
  ⟨isQuasilinear_cofactorDim Y, fun _ hr => Nat.sInf_le hr, fun d E₀ hd hcard hW => thm3A_cofactorDim_proved Y d hd E₀ hcard hW⟩

theorem models_quasilinear_proved (r : ℕ) (Y : Matrix ι κ ℝ) (h : IsModelA r Y ∨ IsModelB r Y) : IsQuasilinear r Y := by
  classical
  exact h.elim (modelA_quasilinear_proved r Y) (modelB_quasilinear_proved r Y)
end Cofactor

theorem thm5_ordinal_joined_proved {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (Y : Matrix ι κ ℝ) (h : κ → ℝ → ℝ)
    (hh : ∀ p, StrictMonoOn (h p) (Set.range fun e => Y e p)) :
    (∀ e₁ e₂ p q, (h p (Y e₂ p) < h p (Y e₁ p) ∧ h q (Y e₁ q) < h q (Y e₂ q)) ↔ (Y e₂ p < Y e₁ p ∧ Y e₁ q < Y e₂ q)) ∧
    (HasStrictReversal (fun e p => h p (Y e p)) ↔ HasStrictReversal Y) ∧
    (∀ A B p, SeparatesCut (fun e p => h p (Y e p)) A B p ↔ SeparatesCut Y A B p) ∧
    ∀ E₀, RadonWitness (fun e p => h p (Y e p)) E₀ ↔ RadonWitness Y E₀ :=
  ⟨thm5_reversal_quadruple_proved Y h hh, thm5_ordinal_invariance_proved Y h hh⟩

theorem thm5_projective_proved {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (hY : Y ∈ Y4)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (h : κ → Mobius) (hdet : ∀ p, 0 < (h p).det)
    (hpole : ∀ p, (h p).PoleFreeOn (sampleHull fun e => Y e p)) (hpos' : IsPositive (fun e p => (h p).eval (Y e p))) :
    ((fun e p => (h p).eval (Y e p)) ∈ (Tier2 : Set (Matrix ι κ ℝ)) ↔ Y ∈ Tier2) ∧
    (∀ p q, (hadamardLift (fun e p => (h p).eval (Y e p)) p q).rank = 3 ↔ (hadamardLift Y p q).rank = 3) ∧
    ∀ p q g, IsOrientedNullMap Y p q g →
      IsOrientedNullMap (fun e p => (h p).eval (Y e p)) p q ((h q).comp (g.comp (h p).inv)) := by
  classical
  exact thm5_projective_invariance_proved Y hY hE hP h hdet hpole hpos'

theorem table3_proved : RadonWitness (fun e p => Real.exp (humanLogTable e p)) Finset.univ ∧
    2 ≤ cofactorDim (fun e p => Real.exp (humanLogTable e p)) :=
  ⟨table3_human_radon_proved.1, table3_cofactorDim_proved⟩

theorem table4_proved : RadonWitness (fun e p => Real.exp (mouseLogTable e p)) Finset.univ ∧
    3 ≤ cofactorDim (fun e p => Real.exp (mouseLogTable e p)) :=
  ⟨table4_mouse_radon_proved.1, table4_cofactorDim_proved⟩

end EnhancerChannels
