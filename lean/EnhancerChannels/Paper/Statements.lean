-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Thm1A
public import EnhancerChannels.Proofs.Thm1AExamples
public import EnhancerChannels.Proofs.Thm2PolIIFlux
public import EnhancerChannels.Proofs.Gauge
public import EnhancerChannels.Proofs.Calibration
public import EnhancerChannels.Proofs.MarkovChainTree
public import EnhancerChannels.Proofs.Uniqueness
public import EnhancerChannels.Proofs.Chain
public import EnhancerChannels.Proofs.Witness
public import EnhancerChannels.Proofs.OrdinalCrossRatio
public import EnhancerChannels.Proofs.RadonBound
public import EnhancerChannels.Proofs.RadonTables
public import EnhancerChannels.Proofs.Thm3BSignRank
public import EnhancerChannels.Proofs.TierCharacterizations
public import EnhancerChannels.Proofs.Equivalence
public import EnhancerChannels.Proofs.Quadruple

/-!
# Paper statements for "Mammalian Enhancers Use at Least Three Channels While Zero-Shot Borzoi
Collapses to One"

One declaration per formalized claim, named by the theorem, part or display of the paper.

The mathematical content of Theorems 1A, 1B, 2, 3A, 3B and 5, the tier characterizations of
Section 3, and the two printed Radon witness tables is stated here. Theorems 4A and 4B
(asymptotic and minimax statistics) and the data analyses (Sections 5–6, Appendix A) are not
formalized.

One cited result enters as a named hypothesis: `ForsterBound` (Forster's sign-rank bound,
[Forster2002]) in Theorem 3B. The Markov chain tree theorem that the proof of Theorem 1A cites
([KingAltman1956, Estrada2016]) is proved here (`markovChainTreeTheorem`), and Radon's theorem
[Radon1921] is Mathlib's `Convex.radon_partition`; neither is assumed.
-/

@[expose] public section

namespace EnhancerChannels

open Matrix MarkovGraph

/-! ## Theorem 1A -/

section Thm1A

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- **Proof of Theorem 1A**, Kirchhoff's matrix-tree theorem for Markov chains (the Markov chain
tree theorem, cited as [KingAltman1956, Estrada2016]): on every finite Markov graph, for
nonnegative rates with positive normaliser, every stationary distribution is `π_s = ρ_s / Z`.
Proved here; it is not assumed. -/
theorem markovChainTreeTheorem (G : MarkovGraph V A) : MarkovChainTreeTheorem G :=
  markovChainTreeTheorem_proved G

/-- **Theorem 1A(1)** (exact degree-`(1,1)` rational collapse and orientation trichotomy).
On a strongly connected finite Markov graph, let the enhancer strength `u ≥ 0` enter linearly
(`k_ℓ = k⁰_ℓ + γ_ℓ u`, `k⁰_ℓ, γ_ℓ ≥ 0`) on arcs leaving one state `u⋆`, and let every other arc
have a positive rate independent of `u`. For any nonnegative readout weights, there are
`a, b, c ≥ 0` such that for every `u ≥ 0`, `1 + c u > 0` and the output at every stationary
distribution equals `(a + b u)/(1 + c u)`; the map is strictly increasing on `u ≥ 0` if
`b - a c > 0`, strictly decreasing if `b - a c < 0`, and constant if `b - a c = 0`. -/
theorem thm1A_rational_collapse (G : MarkovGraph V A) (hconn : G.StronglyConnected)
    (uStar : V) (k₀ γ : A → ℝ)
    (hout : ∀ ℓ, G.src ℓ = uStar → 0 ≤ k₀ ℓ ∧ 0 ≤ γ ℓ)
    (hother : ∀ ℓ, G.src ℓ ≠ uStar → 0 < k₀ ℓ ∧ γ ℓ = 0)
    (r : V → ℝ) (φ : A → ℝ) (hr : ∀ s, 0 ≤ r s) (hφ : ∀ ℓ, 0 ≤ φ ℓ) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      (∀ u : ℝ, 0 ≤ u → 0 < 1 + c * u ∧
        ∀ π : V → ℝ, G.IsStationary (affineRate k₀ γ u) π →
          G.readout r φ (affineRate k₀ γ u) π = (a + b * u) / (1 + c * u)) ∧
      (0 < b - a * c → StrictMonoOn (fun u => (a + b * u) / (1 + c * u)) (Set.Ici 0)) ∧
      (b - a * c < 0 → StrictAntiOn (fun u => (a + b * u) / (1 + c * u)) (Set.Ici 0)) ∧
      (b - a * c = 0 → ∀ u : ℝ, 0 ≤ u → (a + b * u) / (1 + c * u) = a) :=
  thm1A_rational_collapse_proved G hconn (markovChainTreeTheorem_proved G) uStar k₀ γ hout hother r φ hr hφ

/-- **Theorem 1A(2)** (multi-state degree-`(m,m)` bound). If the enhancer modulates the arcs
leaving the `m` states of `U` (`k_ℓ = k⁰_ℓ + γ_ℓ u`, `k⁰_ℓ, γ_ℓ ≥ 0`) and every other arc has a
positive constant rate, then the output is `P(u)/Q(u)` for fixed polynomials `P, Q` with
nonnegative coefficients and degree at most `m`, at every `u ≥ 0` at which the modulated rates
are strictly positive (and there `Q(u) > 0`). -/
theorem thm1A_multistate_degree (G : MarkovGraph V A) (hconn : G.StronglyConnected)
    (U : Finset V) (k₀ γ : A → ℝ)
    (hout : ∀ ℓ, G.src ℓ ∈ U → 0 ≤ k₀ ℓ ∧ 0 ≤ γ ℓ)
    (hother : ∀ ℓ, G.src ℓ ∉ U → 0 < k₀ ℓ ∧ γ ℓ = 0)
    (r : V → ℝ) (φ : A → ℝ) (hr : ∀ s, 0 ≤ r s) (hφ : ∀ ℓ, 0 ≤ φ ℓ) :
    ∃ P Q : Polynomial ℝ, (∀ i, 0 ≤ P.coeff i) ∧ (∀ i, 0 ≤ Q.coeff i) ∧
      P.natDegree ≤ U.card ∧ Q.natDegree ≤ U.card ∧
      ∀ u : ℝ, 0 ≤ u → (∀ ℓ, G.src ℓ ∈ U → 0 < k₀ ℓ + γ ℓ * u) →
        0 < Q.eval u ∧ ∀ π : V → ℝ, G.IsStationary (affineRate k₀ γ u) π →
          G.readout r φ (affineRate k₀ γ u) π = P.eval u / Q.eval u :=
  thm1A_multistate_degree_proved G hconn (markovChainTreeTheorem_proved G) U k₀ γ hout hother r φ hr hφ

end Thm1A

/-- **Theorem 1A(1)**, repressing example: the two-state chain `A → B` at rate `1 + u`,
`B → A` at rate `1`, read out at state `A`, gives `Y = 1/(2 + u)` at its stationary
distribution (states `0 = A`, `1 = B`; arcs `0 : A → B`, `1 : B → A`). -/
theorem thm1A_repressing_example (u : ℝ) (hu : 0 ≤ u) (π : Fin 2 → ℝ)
    (hπ : (⟨![0, 1], ![1, 0]⟩ : MarkovGraph (Fin 2) (Fin 2)).IsStationary ![1 + u, 1] π) :
    π 0 = 1 / (2 + u) :=
  thm1A_repressing_example_proved u hu π hπ

/-- **Theorem 1A(1)**, examples of the activating subclass: coefficient sign checks for
multiplicative scaling (`a = c = 0`), additive basal-plus-enhancer scaling (`c = 0`) and
equilibrium Shea–Ackers single-site recruitment (`Y = (r₀ + r₁ K u)/(1 + K u)`, `r₁ > r₀ ≥ 0`),
and the two-state telegraph formula `Y = r k_on/(k_on + k_off)` (`k_on = k⁰ + γ u`) in activating
form. The word "strictly" (strict containment) is not covered. -/
theorem thm1A_activating_examples :
    (∀ b : ℝ, 0 < b → 0 < b - 0 * 0) ∧
    (∀ a b : ℝ, 0 < b → 0 < b - a * 0) ∧
    (∀ r k₀ γ kOff : ℝ, 0 < r → 0 ≤ k₀ → 0 < γ → 0 < kOff →
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < b - a * c ∧
        ∀ u : ℝ, 0 ≤ u → r * (k₀ + γ * u) / ((k₀ + γ * u) + kOff) = (a + b * u) / (1 + c * u)) ∧
    (∀ r₀ r₁ K : ℝ, 0 ≤ r₀ → r₀ < r₁ → 0 < K → 0 < r₁ * K - r₀ * K) :=
  thm1A_activating_examples_proved

/-! ## Theorem 1B -/

section Thm1B

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Theorem 1B** (observable iff characterization of the activating subclass). For a positive
`E × P` activity matrix (`E ≥ 4`, `P ≥ 2`) whose columns each take at least `4` distinct values,
statements (1)–(4) are equivalent. -/
theorem thm1B_equivalence (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (hcol : ∀ p, ColumnHasDistinct Y 4 p) :
    List.TFAE [ActivatingKARealization Y, PoleFreePGLRealization Y,
      HadamardRankThreeOriented Y, CrossRatioInvariant Y] :=
  thm1B_equivalence_proved Y hpos hE hP hcol

/-- **Theorem 1B(3)**, consequences: an oriented null map for `(p, q)` makes columns `p` and `q`
strictly comonotonic with matching tie classes, and oriented null maps satisfy the Čech
`1`-cocycle identity `g_pr = g_qr ∘ g_pq` in `PGL₂(ℝ)`. -/
theorem thm1B_three_consequences (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (hcol : ∀ p, ColumnHasDistinct Y 4 p) (g : κ → κ → Mobius)
    (hg : ∀ p q, IsOrientedNullMap Y p q (g p q)) :
    (∀ p q e₁ e₂, Y e₁ p < Y e₂ p ↔ Y e₁ q < Y e₂ q) ∧
    ∀ p q r, Mobius.ProjEq ((g q r).comp (g p q)) (g p r) :=
  thm1B_three_consequences_proved Y hpos hcol g hg

/-- **Theorem 1B**, identification: when (1)–(4) hold, the latent strengths are identified up
to `PGL₂⁺(ℝ)`: any two pole-free `PGL₂⁺` realizations `(u, g)`, `(u', g')` of `Y` are related by
`u' = φ ∘ u` for a map `φ` with `det φ > 0`, pole-free on the hull of `u`. -/
theorem thm1B_identification (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (hcol : ∀ p, ColumnHasDistinct Y 4 p)
    (u u' : ι → ℝ) (g g' : κ → Mobius)
    (hg : ∀ p, 0 < (g p).det ∧ (g p).PoleFreeOn (sampleHull u))
    (hg' : ∀ p, 0 < (g' p).det ∧ (g' p).PoleFreeOn (sampleHull u'))
    (hY : ∀ e p, Y e p = (g p).eval (u e)) (hY' : ∀ e p, Y e p = (g' p).eval (u' e)) :
    ∃ φ : Mobius, 0 < φ.det ∧ φ.PoleFreeOn (sampleHull u) ∧ ∀ e, u' e = φ.eval (u e) :=
  thm1B_identification_proved Y hpos hE hP hcol u u' g g' hg hg' hY hY'

/-- **Theorem 1B**, physical gauge family (`RP¹` pole relocation). Fix a reference promoter
`p₀` and oriented null maps `g p₀ p` (Theorem 1B(3)). Put `m₀ = min_e Y_{e p₀}`,
`v_e = Y_{e p₀} - m₀ ∈ [0, V_max]`. For `λ > 0` and `V* > V_max` such that no map `g p₀ p` has
a pole at `m₀ + v` for `v ∈ (V_max, V*]` (that is, `V* < V⁺_pole`), and for `s ≥ 0` below every
shifted pole and every negative shifted zero (that is, `s < s_max(λ, V*)`: for each `p` the map
`x ↦ g_{p₀p}(m₀ + V* x/(λ V* + x))` has neither a pole nor a zero on `[-s, 0]`), the strengths
`u_e = ψ_{λ,s,V*}(v_e) ≥ 0` give a realization (1) with strictly positive `a_p, b_p, c_p` and
`b_p - a_p c_p > 0`; taking `s = 0` gives `min_e u_e = 0`. -/
theorem thm1B_gauge (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (hcol : ∀ p, ColumnHasDistinct Y 4 p)
    (p₀ : κ) (g : κ → Mobius) (hg : ∀ p, IsOrientedNullMap Y p₀ p (g p))
    (m₀ Vmax : ℝ) (hm₀ : (∀ e, m₀ ≤ Y e p₀) ∧ ∃ e, Y e p₀ = m₀)
    (hVmax : (∀ e, Y e p₀ - m₀ ≤ Vmax) ∧ ∃ e, Y e p₀ - m₀ = Vmax)
    (lam s Vstar : ℝ) (hlam : 0 < lam) (hV : Vmax < Vstar)
    (hpole : ∀ p (v : ℝ), Vmax < v → v ≤ Vstar → (g p).γ * (m₀ + v) + (g p).δ ≠ 0)
    (hs : 0 ≤ s)
    (hsmax : ∀ p, ∀ x ∈ Set.Icc (-s) 0, lam * Vstar + x ≠ 0 ∧
      (g p).γ * (m₀ + Vstar * x / (lam * Vstar + x)) + (g p).δ ≠ 0 ∧
      (g p).eval (m₀ + Vstar * x / (lam * Vstar + x)) ≠ 0) :
    ∃ a b c : κ → ℝ,
      (∀ e, 0 ≤ gaugeMap lam s Vstar (Y e p₀ - m₀)) ∧
      (∀ p, 0 < a p ∧ 0 < b p ∧ 0 < c p ∧ 0 < b p - a p * c p) ∧
      (∀ e p, Y e p = (a p + b p * gaugeMap lam s Vstar (Y e p₀ - m₀)) /
        (1 + c p * gaugeMap lam s Vstar (Y e p₀ - m₀))) ∧
      (s = 0 → ∃ e, gaugeMap lam s Vstar (Y e p₀ - m₀) = 0) :=
  thm1B_gauge_proved Y hpos hE hP hcol p₀ g hg m₀ Vmax hm₀ hVmax lam s Vstar hlam hV hpole hs hsmax

end Thm1B

/-! ## Section 3: the tiers and Theorem 2 -/

section Tiers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Section 3**, Tier 1 is characterized by vanishing `2 × 2` minors (for positive `Y`). -/
theorem tier1_iff_minors (Y : Matrix ι κ ℝ) (hpos : IsPositive Y) [Nonempty ι] [Nonempty κ] :
    Y ∈ Tier1 ↔ ∀ e₁ e₂ p q, Y e₁ p * Y e₂ q = Y e₁ q * Y e₂ p :=
  tier1_iff_minors_proved Y hpos

/-- **Section 3**, Tier 2 is characterized by Theorem 1B: on `𝒴₄` with `P ≥ 2`, membership in
Tier 2 is equivalent to statement (1) of Theorem 1B. -/
theorem tier2_iff_thm1B (Y : Matrix ι κ ℝ) (hY : Y ∈ Y4)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) :
    Y ∈ Tier2 ↔ ActivatingKARealization Y :=
  tier2_iff_thm1B_proved Y hY hE hP

/-- **Section 3**, Tier 2B is characterized by strict comonotonicity with identical tie classes
(for positive `Y`). -/
theorem tier2B_iff_comonotone (Y : Matrix ι κ ℝ) (hpos : IsPositive Y) :
    Y ∈ Tier2B ↔ StrictlyComonotone Y :=
  tier2B_iff_comonotone_proved Y hpos

/-- **Section 3**, weakly non-decreasing `f_p` relax Tier 2B to the absence of strict `2 × 2`
reversals: `(Y_{e₁p} - Y_{e₂p})(Y_{e₁q} - Y_{e₂q}) ≥ 0` (for positive `Y`). -/
theorem tier2BWeak_iff_no_reversal (Y : Matrix ι κ ℝ) (hpos : IsPositive Y) :
    Y ∈ Tier2BWeak ↔ ∀ e₁ e₂ p q, 0 ≤ (Y e₁ p - Y e₂ p) * (Y e₁ q - Y e₂ q) :=
  tier2BWeak_iff_no_reversal_proved Y hpos

/-- **Section 3**, Tier 3: a strict `2 × 2` rank reversal falsifies every activating
one-dimensional model in Tier 2B and every weakly non-decreasing one. -/
theorem tier3_reversal_excludes (Y : Matrix ι κ ℝ) (h : HasStrictReversal Y) :
    Y ∉ Tier2B ∧ Y ∉ Tier2BWeak :=
  tier3_reversal_excludes_proved Y h

/-- **Theorem 2** (strict four-tier inclusion chain): on `𝒴₄` with `E, P ≥ 4`,
`𝒯₁ ⊊ 𝒯₂ ⊊ 𝒯_{2B} ⊊ 𝒴₄`. -/
theorem thm2_strict_chain (hE : 4 ≤ Fintype.card ι) (hP : 4 ≤ Fintype.card κ) :
    Tier1 ∩ Y4 ⊂ (Tier2 ∩ Y4 : Set (Matrix ι κ ℝ)) ∧
    Tier2 ∩ Y4 ⊂ (Tier2B ∩ Y4 : Set (Matrix ι κ ℝ)) ∧
    Tier2B ∩ Y4 ⊂ (Y4 : Set (Matrix ι κ ℝ)) :=
  thm2_strict_chain_proved hE hP

/-- **Theorem 2**, the King–Altman steady-state flux of the three-state Pol II cycle
(`S₀ → S₁` at `k_on`, `S₁ → S₂` at `k_rel`, `S₂ → S₀` at `k_term`, `S₁ → S₀` at `k_off`): at any
stationary distribution, `k_term π₂ = k_term k_on k_rel / (k_term (k_off + k_rel) +
k_on (k_term + k_rel))`. -/
theorem thm2_polII_flux (kOn kRel kTerm kOff : ℝ) (hOn : 0 < kOn) (hRel : 0 < kRel)
    (hTerm : 0 < kTerm) (hOff : 0 ≤ kOff) (π : Fin 3 → ℝ)
    (hπ : (⟨![0, 1, 2, 1], ![1, 2, 0, 0]⟩ : MarkovGraph (Fin 3) (Fin 4)).IsStationary
      ![kOn, kRel, kTerm, kOff] π) :
    kTerm * π 2 = kTerm * kOn * kRel / (kTerm * (kOff + kRel) + kOn * (kTerm + kRel)) :=
  thm2_polII_flux_proved kOn kRel kTerm kOff hOn hRel hTerm hOff π hπ

/-- **Theorem 2** (canonical three-state Pol II witness). Let every promoter run the Pol II cycle
with admissible rates, and let `p` be recruitment-only (`β₁ = 0`) and `q` dual-step
(`β₁ > 0`, `k_off > 0`) with the two non-cancellation conditions. Then for any `E ≥ 4` distinct
strengths `u_e > 0`, the matrix `Y e p' = flux_{p'}(u_e)` lies in Tier 2B, has
`rank M_pq = 4`, and is not in Tier 2. -/
theorem thm2_polII_witness (hE : 4 ≤ Fintype.card ι) (u : ι → ℝ) (hu : Function.Injective u)
    (hupos : ∀ e, 0 < u e) (P : κ → PolIIParams) (hadm : ∀ p, (P p).Admissible) (p q : κ)
    (hp : (P p).β₁ = 0) (hq : 0 < (P q).β₁) (hqoff : 0 < (P q).kOff)
    (hnc₁ : (P q).kOff + (P q).kRel (-(P q).α₀ / (P q).α₁) ≠ 0)
    (hnc₂ : (P q).kOff + (P q).kOn (-(P q).β₀ / (P q).β₁) ≠ 0) :
    (fun e p' => (P p').flux (u e)) ∈ (Tier2B : Set (Matrix ι κ ℝ)) ∧
    (hadamardLift (fun e p' => (P p').flux (u e)) p q).rank = 4 ∧
    (fun e p' => (P p').flux (u e)) ∉ (Tier2 : Set (Matrix ι κ ℝ)) :=
  thm2_polII_witness_proved hE u hu hupos P hadm p q hp hq hqoff hnc₁ hnc₂

end Tiers

/-- **Remark 3.1** (activating swaps versus signed cofactor dimension): a single-channel model
with a repressing (negative-weight) promoter already produces a strict `2 × 2` reversal, so a
single swap does not certify `r* ≥ 2` once repression is allowed. -/
theorem rem_swaps_vs_signed :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℝ, HasStrictReversal Y ∧ IsModelA 1 Y :=
  rem_swaps_vs_signed_proved

/-! ## Section 4: Theorems 3A and 3B -/

section Radon

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- **Theorem 3A** (Quasilinear Radon-Bipartition cofactor-dimension lower bound). If `d ≥ 2` and
every non-trivial bipartition of a set `E₀` of `d + 1` enhancers is strictly separated by some
promoter, then no quasilinear `r`-cofactor model with `r ≤ d - 1` realizes `Y`. -/
theorem thm3A_radon_bound (Y : Matrix ι κ ℝ) (d : ℕ) (hd : 2 ≤ d) (E₀ : Finset ι)
    (hcard : E₀.card = d + 1) (hW : RadonWitness Y E₀) :
    ∀ r : ℕ, r ≤ d - 1 → ¬ IsQuasilinear r Y :=
  thm3A_radon_bound_proved Y d hd E₀ hcard hW

/-- **Section 4**, Model A lies in the quasilinear class. -/
theorem modelA_quasilinear (r : ℕ) (Y : Matrix ι κ ℝ) (h : IsModelA r Y) :
    IsQuasilinear r Y :=
  modelA_quasilinear_proved r Y h

/-- **Section 4**, Model B lies in the quasilinear class. -/
theorem modelB_quasilinear (r : ℕ) (Y : Matrix ι κ ℝ) (h : IsModelB r Y) :
    IsQuasilinear r Y :=
  modelB_quasilinear_proved r Y h

/-- **Theorem 3B**, first part: for any thresholds `t` and any submatrix avoiding them, the
sign matrix `S(t)` has sign-rank at most `r + 1` under Model A and under Model B. -/
theorem thm3B_signRank_le {m n : Type*} [Fintype m] [Fintype n] (r : ℕ) (Y : Matrix ι κ ℝ)
    (t : κ → ℝ) (row : m → ι) (col : n → κ) (havoid : ∀ i j, Y (row i) (col j) ≠ t (col j))
    (hmodel : IsModelA r Y ∨ IsModelB r Y) :
    signRank (signMatrix Y t row col) ≤ r + 1 :=
  thm3B_signRank_le_proved r Y t row col havoid hmodel

/-- **Theorem 3B**, Forster bound: with Forster's theorem `hF` for the sign matrix `S(t)`, any
Model A or Model B realization with `r` cofactors has `r ≥ ⌈√(mn)/‖S(t)‖_op⌉ - 1` (Models A and B
only; the statistical certification sentence is not formalized). -/
theorem thm3B_forster {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (r : ℕ)
    (Y : Matrix ι κ ℝ) (t : κ → ℝ) (row : m → ι) (col : n → κ)
    (havoid : ∀ i j, Y (row i) (col j) ≠ t (col j))
    (hF : ForsterBound (signMatrix Y t row col)) (hmodel : IsModelA r Y ∨ IsModelB r Y) :
    ⌈Real.sqrt (Fintype.card m * Fintype.card n) / specNorm (signMatrix Y t row col)⌉ - 1
      ≤ (r : ℤ) :=
  thm3B_forster_proved r Y t row col havoid hF hmodel

end Radon

/-! ## Theorem 5 -/

section Thm5

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- **Theorem 5(1)**: strict `2 × 2` rank reversals and Radon-bipartition witnesses are unchanged
under arbitrary strictly increasing calibration links `h_p`. -/
theorem thm5_ordinal_invariance (Y : Matrix ι κ ℝ) (h : κ → ℝ → ℝ) (hh : ∀ p, StrictMono (h p)) :
    (HasStrictReversal (fun e p => h p (Y e p)) ↔ HasStrictReversal Y) ∧
    (∀ A B p, SeparatesCut (fun e p => h p (Y e p)) A B p ↔ SeparatesCut Y A B p) ∧
    (∀ E₀, RadonWitness (fun e p => h p (Y e p)) E₀ ↔ RadonWitness Y E₀) :=
  thm5_ordinal_invariance_proved Y h hh

/-- **Theorem 5(1)**, for each fixed quadruple: `(e₁, e₂, p, q)` is a strict `2 × 2` reversal of the
calibrated matrix iff it is one of `Y`. -/
theorem thm5_reversal_quadruple (Y : Matrix ι κ ℝ) (h : κ → ℝ → ℝ) (hh : ∀ p, StrictMono (h p))
    (e₁ e₂ : ι) (p q : κ) :
    (h p (Y e₂ p) < h p (Y e₁ p) ∧ h q (Y e₁ q) < h q (Y e₂ q)) ↔
      (Y e₂ p < Y e₁ p ∧ Y e₁ q < Y e₂ q) :=
  thm5_reversal_quadruple_proved Y h hh e₁ e₂ p q

/-- **Theorem 5(2)**, cross-ratios: a Möbius map with nonzero determinant, pole-free at four
distinct values, preserves their cross-ratio. -/
theorem thm5_crossRatio_invariance (h : Mobius) (hdet : h.det ≠ 0) (y₁ y₂ y₃ y₄ : ℝ)
    (hd : [y₁, y₂, y₃, y₄].Nodup) (hpole : ∀ y ∈ [y₁, y₂, y₃, y₄], h.γ * y + h.δ ≠ 0) :
    crossRatio (h.eval y₁) (h.eval y₂) (h.eval y₃) (h.eval y₄) = crossRatio y₁ y₂ y₃ y₄ :=
  thm5_crossRatio_invariance_proved h hdet y₁ y₂ y₃ y₄ hd hpole

/-- **Theorem 5(2)**: when every calibration link `h_p ∈ PGL₂⁺(ℝ)` is pole-free on its column
range (and the calibrated matrix is positive), Tier-2 membership and Hadamard rank `3` are
invariant (on `𝒴₄` with `E ≥ 4`, `P ≥ 2`), and an oriented null map `g_pq` of Theorem 1B(3)
transforms covariantly to `h_q ∘ g_pq ∘ h_p⁻¹`. -/
theorem thm5_projective_invariance (Y : Matrix ι κ ℝ) (hY : Y ∈ Y4)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (h : κ → Mobius)
    (hdet : ∀ p, 0 < (h p).det) (hpole : ∀ p, (h p).PoleFreeOn (sampleHull fun e => Y e p))
    (hpos' : IsPositive (fun e p => (h p).eval (Y e p))) :
    ((fun e p => (h p).eval (Y e p)) ∈ (Tier2 : Set (Matrix ι κ ℝ)) ↔ Y ∈ Tier2) ∧
    (∀ p q, (hadamardLift (fun e p => (h p).eval (Y e p)) p q).rank = 3 ↔
      (hadamardLift Y p q).rank = 3) ∧
    (∀ p q g, IsOrientedNullMap Y p q g →
      IsOrientedNullMap (fun e p => (h p).eval (Y e p)) p q ((h q).comp (g.comp (h p).inv))) :=
  thm5_projective_invariance_proved Y hY hE hP h hdet hpole hpos'

end Thm5

/-! ## Sections 5.2–5.3: the printed Radon witness tables -/

/-- **Section 5.2, Table 3**: the printed human K562 `3 × 3` point values separate all three
bipartitions of `{E0, E1, E2}`, so the activity matrix `exp(L)` admits no quasilinear model with
`r ≤ 1` (by Theorem 3A with `d = 2`). -/
theorem table3_human_radon :
    RadonWitness (fun e p => Real.exp (humanLogTable e p)) Finset.univ ∧
    ∀ r : ℕ, r ≤ 1 → ¬ IsQuasilinear r (fun e p => Real.exp (humanLogTable e p)) :=
  table3_human_radon_proved

/-- **Section 5.3, Table 4**: the printed native mouse *Tfcp2l1* `4 × 6` point values separate
all seven bipartitions of `{E017, E086, E170, E263}`, so the activity matrix `exp(L)` admits no
quasilinear model (in particular no Model A or B) with `r ≤ 2` (by Theorem 3A with `d = 3`). -/
theorem table4_mouse_radon :
    RadonWitness (fun e p => Real.exp (mouseLogTable e p)) Finset.univ ∧
    ∀ r : ℕ, r ≤ 2 → ¬ IsQuasilinear r (fun e p => Real.exp (mouseLogTable e p)) :=
  table4_mouse_radon_proved

end EnhancerChannels
