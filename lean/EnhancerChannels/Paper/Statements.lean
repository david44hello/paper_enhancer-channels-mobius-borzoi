-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Assembly
public import EnhancerChannels.Proofs.Calibration
public import EnhancerChannels.Proofs.Chain
public import EnhancerChannels.Proofs.CofactorDim
public import EnhancerChannels.Proofs.Covariance
public import EnhancerChannels.Proofs.Equivalence
public import EnhancerChannels.Proofs.GaugeFamily
public import EnhancerChannels.Proofs.OrdinalCrossRatio
public import EnhancerChannels.Proofs.ProfileLimit
public import EnhancerChannels.Proofs.ProfileSymmetry
public import EnhancerChannels.Proofs.RadonRate
public import EnhancerChannels.Proofs.Stationary
public import EnhancerChannels.Proofs.SwapSearch
public import EnhancerChannels.Proofs.Thm2PolIIFlux
public import EnhancerChannels.Proofs.Uniqueness
public import EnhancerChannels.Proofs.WitnessGeneral

/-!
# The compared statements

The eight theorems of *Mammalian Enhancers Use at Least Three Channels While Zero-Shot Borzoi Collapses to One* by
Dave Goel (1A, 1B, 2, 3A, 3B, 4A, 4B and 5), and what Theorem 3A says about the printed values of Tables 3 and 4.

No statement takes a result of another author as a hypothesis. Forster's theorem, which `thm3B_spectral_bound` needs, is
proved in the library with files from cslib-frontier (`EnhancerChannels/External/`).
-/

@[expose] public section

namespace EnhancerChannels

open Matrix MarkovGraph MeasureTheory ProbabilityTheory Filter Topology

-- BEGIN STATEMENTS
/-! ## Theorem 1A -/

/-- **Theorem 1A(1)**, the rational collapse and the trichotomy. The enhancer strength `u ≥ 0` enters linearly on arcs out of
one state `uStar` of a finite strongly connected Markov graph. The rates out of the other states are positive constants, and the
output weights are nonnegative. There are `a, b, c ≥ 0`, independent of `u`, such that for
every `u ≥ 0` the stationary distribution exists and is unique, `1 + c u > 0`, and the output is `(a + b u)/(1 + c u)`. This
function of `u` is strictly increasing if `b - a c > 0`, strictly decreasing if `b - a c < 0`, and constant if
`b - a c = 0`. -/
theorem thm1A_single_state {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (G : MarkovGraph V A)
    (uStar : V) (k₀ γ : A → ℝ) (r : V → ℝ) (φ : A → ℝ) (h : IsSingleStateInput G uStar k₀ γ r φ) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      (∀ u : ℝ, 0 ≤ u → 0 < 1 + c * u ∧ (∃! π, G.IsStationary (affineRate k₀ γ u) π) ∧
        ∀ π, G.IsStationary (affineRate k₀ γ u) π →
          G.readout r φ (affineRate k₀ γ u) π = (a + b * u) / (1 + c * u)) ∧
      (0 < b - a * c → StrictMonoOn (fun u => (a + b * u) / (1 + c * u)) (Set.Ici 0)) ∧
      (b - a * c < 0 → StrictAntiOn (fun u => (a + b * u) / (1 + c * u)) (Set.Ici 0)) ∧
      (b - a * c = 0 → ∀ u : ℝ, 0 ≤ u → (a + b * u) / (1 + c * u) = a) :=
  thm1A_single_state_proved G uStar k₀ γ r φ h

/-- **Theorem 1A(1)**, the repressing example: the two-state cycle with rate `1 + u` from state `0` to state `1` and rate `1`
back has for `u ≥ 0` one stationary distribution, and the occupancy of state `0` is `1/(2 + u)`. -/
theorem thm1A_repressing_example (u : ℝ) (hu : 0 ≤ u) :
    (∃! π, (⟨![0, 1], ![1, 0]⟩ : MarkovGraph (Fin 2) (Fin 2)).IsStationary ![1 + u, 1] π) ∧
    ∀ π, (⟨![0, 1], ![1, 0]⟩ : MarkovGraph (Fin 2) (Fin 2)).IsStationary ![1 + u, 1] π → π 0 = 1 / (2 + u) :=
  thm1A_repressing_proved u hu

/-- **Theorem 1A(1)**, the activating subclass strictly contains multiplicative scaling, additive scaling, two-state telegraph
bursting, Shea–Ackers recruitment at a single site, and the activating responses of driven cycles whose arcs join different
states. All of these are sets of functions of `u ≥ 0`. -/
theorem thm1A_activating_subclass :
    multiplicativeResponses ⊂ activatingResponses ∧ additiveResponses ⊂ activatingResponses ∧
    telegraphResponses ⊂ activatingResponses ∧ sheaAckersResponses ⊂ activatingResponses ∧
    cycleResponses ∩ activatingResponses ⊂ activatingResponses :=
  thm1A_activating_subclass_proved

/-- **Theorem 1A(2)**, input at the states of a set `U` of a finite strongly connected graph with at least one state, positive
constant rates out of the other states and nonnegative output weights: the output is `P(u)/Q(u)` for polynomials with nonnegative
coefficients and degree at most the number of states in `U`. This holds at every `u ≥ 0` at which the rates out of `U` are
positive, and there the stationary distribution exists and is unique. -/
theorem thm1A_multistate {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (G : MarkovGraph V A)
    (hconn : G.StronglyConnected) (hV : Nonempty V) (U : Finset V) (k₀ γ : A → ℝ)
    (hin : ∀ ℓ, G.src ℓ ∈ U → 0 ≤ k₀ ℓ ∧ 0 ≤ γ ℓ) (hother : ∀ ℓ, G.src ℓ ∉ U → 0 < k₀ ℓ ∧ γ ℓ = 0)
    (r : V → ℝ) (φ : A → ℝ) (hr : ∀ s, 0 ≤ r s) (hφ : ∀ ℓ, 0 ≤ φ ℓ) :
    ∃ P Q : Polynomial ℝ, (∀ i, 0 ≤ P.coeff i) ∧ (∀ i, 0 ≤ Q.coeff i) ∧ P.natDegree ≤ U.card ∧ Q.natDegree ≤ U.card ∧
      ∀ u : ℝ, 0 ≤ u → (∀ ℓ, G.src ℓ ∈ U → 0 < k₀ ℓ + γ ℓ * u) →
        0 < Q.eval u ∧ (∃! π, G.IsStationary (affineRate k₀ γ u) π) ∧
        ∀ π, G.IsStationary (affineRate k₀ γ u) π → G.readout r φ (affineRate k₀ γ u) π = P.eval u / Q.eval u :=
  thm1A_multistate_proved G hconn hV U k₀ γ hin hother r φ hr hφ

/-! ## Theorem 1B -/

/-- **Theorem 1B**: for a positive table with at least four enhancers and two promoters, whose columns take at least four
distinct values each, the statements (1) to (4) are equivalent. -/
theorem thm1B_equivalence {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (hcol : ∀ p, ColumnHasDistinct Y 4 p) :
    List.TFAE [ActivatingKARealization Y, PoleFreePGLRealization Y, HadamardRankThreeOriented Y, CrossRatioInvariant Y] :=
  thm1B_equivalence_proved Y hpos hE hP hcol

/-- **Theorem 1B(3)**, consequences, for a positive table with at least four distinct values in each column: with oriented null
maps `g p q` for all pairs, all columns have the same strict order and
the same ties, and `g p r = g q r ∘ g p q` in `PGL₂(ℝ)`. -/
theorem thm1B_cocycle {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (hcol : ∀ p, ColumnHasDistinct Y 4 p) (g : κ → κ → Mobius) (hg : ∀ p q, IsOrientedNullMap Y p q (g p q)) :
    (∀ p q e₁ e₂, Y e₁ p < Y e₂ p ↔ Y e₁ q < Y e₂ q) ∧ ∀ p q r, Mobius.ProjEq ((g q r).comp (g p q)) (g p r) :=
  thm1B_three_consequences_proved Y hpos hcol g hg

/-- **Theorem 1B**, identification, for tables as in `thm1B_equivalence`: the strengths of two realizations as in (2) differ by one map in `PGL₂⁺(ℝ)` without a pole
on the interval of the strengths. -/
theorem thm1B_identification {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (hcol : ∀ p, ColumnHasDistinct Y 4 p) (u u' : ι → ℝ)
    (g g' : κ → Mobius) (hg : ∀ p, 0 < (g p).det ∧ (g p).PoleFreeOn (sampleHull u))
    (hg' : ∀ p, 0 < (g' p).det ∧ (g' p).PoleFreeOn (sampleHull u')) (hY : ∀ e p, Y e p = (g p).eval (u e))
    (hY' : ∀ e p, Y e p = (g' p).eval (u' e)) :
    ∃ φ : Mobius, 0 < φ.det ∧ φ.PoleFreeOn (sampleHull u) ∧ ∀ e, u' e = φ.eval (u e) :=
  thm1B_identification_proved Y hpos hE hP hcol u u' g g' hg hg' hY hY'

/-- **Theorem 1B**, the physical gauge family, for tables as in `thm1B_equivalence` with oriented null maps from one reference
promoter, `λ > 0`, and the printed bounds `V* ∈ (V_max, V⁺_pole)` and `0 ≤ s < s_max(λ, V*)`. The
interval for `V*` is not empty and `s_max > 0`. Every point `(λ, s, V*)` of the region gives strengths
`u_e = ψ_{λ,s,V*}(v_e)` with smallest value `s` and a realization with `a_p, b_p, c_p > 0` and `b_p > a_p c_p`. Different
parameters give different strengths. -/
theorem thm1B_gauge_family {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (hcol : ∀ p, ColumnHasDistinct Y 4 p) (p₀ : κ) (g : κ → Mobius)
    (hg : ∀ p, IsOrientedNullMap Y p₀ p (g p)) (m₀ Vmax : ℝ) (hm₀ : IsLeast (Set.range fun e => Y e p₀) m₀)
    (hVmax : IsGreatest (Set.range fun e => Y e p₀ - m₀) Vmax) :
    ((Vmax : EReal) < polePlus g m₀ Vmax) ∧
    (∀ lam Vstar : ℝ, 0 < lam → Vmax < Vstar → (Vstar : EReal) < polePlus g m₀ Vmax →
      0 < sMax g m₀ lam Vstar ∧
      ∀ s, 0 ≤ s → s < sMax g m₀ lam Vstar →
        IsLeast (Set.range fun e => gaugeMap lam s Vstar (Y e p₀ - m₀)) s ∧
        ∃ a b c : κ → ℝ, (∀ p, 0 < a p ∧ 0 < b p ∧ 0 < c p ∧ 0 < b p - a p * c p) ∧
          ∀ e p, Y e p = (a p + b p * gaugeMap lam s Vstar (Y e p₀ - m₀)) /
            (1 + c p * gaugeMap lam s Vstar (Y e p₀ - m₀))) ∧
    ∀ lam s Vstar lam' s' Vstar' : ℝ, 0 < lam → Vmax < Vstar → 0 < lam' → Vmax < Vstar' →
      (∀ e, gaugeMap lam s Vstar (Y e p₀ - m₀) = gaugeMap lam' s' Vstar' (Y e p₀ - m₀)) →
      lam = lam' ∧ s = s' ∧ Vstar = Vstar' :=
  thm1B_gauge_family_proved Y hpos hE hP hcol p₀ g hg m₀ Vmax hm₀ hVmax

/-! ## Theorem 2 -/

/-- **Theorem 2**, the strict chain `𝒯₁ ⊊ 𝒯₂ ⊊ 𝒯₂B ⊊ 𝒴₄`, for every size `E, P ≥ 4`. -/
theorem thm2_strict_chain {ι κ : Type*} [Fintype ι] [Fintype κ] (hE : 4 ≤ Fintype.card ι) (hP : 4 ≤ Fintype.card κ) :
    Tier1 ∩ Y4 ⊂ (Tier2 ∩ Y4 : Set (Matrix ι κ ℝ)) ∧ Tier2 ∩ Y4 ⊂ (Tier2B ∩ Y4 : Set (Matrix ι κ ℝ)) ∧
    Tier2B ∩ Y4 ⊂ (Y4 : Set (Matrix ι κ ℝ)) :=
  thm2_strict_chain_proved hE hP

/-- **Theorem 2**, the flux of the three-state Pol II cycle `S₀ → S₁ → S₂ → S₀` with unbinding `S₁ → S₀`, for nonnegative rates
with `k_term > 0`: if `k_on > 0` or `k_off + k_rel > 0`, there is one stationary distribution, and the flux `k_term π₂` has the
printed value. In the remaining case `k_on = k_off = k_rel = 0` the printed denominator is zero. -/
theorem thm2_polII_flux (kOn kRel kTerm kOff : ℝ) (hOn : 0 ≤ kOn) (hRel : 0 ≤ kRel) (hTerm : 0 < kTerm) (hOff : 0 ≤ kOff)
    (hlive : 0 < kOn ∨ 0 < kOff + kRel) :
    (∃! π, (⟨![0, 1, 2, 1], ![1, 2, 0, 0]⟩ : MarkovGraph (Fin 3) (Fin 4)).IsStationary ![kOn, kRel, kTerm, kOff] π) ∧
    ∀ π, (⟨![0, 1, 2, 1], ![1, 2, 0, 0]⟩ : MarkovGraph (Fin 3) (Fin 4)).IsStationary ![kOn, kRel, kTerm, kOff] π →
      kTerm * π 2 = kTerm * kOn * kRel / (kTerm * (kOff + kRel) + kOn * (kTerm + kRel)) :=
  thm2_flux_proved kOn kRel kTerm kOff hOn hRel hTerm hOff hlive

/-- **Theorem 2**, the Pol II witness: column `p` is recruitment-only, column `q` is dual-step with `k_off > 0` and the two
non-cancellation conditions, and every other column is positive and strictly increasing in the strength. For any `E ≥ 4` distinct strengths
`u_e > 0` the table lies in Tier 2B, `rank M_pq = 4`, and the table is not in Tier 2. -/
theorem thm2_polII_witness {ι κ : Type*} [Fintype ι] [Fintype κ] (hE : 4 ≤ Fintype.card ι) (u : ι → ℝ)
    (hu : Function.Injective u) (hupos : ∀ e, 0 < u e) (Y : Matrix ι κ ℝ) (p q : κ) (P Q : PolIIParams)
    (hP : P.Admissible) (hQ : Q.Admissible) (hp : P.β₁ = 0) (hq : 0 < Q.β₁) (hqoff : 0 < Q.kOff)
    (hnc₁ : Q.kOff + Q.kRel (-Q.α₀ / Q.α₁) ≠ 0) (hnc₂ : Q.kOff + Q.kOn (-Q.β₀ / Q.β₁) ≠ 0)
    (hYp : ∀ e, Y e p = P.flux (u e)) (hYq : ∀ e, Y e q = Q.flux (u e))
    (hrest : ∀ p', p' ≠ p → p' ≠ q → (∀ e, 0 < Y e p') ∧ ∀ e₁ e₂, u e₁ < u e₂ → Y e₁ p' < Y e₂ p') :
    Y ∈ (Y4 ∩ Tier2B : Set (Matrix ι κ ℝ)) ∧ (hadamardLift Y p q).rank = 4 ∧ Y ∉ (Tier2 : Set (Matrix ι κ ℝ)) :=
  thm2_witness_proved hE u hu hupos Y p q P Q hP hQ hp hq hqoff hnc₁ hnc₂ hYp hYq hrest

/-! ## Theorems 3A and 3B -/

/-- **Section 4**: Models A and B with `r` cofactors lie in the quasilinear class. So a lower bound on `r*` also bounds the
number of cofactors in each of the two models. -/
theorem models_quasilinear {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ℕ) (Y : Matrix ι κ ℝ)
    (h : IsModelA r Y ∨ IsModelB r Y) : IsQuasilinear r Y :=
  models_quasilinear_proved r Y h

/-- **Theorem 3A**: the least number `r*(Y)` of cofactors of a quasilinear model exists for every table, and a set of `d + 1`
enhancers with `d ≥ 2`, for which every bipartition is strictly separated by some promoter, gives `r*(Y) ≥ d`. -/
theorem thm3A_radon_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (Y : Matrix ι κ ℝ) :
    IsQuasilinear (cofactorDim Y) Y ∧ (∀ r, IsQuasilinear r Y → cofactorDim Y ≤ r) ∧
    ∀ (d : ℕ) (E₀ : Finset ι), 2 ≤ d → E₀.card = d + 1 → RadonWitness Y E₀ → d ≤ cofactorDim Y :=
  thm3A_joined_proved Y

/-- **Table 3**: the printed human point values form a Radon witness on three enhancers, and `r* ≥ 2` for them. -/
theorem table3_human_radon : RadonWitness (fun e p => Real.exp (humanLogTable e p)) Finset.univ ∧
    2 ≤ cofactorDim (fun e p => Real.exp (humanLogTable e p)) :=
  table3_proved

/-- **Table 4**, on which the title rests: the printed point values of the native mouse *Tfcp2l1* table form a Radon witness on four
enhancers, and `r* ≥ 3` for them. -/
theorem table4_mouse_radon : RadonWitness (fun e p => Real.exp (mouseLogTable e p)) Finset.univ ∧
    3 ≤ cofactorDim (fun e p => Real.exp (mouseLogTable e p)) :=
  table4_proved

/-- **Theorem 3B**, the sign-rank: for thresholds `t` that no entry of the submatrix meets, the sign matrix has sign-rank at
most `r + 1`. This holds for the whole quasilinear class with `r` cofactors, which contains Models A and B. -/
theorem thm3B_signRank {ι κ : Type*} [Fintype ι] [Fintype κ] {m n : Type*} [Fintype m] [Fintype n] (r : ℕ)
    (Y : Matrix ι κ ℝ) (t : κ → ℝ) (row : m → ι) (col : n → κ) (havoid : ∀ i j, Y (row i) (col j) ≠ t (col j))
    (h : IsQuasilinear r Y) : signRank (signMatrix Y t row col) ≤ r + 1 :=
  thm3B_signRank_proved r Y t row col havoid h

set_option linter.unusedVariables false in -- the paper has these conditions, the proof does not need them
/-- **Theorem 3B**, the spectral bound `r*(Y) ≥ ⌈√(mn)/‖S(t)‖_op⌉ - 1` for `m, n ≥ 1` and thresholds that
no entry of the submatrix meets. -/
theorem thm3B_spectral_bound {ι κ : Type*} [Fintype ι] [Fintype κ] {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (Y : Matrix ι κ ℝ) (t : κ → ℝ) (row : Fin m → ι) (col : Fin n → κ)
    (havoid : ∀ i j, Y (row i) (col j) ≠ t (col j)) :
    ⌈Real.sqrt (m * n) / specNorm (signMatrix Y t row col)⌉ - 1 ≤ (cofactorDim Y : ℤ) :=
  thm3B_cofactorDim_proved Y t row col havoid

/-! ## Theorem 4A -/

/-- **Theorem 4A**, symmetry: `Q_PGL(p, q) = Q_PGL(q, p)` for all data and all positive standard deviations. -/
theorem thm4A_symmetry {ι : Type*} [Fintype ι] (Lp Lq σp σq : ι → ℝ) (_hσp : ∀ e, 0 < σp e) (_hσq : ∀ e, 0 < σq e) :
    profileStatistic Lp Lq σp σq = profileStatistic Lq Lp σq σp :=
  thm4A_symmetry_proved Lp Lq σp σq

/-- **Theorem 4A**, the involution: `(g, y) ↦ (g⁻¹, g(y))` maps admissible pairs to admissible pairs, and doing it twice gives
back `(g, y)`. -/
theorem thm4A_involution {ι : Type*} (g : Mobius) (y : ι → ℝ) (h : AdmissiblePair g y) :
    AdmissiblePair g.inv (fun e => g.eval (y e)) ∧ g.inv.inv = g ∧ ∀ e, g.inv.eval (g.eval (y e)) = y e :=
  thm4A_involution_proved g y h

/-- **Theorem 4A**: inverting `g` at a fixed `y` need not preserve admissibility. -/
theorem thm4A_inverse_not_admissible : ∃ (g : Mobius) (y : Fin 4 → ℝ), Function.Injective y ∧ AdmissiblePair g y ∧
    ¬ AdmissiblePair g.inv y :=
  thm4A_inverse_not_admissible_proved

/-- **Theorem 4A**, the limit law, for two different promoters, so that the two columns have separate errors. The true pair
`(g₀, y₀)` is admissible and `y₀` takes at least four distinct values. The errors are `τ √v` times standardized errors. For every index `t`
the standardized errors `ζ t` are independent, and along the filter `l` the noise scale `τ` tends to `0` and each
standardized error converges in distribution to `N(0, 1)`. Gaussian errors are a special case. Then the statistic converges in
distribution to chi-square with `E - 3` degrees of freedom. -/
theorem thm4A_limit {ι : Type*} [Fintype ι] {T : Type*} {l : Filter T} (τ : T → ℝ) (hτ : ∀ t, 0 < τ t)
    (hτ0 : Tendsto τ l (𝓝 0)) (vp vq : ι → ℝ) (hvp : ∀ e, 0 < vp e) (hvq : ∀ e, 0 < vq e) (g₀ : Mobius) (y₀ : ι → ℝ)
    (hadm : AdmissiblePair g₀ y₀) (hdist : 4 ≤ (Set.range y₀).ncard)
    {Ω : T → Type*} [∀ t, MeasurableSpace (Ω t)] (μ : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (μ t)]
    (ζ : ∀ t, ι ⊕ ι → Ω t → ℝ) (hindep : ∀ t, iIndepFun (ζ t) (μ t))
    (hζ : ∀ i, TendstoInDistribution (fun t => ζ t i) l id μ (gaussianReal 0 1)) :
    TendstoInDistribution
      (fun t ω => profileStatistic
        (fun e => Real.log (y₀ e) + τ t * Real.sqrt (vp e) * ζ t (Sum.inl e) ω)
        (fun e => Real.log (g₀.eval (y₀ e)) + τ t * Real.sqrt (vq e) * ζ t (Sum.inr e) ω)
        (fun e => τ t * Real.sqrt (vp e)) (fun e => τ t * Real.sqrt (vq e)))
      l id μ (chiSquare (Fintype.card ι - 3)) :=
  thm4A_limit_proved τ hτ hτ0 vp vq hvp hvq g₀ y₀ hadm hdist μ ζ hindep hζ

/-! ## Theorem 4B

A test may be randomized, and both of its error probabilities are at most `α`, uniformly over the null and over the
alternative. The constants `c` and `C` depend on nothing. -/

/-- **Theorem 4B(1)**: on a fixed quadruple the detection threshold for an activating-1D swap with log-margin `δ` is of order
`σ √(log(1/α)/B)`, for `0 < α < 1/4`. The null consists of the strictly increasing one-dimensional models, or of the weakly
increasing ones. -/
theorem thm4B_swap : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (σ : ℝ) (B : ℕ) (α : ℝ), 0 < σ → 1 ≤ B → 0 < α → α < 1 / 4 →
    ∀ H₀ : Set (Fin 2 → Fin 2 → ℝ), H₀ = activatingNull ∨ H₀ = activatingNullWeak →
      let rate := σ * Real.sqrt (Real.log (1 / α) / B)
      let H₁ := fun δ : ℝ => {L : Fin 2 → Fin 2 → ℝ | SwapWithMargin L δ 0 1 0 1 ∨ SwapWithMargin L δ 1 0 0 1}
      c * rate ≤ detectionThreshold σ B H₀ H₁ α ∧ detectionThreshold σ B H₀ H₁ α ≤ C * rate ∧
      ∀ δ, C * rate ≤ δ → HasTest σ B H₀ (H₁ δ) α :=
  thm4B_swap_proved

/-- **Theorem 4B(1)**, search in the full matrix: for a swap at an unknown place of an `E × P` table with `E, P ≥ 2`
the threshold is of order `σ √((log(1/α) + log(E P))/B)`, for `0 < α < 1/4` and the same two nulls. -/
theorem thm4B_search : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (E P : ℕ) (σ : ℝ) (B : ℕ) (α : ℝ), 2 ≤ E → 2 ≤ P → 0 < σ → 1 ≤ B →
    0 < α → α < 1 / 4 → ∀ H₀ : Set (Fin E → Fin P → ℝ), H₀ = activatingNull ∨ H₀ = activatingNullWeak →
      let rate := σ * Real.sqrt ((Real.log (1 / α) + Real.log (E * P)) / B)
      let H₁ := fun δ : ℝ => {L : Fin E → Fin P → ℝ | ∃ e₁ e₂ p q, SwapWithMargin L δ e₁ e₂ p q}
      c * rate ≤ detectionThreshold σ B H₀ H₁ α ∧ detectionThreshold σ B H₀ H₁ α ≤ C * rate ∧
      ∀ δ, C * rate ≤ δ → HasTest σ B H₀ (H₁ δ) α :=
  thm4B_search_proved

/-- **Theorem 4B(2)**: with pre-selected columns and orientations for all `2^d - 1` bipartitions of `d + 1` enhancers, the
detection threshold for `r* ≥ d` against Model A with at most `d - 1` cofactors is of order `σ √((d + log(1/α))/B)`,
for `d ≥ 2` and `0 < α < 1/4`. The margin is the log-margin in every column. -/
theorem thm4B_radon : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (d N : ℕ) (A : Fin N → Finset (Fin (d + 1))) (σ : ℝ) (B : ℕ) (α : ℝ),
    2 ≤ d → IsOrientedCutSystem A → 0 < σ → 1 ≤ B → 0 < α → α < 1 / 4 →
      let rate := σ * Real.sqrt ((d + Real.log (1 / α)) / B)
      N = 2 ^ d - 1 ∧
      c * rate ≤ detectionThreshold σ B (modelANull d) (radonAlternative A) α ∧
      detectionThreshold σ B (modelANull d) (radonAlternative A) α ≤ C * rate ∧
      ∀ δ, C * rate ≤ δ → HasTest σ B (modelANull d) (radonAlternative A δ) α :=
  thm4B_radon_proved

/-! ## Theorem 5 -/

/-- **Theorem 5(1)**: calibration links `h p` that increase strictly on the values of column `p` change neither the strict
reversals, for each quadruple, nor which promoters separate two sets of enhancers, nor the Radon witnesses. -/
theorem thm5_ordinal_invariance {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (Y : Matrix ι κ ℝ) (h : κ → ℝ → ℝ)
    (hh : ∀ p, StrictMonoOn (h p) (Set.range fun e => Y e p)) :
    (∀ e₁ e₂ p q, (h p (Y e₂ p) < h p (Y e₁ p) ∧ h q (Y e₁ q) < h q (Y e₂ q)) ↔ (Y e₂ p < Y e₁ p ∧ Y e₁ q < Y e₂ q)) ∧
    (HasStrictReversal (fun e p => h p (Y e p)) ↔ HasStrictReversal Y) ∧
    (∀ A B p, SeparatesCut (fun e p => h p (Y e p)) A B p ↔ SeparatesCut Y A B p) ∧
    ∀ E₀, RadonWitness (fun e p => h p (Y e p)) E₀ ↔ RadonWitness Y E₀ :=
  thm5_ordinal_joined_proved Y h hh

/-- **Theorem 5(2)**, cross-ratios: a Möbius map with nonzero determinant and without a pole at four distinct values preserves
their cross-ratio. -/
theorem thm5_crossRatio_invariance (h : Mobius) (hdet : h.det ≠ 0) (y₁ y₂ y₃ y₄ : ℝ) (hd : [y₁, y₂, y₃, y₄].Nodup)
    (hpole : ∀ y ∈ [y₁, y₂, y₃, y₄], h.γ * y + h.δ ≠ 0) :
    crossRatio (h.eval y₁) (h.eval y₂) (h.eval y₃) (h.eval y₄) = crossRatio y₁ y₂ y₃ y₄ :=
  thm5_crossRatio_invariance_proved h hdet y₁ y₂ y₃ y₄ hd hpole

/-- **Theorem 5(2)**, for tables in `𝒴₄` with `E ≥ 4` and `P ≥ 2` and for links `h p` in `PGL₂⁺(ℝ)` without a pole on the interval of their column and with positive calibrated
values: membership in Tier 2 and Hadamard rank `3` do not change, and an oriented null map `g` becomes `h_q ∘ g ∘ h_p⁻¹`. -/
theorem thm5_projective_invariance {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (hY : Y ∈ Y4)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (h : κ → Mobius) (hdet : ∀ p, 0 < (h p).det)
    (hpole : ∀ p, (h p).PoleFreeOn (sampleHull fun e => Y e p)) (hpos' : IsPositive (fun e p => (h p).eval (Y e p))) :
    ((fun e p => (h p).eval (Y e p)) ∈ (Tier2 : Set (Matrix ι κ ℝ)) ↔ Y ∈ Tier2) ∧
    (∀ p q, (hadamardLift (fun e p => (h p).eval (Y e p)) p q).rank = 3 ↔ (hadamardLift Y p q).rank = 3) ∧
    ∀ p q g, IsOrientedNullMap Y p q g →
      IsOrientedNullMap (fun e p => (h p).eval (Y e p)) p q ((h q).comp (g.comp (h p).inv)) :=
  thm5_projective_proved Y hY hE hP h hdet hpole hpos'

/-- **Theorem 5(2)**, covariance of the null line without a condition on its generator, for links in `PGL₂⁺(ℝ)` without a pole on
the interval of their column: the kernel of the lifted matrix of the
calibrated table is the image of the old kernel under one invertible matrix. -/
theorem thm5_kernel_covariance {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (h : κ → Mobius)
    (hdet : ∀ p, 0 < (h p).det) (hpole : ∀ p, (h p).PoleFreeOn (sampleHull fun e => Y e p)) (p q : κ) :
    IsUnit (calibrationMatrix (h p) (h q)).det ∧
    ∀ c : Fin 4 → ℝ, hadamardLift Y p q *ᵥ c = 0 ↔
      hadamardLift (fun e p => (h p).eval (Y e p)) p q *ᵥ (calibrationMatrix (h p) (h q) *ᵥ c) = 0 :=
  thm5_kernel_covariance_proved Y h hdet hpole p q
-- END STATEMENTS

end EnhancerChannels
