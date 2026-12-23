-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Theorem 4A: convergence in distribution under maps that converge uniformly on balls

The filter is arbitrary, so the test functions are all bounded continuous ones. -/

@[expose] public section

namespace EnhancerChannels

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction

section CutOff
variable {E : Type*} [NormedAddCommGroup E]

/-- A continuous function with values in `[0, 1]` that is `0` for `‖x‖ ≤ R` and `1` for `‖x‖ ≥ R + 1`. -/
noncomputable def cutOff (R : ℝ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min 1 (max 0 (‖x‖ - R))) (by fun_prop) 1 fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _

theorem cutOff_apply (R : ℝ) (x : E) : cutOff R x = min 1 (max 0 (‖x‖ - R)) := rfl

theorem cutOff_nonneg (R : ℝ) (x : E) : 0 ≤ cutOff R x := le_min zero_le_one (le_max_left _ _)

theorem cutOff_le_one (R : ℝ) (x : E) : cutOff R x ≤ 1 := min_le_left _ _

theorem cutOff_eq_one {R : ℝ} {x : E} (h : R + 1 ≤ ‖x‖) : cutOff R x = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

theorem cutOff_eq_zero {R : ℝ} {x : E} (h : ‖x‖ ≤ R) : cutOff R x = 0 := by
  rw [cutOff_apply, max_eq_left (by linarith), min_eq_right zero_le_one]

theorem integral_cutOff_tendsto_zero [MeasurableSpace E] [BorelSpace E] {Ω' : Type*} [MeasurableSpace Ω']
    (ν : Measure Ω') [IsFiniteMeasure ν] {Z : Ω' → E} (hZ : AEMeasurable Z ν) :
    Tendsto (fun n : ℕ => ∫ ω, cutOff (n : ℝ) (Z ω) ∂ν) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun (n : ℕ) ω => cutOff (n : ℝ) (Z ω))
    (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (fun n => ((cutOff (E := E) (n : ℝ)).continuous.measurable.comp_aemeasurable hZ).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cutOff_nonneg _ _)]
      exact cutOff_le_one _ _)
    (ae_of_all _ fun ω => by
      obtain ⟨m, hm⟩ := exists_nat_ge ‖Z ω‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      exact (cutOff_eq_zero (hm.trans (by exact_mod_cast hn))).symm)
  simpa using h
end CutOff

/-- If `X_t → Z` in distribution and `G_t → G` uniformly on every ball, with `G` continuous, then `G_t(X_t) → G(Z)` in
distribution. -/
theorem tendstoInDistribution_comp_of_unif {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E]
    [BorelSpace E] {T : Type*} {l : Filter T} {Ω : T → Type*} [∀ t, MeasurableSpace (Ω t)] {μ : ∀ t, Measure (Ω t)}
    [∀ t, IsProbabilityMeasure (μ t)] {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ∀ t, Ω t → E} {Z : Ω' → E} (h : TendstoInDistribution X l Z μ ν) (G : E → ℝ) (hG : Continuous G)
    (Gt : T → E → ℝ) (hGt : ∀ t, Measurable (Gt t))
    (hunif : ∀ R ε : ℝ, 0 < ε → ∀ᶠ t in l, ∀ z, ‖z‖ ≤ R → |Gt t z - G z| ≤ ε) :
    TendstoInDistribution (fun t ω => Gt t (X t ω)) l (fun ω => G (Z ω)) μ ν := by
  have hX := h.forall_aemeasurable
  have hZ := h.aemeasurable_limit
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX hZ] at h
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun t => (hGt t).comp_aemeasurable (hX t))
    (hG.measurable.comp_aemeasurable hZ)).2 fun f => ?_
  change Tendsto (fun t => ∫ ω, f (Gt t (X t ω)) ∂(μ t)) l (𝓝 (∫ ω, f (G (Z ω)) ∂ν))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∫ ω, cutOff (n : ℝ) (Z ω) ∂ν < ε / (8 * (‖f‖ + 1)) :=
    ((integral_cutOff_tendsto_zero ν hZ).eventually_lt_const (by positivity)).exists
  have h1 := (h (cutOff (n : ℝ))).eventually_lt_const hn
  have h2 := Metric.tendsto_nhds.1 (h (f.compContinuous ⟨G, hG⟩)) (ε / 4) (by positivity)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E) ((n : ℝ) + 1)).exists_bound_of_continuousOn hG.continuousOn
  have huc := (isCompact_Icc (a := -(K + 1)) (b := K + 1)).uniformContinuousOn_of_continuous f.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hfd⟩ := huc (ε / 4) (by positivity)
  filter_upwards [h1, h2, hunif ((n : ℝ) + 1) (min (δ / 2) 1) (by positivity)] with t a1 a2 a3
  have hpt : ∀ x : E, ‖f (Gt t x) - f (G x)‖ ≤ ε / 4 + 2 * ‖f‖ * cutOff (n : ℝ) x := by
    intro x
    by_cases hx : ‖x‖ ≤ (n : ℝ) + 1
    · have b1 := a3 x hx
      have b2 := hK x (by simpa using hx)
      have b3 := b1.trans (min_le_left _ _)
      have b4 := b1.trans (min_le_right _ _)
      rw [Real.norm_eq_abs] at b2
      rw [abs_le] at b2 b4
      have b5 := hfd (Gt t x) ⟨by linarith [b2.1, b4.1], by linarith [b2.2, b4.2]⟩ (G x)
        ⟨by linarith [b2.1], by linarith [b2.2]⟩ (by rw [Real.dist_eq]; linarith)
      rw [dist_eq_norm] at b5
      have b6 := mul_nonneg (mul_nonneg zero_le_two hf0) (cutOff_nonneg (n : ℝ) x)
      linarith
    · rw [cutOff_eq_one (not_le.1 hx).le, mul_one, ← dist_eq_norm]
      linarith [f.dist_le_two_norm (Gt t x) (G x)]
  have i1 : Integrable (fun ω => f (Gt t (X t ω))) (μ t) :=
    Integrable.of_bound ((f.continuous.measurable.comp (hGt t)).comp_aemeasurable (hX t)).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  have i2 : Integrable (fun ω => f (G (X t ω))) (μ t) :=
    Integrable.of_bound ((f.continuous.comp hG).measurable.comp_aemeasurable (hX t)).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  have i3 : Integrable (fun ω => cutOff (n : ℝ) (X t ω)) (μ t) :=
    Integrable.of_bound ((cutOff (E := E) (n : ℝ)).continuous.measurable.comp_aemeasurable (hX t)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (cutOff_nonneg _ _)]
        exact cutOff_le_one _ _)
  have hdiff : ‖∫ ω, f (Gt t (X t ω)) ∂(μ t) - ∫ ω, f (G (X t ω)) ∂(μ t)‖ ≤
      ε / 4 + 2 * ‖f‖ * ∫ ω, cutOff (n : ℝ) (X t ω) ∂(μ t) := by
    rw [← integral_sub i1 i2]
    refine (norm_integral_le_of_norm_le ((integrable_const (ε / 4)).add (i3.const_mul (2 * ‖f‖)))
      (ae_of_all _ fun ω => hpt (X t ω))).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (i3.const_mul _), integral_const_mul]
    simp
  have hsmall : 2 * ‖f‖ * ∫ ω, cutOff (n : ℝ) (X t ω) ∂(μ t) ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left a1.le (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have a2' : ‖∫ ω, f (G (X t ω)) ∂(μ t) - ∫ ω, f (G (Z ω)) ∂ν‖ < ε / 4 := by
    rw [← dist_eq_norm]
    exact a2
  rw [dist_eq_norm]
  have htri := norm_add_le (∫ ω, f (Gt t (X t ω)) ∂(μ t) - ∫ ω, f (G (X t ω)) ∂(μ t))
    (∫ ω, f (G (X t ω)) ∂(μ t) - ∫ ω, f (G (Z ω)) ∂ν)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- Independent coordinates that converge in distribution to `N(0, 1)` converge jointly to the product law. -/
theorem tendstoInDistribution_pi_gaussian {J : Type*} [Fintype J] {T : Type*} {l : Filter T} {Ω : T → Type*}
    [∀ t, MeasurableSpace (Ω t)] {μ : ∀ t, Measure (Ω t)} [∀ t, IsProbabilityMeasure (μ t)] (ζ : ∀ t, J → Ω t → ℝ)
    (hindep : ∀ t, iIndepFun (ζ t) (μ t))
    (hζ : ∀ i, TendstoInDistribution (fun t => ζ t i) l id μ (gaussianReal 0 1)) :
    TendstoInDistribution (fun t ω i => ζ t i ω) l id μ (Measure.pi fun _ : J => gaussianReal 0 1) := by
  have hm : ∀ t i, AEMeasurable (ζ t i) (μ t) := fun t i => (hζ i).forall_aemeasurable t
  have hm' : ∀ t, AEMeasurable (fun ω i => ζ t i ω) (μ t) := fun t => aemeasurable_pi_iff.2 (hm t)
  have hp : ∀ t i, IsProbabilityMeasure ((μ t).map (ζ t i)) := fun t i =>
    (Measure.isProbabilityMeasure_map_iff (hm t i)).2 inferInstance
  let P : T → J → ProbabilityMeasure ℝ := fun t i => ⟨(μ t).map (ζ t i), hp t i⟩
  let Q : J → ProbabilityMeasure ℝ := fun _ => ⟨gaussianReal 0 1, inferInstance⟩
  have h1 : Tendsto P l (𝓝 Q) := tendsto_pi_nhds.2 fun i => by
    have h := (hζ i).tendsto
    simp only [Measure.map_id] at h
    exact h
  have h2 := (ProbabilityMeasure.continuous_pi.tendsto _).comp h1
  refine ⟨hm', aemeasurable_id, ?_⟩
  have h3 : (⟨(Measure.pi fun _ : J => gaussianReal 0 1).map id, inferInstance⟩ : ProbabilityMeasure (J → ℝ)) =
      ProbabilityMeasure.pi Q := Subtype.ext Measure.map_id
  rw [h3]
  exact h2.congr fun t => Subtype.ext ((hindep t).map_fun_eq_pi_map (hm t)).symm

end EnhancerChannels
