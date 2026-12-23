-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.WeakLimit
public import EnhancerChannels.Proofs.ChiSquareProjection
public import EnhancerChannels.Proofs.ProfileGeometry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Theorem 4A: the limit law

The statistic is the squared distance of the standardized errors to the set of whitened means, divided by the noise scale
`τ`. As `τ → 0` this distance converges, uniformly on balls, to the distance to the tangent space of the chart, and the
squared distance of a standard Gaussian vector to a subspace is chi-square. -/

@[expose] public section

namespace EnhancerChannels

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## Distances to a set and to its tangent space -/

section Distance
variable {E : Type*} [NormedAddCommGroup E]

theorem infDist_le_add_of_near {A B : Set E} (h0 : (0 : E) ∈ A) {R ε : ℝ} {z : E} (hz : ‖z‖ ≤ R)
    (h : ∀ a ∈ A, ‖a‖ ≤ 2 * R + 1 → ∃ b ∈ B, ‖a - b‖ ≤ ε) : Metric.infDist z B ≤ Metric.infDist z A + ε := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨a, ha, hlt⟩ := (Metric.infDist_lt_iff (x := z) (r := Metric.infDist z A + min δ 1) ⟨0, h0⟩).1
    (lt_add_of_pos_right _ (by positivity))
  have h1 : Metric.infDist z A ≤ ‖z‖ := by
    have := Metric.infDist_le_dist_of_mem (x := z) h0
    rwa [dist_zero_right] at this
  have h2 : ‖a‖ ≤ ‖z‖ + dist z a := by
    rw [dist_eq_norm]
    have := norm_sub_le z (z - a)
    rwa [sub_sub_cancel] at this
  obtain ⟨b, hb, hab⟩ := h a ha (by linarith [min_le_right δ 1])
  have h3 := Metric.infDist_le_dist_of_mem (x := z) hb
  have h4 := dist_triangle z a b
  rw [dist_eq_norm a b] at h4
  linarith [min_le_left δ 1]

theorem sInf_dist_sq {A : Set E} (hA : A.Nonempty) (z : E) :
    sInf {x : ℝ | ∃ a ∈ A, x = dist z a ^ 2} = Metric.infDist z A ^ 2 := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hbdd : BddBelow {x : ℝ | ∃ a ∈ A, x = dist z a ^ 2} := ⟨0, by
    rintro x ⟨a, -, rfl⟩
    positivity⟩
  have h0 : 0 ≤ sInf {x : ℝ | ∃ a ∈ A, x = dist z a ^ 2} := Real.sInf_nonneg (by
    rintro x ⟨a, -, rfl⟩
    positivity)
  refine le_antisymm ?_ (le_csInf ⟨_, a₀, ha₀, rfl⟩ ?_)
  · have h1 : Real.sqrt (sInf {x : ℝ | ∃ a ∈ A, x = dist z a ^ 2}) ≤ Metric.infDist z A :=
      (Metric.le_infDist ⟨a₀, ha₀⟩).2 fun a ha => Real.sqrt_le_iff.2 ⟨dist_nonneg, csInf_le hbdd ⟨a, ha, rfl⟩⟩
    calc _ = Real.sqrt (sInf {x : ℝ | ∃ a ∈ A, x = dist z a ^ 2}) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  · rintro x ⟨a, ha, rfl⟩
    exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem ha) 2

variable [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Let `Φ` be differentiable at `x₀` with `Φ x₀ = 0` and an injective derivative `L`. Suppose that `Φ` maps a neighbourhood of `x₀`
into `S`, and that every point of `S` of small norm is a value of `Φ` near `x₀`. Then the distance to `S / τ` converges to the
distance to the range of `L`, uniformly on balls, as `τ → 0`. -/
theorem infDist_scaled_near (Φ : F → E) (L : F →L[ℝ] E) (x₀ : F) (hΦ : HasFDerivAt Φ L x₀) (h0 : Φ x₀ = 0)
    (hL : Function.Injective L) (S : Set E) (hS : ∀ᶠ x in 𝓝 x₀, Φ x ∈ S)
    (hloc : ∀ U ∈ 𝓝 x₀, ∃ r > 0, ∀ s ∈ S, ‖s‖ ≤ r → ∃ x ∈ U, s = Φ x) (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ → ∀ z : E, ‖z‖ ≤ R →
      |Metric.infDist z ((fun s => τ⁻¹ • s) '' S) - Metric.infDist z (LinearMap.range L.toLinearMap : Set E)| ≤ ε := by
  obtain ⟨K, hK, hanti⟩ := (LinearMap.injective_iff_antilipschitz L.toLinearMap).1 hL
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb : ∀ x, ‖x‖ ≤ K * ‖L x‖ := fun x => ZeroHomClass.bound_of_antilipschitz L.toLinearMap hanti x
  let ρ : ℝ := 2 * R + 1
  have hρ : 0 < ρ := by positivity
  let c : ℝ := min (1 / (2 * K)) (ε / (2 * K * ρ))
  have hc : 0 < c := by positivity
  have hc1 : K * c ≤ 1 / 2 := by
    calc K * c ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hK'.le
      _ = 1 / 2 := by field_simp
  have hc2 : c * (2 * K * ρ) ≤ ε := by
    calc c * (2 * K * ρ) ≤ ε / (2 * K * ρ) * (2 * K * ρ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε := by field_simp
  have hlit : ∀ᶠ x in 𝓝 x₀, ‖Φ x - L (x - x₀)‖ ≤ c * ‖x - x₀‖ := by
    have := hΦ.isLittleO.bound hc
    simpa only [h0, sub_zero] using this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hS.and hlit)
  obtain ⟨r, hr, hsmall⟩ := hloc (Metric.ball x₀ δ) (Metric.ball_mem_nhds _ hδ)
  refine ⟨min (r / ρ) (δ / (K * ρ)), by positivity, fun τ hτ hτ₀ z hz => ?_⟩
  have hτr : τ * ρ ≤ r := ((lt_div_iff₀ hρ).1 (hτ₀.trans_le (min_le_left _ _))).le
  have hτδ : τ * (K * ρ) < δ := (lt_div_iff₀ (by positivity)).1 (hτ₀.trans_le (min_le_right _ _))
  have hmem0 : (0 : E) ∈ (fun s => τ⁻¹ • s) '' S := ⟨Φ x₀, hS.self_of_nhds, by simp [h0]⟩
  have hinner : ∀ a ∈ (LinearMap.range L.toLinearMap : Set E), ‖a‖ ≤ 2 * R + 1 →
      ∃ b ∈ (fun s => τ⁻¹ • s) '' S, ‖a - b‖ ≤ ε := by
    rintro a ⟨ξ, rfl⟩ ha
    have hξ : ‖ξ‖ ≤ K * ρ := (hb ξ).trans (mul_le_mul_of_nonneg_left ha hK'.le)
    have hstep : ‖τ • ξ‖ ≤ τ * (K * ρ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
      exact mul_le_mul_of_nonneg_left hξ hτ.le
    obtain ⟨h1, h2⟩ := hball (y := x₀ + τ • ξ) (by rw [dist_eq_norm, add_sub_cancel_left]; exact hstep.trans_lt hτδ)
    rw [add_sub_cancel_left] at h2
    refine ⟨_, ⟨_, h1, rfl⟩, ?_⟩
    have h3 : L.toLinearMap ξ - τ⁻¹ • Φ (x₀ + τ • ξ) = -(τ⁻¹ • (Φ (x₀ + τ • ξ) - L (τ • ξ))) := by
      rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, neg_sub]
      rfl
    simp only
    rw [h3, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hτ, inv_mul_le_iff₀ hτ]
    calc _ ≤ c * (τ * (K * ρ)) := h2.trans (mul_le_mul_of_nonneg_left hstep hc.le)
      _ = τ * (c * (2 * K * ρ)) / 2 := by ring
      _ ≤ τ * ε := by nlinarith [mul_le_mul_of_nonneg_left hc2 hτ.le, mul_pos hτ hε]
  have houter : ∀ a ∈ (fun s => τ⁻¹ • s) '' S, ‖a‖ ≤ 2 * R + 1 →
      ∃ b ∈ (LinearMap.range L.toLinearMap : Set E), ‖a - b‖ ≤ ε := by
    rintro _ ⟨s, hs, rfl⟩ ha
    simp only at ha ⊢
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hτ, inv_mul_le_iff₀ hτ] at ha
    obtain ⟨x, hx, rfl⟩ := hsmall s hs (ha.trans hτr)
    obtain ⟨-, h2⟩ := hball (Metric.mem_ball.1 hx)
    have h3 : ‖L (x - x₀)‖ ≤ ‖Φ x‖ + c * ‖x - x₀‖ := by
      have := norm_sub_le (Φ x) (Φ x - L (x - x₀))
      rw [sub_sub_cancel] at this
      linarith
    have h4 : ‖x - x₀‖ ≤ 2 * K * (τ * ρ) := by
      have h5 := (hb (x - x₀)).trans (mul_le_mul_of_nonneg_left h3 hK'.le)
      have h6 := mul_le_mul_of_nonneg_left ha hK'.le
      have h7 := mul_le_mul_of_nonneg_right hc1 (norm_nonneg (x - x₀))
      change K * ‖Φ x‖ ≤ K * (τ * ρ) at h6
      linarith
    refine ⟨L.toLinearMap (τ⁻¹ • (x - x₀)), ⟨_, rfl⟩, ?_⟩
    have h5 : τ⁻¹ • Φ x - L.toLinearMap (τ⁻¹ • (x - x₀)) = τ⁻¹ • (Φ x - L (x - x₀)) := by
      rw [map_smul, smul_sub]
      rfl
    rw [h5, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hτ, inv_mul_le_iff₀ hτ]
    calc _ ≤ c * (2 * K * (τ * ρ)) := h2.trans (mul_le_mul_of_nonneg_left h4 hc.le)
      _ = τ * (c * (2 * K * ρ)) := by ring
      _ ≤ τ * ε := mul_le_mul_of_nonneg_left hc2 hτ.le
  have h1 := infDist_le_add_of_near hmem0 hz houter
  have h2 := infDist_le_add_of_near (B := (fun s => τ⁻¹ • s) '' S) (Submodule.zero_mem (LinearMap.range L.toLinearMap)) hz
    hinner
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩
end Distance

/-! ## The statistic -/

section Statistic
variable {ι : Type*} [Fintype ι]

/-- With standard deviations `τ √v` the statistic is the squared distance of the standardized errors to the whitened means
divided by `τ`. -/
theorem profileStatistic_eq_infDist_sq (τ : ℝ) (hτ : 0 < τ) (vp vq : ι → ℝ) (hvp : ∀ e, 0 < vp e) (hvq : ∀ e, 0 < vq e)
    (g₀ : Mobius) (y₀ : ι → ℝ) (h : AdmissiblePair g₀ y₀) (z : ι ⊕ ι → ℝ) :
    profileStatistic (fun e => Real.log (y₀ e) + τ * Real.sqrt (vp e) * z (Sum.inl e))
      (fun e => Real.log (g₀.eval (y₀ e)) + τ * Real.sqrt (vq e) * z (Sum.inr e))
      (fun e => τ * Real.sqrt (vp e)) (fun e => τ * Real.sqrt (vq e)) =
    Metric.infDist (WithLp.toLp 2 z) ((fun s => τ⁻¹ • s) '' whitenedSet vp vq g₀ y₀) ^ 2 := by
  have hone : ∀ v l₀ l x : ℝ, 0 < v → (l₀ + τ * Real.sqrt v * x - l) ^ 2 / (τ * Real.sqrt v) ^ 2 =
      (x - τ⁻¹ * ((l - l₀) / Real.sqrt v)) ^ 2 := fun v l₀ l x hv => by
    have := (Real.sqrt_pos.2 hv).ne'
    rw [← div_pow]
    congr 1
    field_simp
    ring
  have hobj : ∀ (g : Mobius) (y : ι → ℝ), projectiveObjective
      (fun e => Real.log (y₀ e) + τ * Real.sqrt (vp e) * z (Sum.inl e))
      (fun e => Real.log (g₀.eval (y₀ e)) + τ * Real.sqrt (vq e) * z (Sum.inr e))
      (fun e => τ * Real.sqrt (vp e)) (fun e => τ * Real.sqrt (vq e)) g y =
      dist (WithLp.toLp 2 z) (τ⁻¹ • whitenedMean vp vq g₀ y₀ g y) ^ 2 := fun g y => by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    unfold projectiveObjective
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hone _ _ _ _ (hvp e), hone _ _ _ _ (hvq e)]
    simp [whitenedMean]
  have hne : ((fun s => τ⁻¹ • s) '' whitenedSet vp vq g₀ y₀).Nonempty :=
    Set.Nonempty.image _ ⟨_, g₀, y₀, h, rfl⟩
  rw [← sInf_dist_sq hne]
  unfold profileStatistic
  congr 1
  ext x
  constructor
  · rintro ⟨g, y, hgy, rfl⟩
    exact ⟨_, ⟨_, ⟨g, y, hgy, rfl⟩, rfl⟩, hobj g y⟩
  · rintro ⟨_, ⟨_, ⟨g, y, hgy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨g, y, hgy, (hobj g y).symm⟩

theorem exists_three_distinct (y₀ : ι → ℝ) (h : 4 ≤ (Set.range y₀).ncard) :
    ∃ idx : Fin 3 → ι, Function.Injective fun i => y₀ (idx i) := by
  obtain ⟨_, _, _, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, hab, hac, hbc⟩ :=
    (Set.two_lt_ncard_iff (Set.finite_range y₀)).1 (by omega)
  refine ⟨![a, b, c], fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem thm4A_limit_proved {T : Type*} {l : Filter T} (τ : T → ℝ) (hτ : ∀ t, 0 < τ t) (hτ0 : Tendsto τ l (𝓝 0))
    (vp vq : ι → ℝ) (hvp : ∀ e, 0 < vp e) (hvq : ∀ e, 0 < vq e) (g₀ : Mobius) (y₀ : ι → ℝ)
    (hadm : AdmissiblePair g₀ y₀) (hdist : 4 ≤ (Set.range y₀).ncard)
    {Ω : T → Type*} [∀ t, MeasurableSpace (Ω t)] (μ : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (μ t)]
    (ζ : ∀ t, ι ⊕ ι → Ω t → ℝ) (hindep : ∀ t, iIndepFun (ζ t) (μ t))
    (hζ : ∀ i, TendstoInDistribution (fun t => ζ t i) l id μ (gaussianReal 0 1)) :
    TendstoInDistribution
        (fun t ω => profileStatistic
          (fun e => Real.log (y₀ e) + τ t * Real.sqrt (vp e) * ζ t (Sum.inl e) ω)
          (fun e => Real.log (g₀.eval (y₀ e)) + τ t * Real.sqrt (vq e) * ζ t (Sum.inr e) ω)
          (fun e => τ t * Real.sqrt (vp e)) (fun e => τ t * Real.sqrt (vq e)))
        l id μ (chiSquare (Fintype.card ι - 3)) := by
  obtain ⟨idx, hidx⟩ := exists_three_distinct y₀ hdist
  have hcard : 3 ≤ Fintype.card ι := by
    simpa using Fintype.card_le_of_injective idx fun i j hij => hidx (congrArg y₀ hij)
  let S := whitenedSet vp vq g₀ y₀
  let L := fderiv ℝ (chart vp vq g₀ y₀) (chartBase y₀)
  let V : Submodule ℝ (EuclideanSpace ℝ (ι ⊕ ι)) := LinearMap.range L.toLinearMap
  have hLinj : Function.Injective L := injective_fderiv_chart vp vq g₀ y₀ hadm hvp hvq idx hidx
  have hV : Module.finrank ℝ V + (Fintype.card ι - 3) = Fintype.card (ι ⊕ ι) := by
    have h1 : Module.finrank ℝ V = Module.finrank ℝ ((ι → ℝ) × (Fin 3 → ℝ)) := LinearMap.finrank_range_of_inj hLinj
    rw [h1, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_sum]
    omega
  have hjoint := (tendstoInDistribution_pi_gaussian ζ hindep hζ).continuous_comp
    (PiLp.continuous_toLp 2 fun _ : ι ⊕ ι => ℝ)
  have hD := tendstoInDistribution_comp_of_unif hjoint (fun x => Metric.infDist x (V : Set (EuclideanSpace ℝ (ι ⊕ ι))))
    (Metric.continuous_infDist_pt _) (fun t x => Metric.infDist x ((fun s => (τ t)⁻¹ • s) '' S))
    (fun t => (Metric.continuous_infDist_pt _).measurable) (fun R ε hε => by
      obtain ⟨τ₀, hτ₀, hnear⟩ := infDist_scaled_near (chart vp vq g₀ y₀) L (chartBase y₀)
        (differentiableAt_chart vp vq g₀ y₀ hadm).hasFDerivAt (chart_base vp vq g₀ y₀ hadm) hLinj S
        ((eventually_admissible g₀ y₀ hadm).mono fun η hη => ⟨_, _, hη, rfl⟩)
        (exists_chart_of_small vp vq g₀ y₀ hadm hvp hvq idx hidx) |R| ε (abs_nonneg R) hε
      filter_upwards [hτ0.eventually (gt_mem_nhds hτ₀)] with t ht z hz
      exact hnear (τ t) (hτ t) ht z (hz.trans (le_abs_self R)))
  have hsq := hD.continuous_comp (continuous_pow 2)
  have hfun : (fun t ω => profileStatistic
          (fun e => Real.log (y₀ e) + τ t * Real.sqrt (vp e) * ζ t (Sum.inl e) ω)
          (fun e => Real.log (g₀.eval (y₀ e)) + τ t * Real.sqrt (vq e) * ζ t (Sum.inr e) ω)
          (fun e => τ t * Real.sqrt (vp e)) (fun e => τ t * Real.sqrt (vq e))) =
      fun t => (fun x : ℝ => x ^ 2) ∘ fun ω =>
        Metric.infDist ((WithLp.toLp 2 ∘ fun ω i => ζ t i ω) ω) ((fun s => (τ t)⁻¹ • s) '' S) :=
    funext fun t => funext fun ω =>
      profileStatistic_eq_infDist_sq (τ t) (hτ t) vp vq hvp hvq g₀ y₀ hadm fun i => ζ t i ω
  rw [hfun]
  refine ⟨hsq.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hlaw : (⟨(chiSquare (Fintype.card ι - 3)).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(Measure.pi fun _ : ι ⊕ ι => gaussianReal 0 1).map ((fun x : ℝ => x ^ 2) ∘ fun ω =>
        Metric.infDist ((WithLp.toLp 2 ∘ id) ω) (V : Set (EuclideanSpace ℝ (ι ⊕ ι)))),
        (Measure.isProbabilityMeasure_map_iff hsq.aemeasurable_limit).2 inferInstance⟩ :=
    Subtype.ext (Measure.map_id.trans (map_infDist_sq_eq_chiSquare V _ hV).symm)
  rw [hlaw]
  exact hsq.tendsto
end Statistic

end EnhancerChannels
