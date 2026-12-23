-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.Fractional
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Theorem 4A: the set of whitened means near the true pair

`chart` parametrizes the whitened means near the true pair by the logarithms of `y` and by three coefficients of a Möbius map
near the identity. It is differentiable at the base point with an injective derivative, its values are whitened means of
admissible pairs, and every whitened mean of small norm is one of its values. -/

@[expose] public section

namespace EnhancerChannels

open Filter Topology Matrix

variable {ι : Type*}

/-! ## Three sample points -/

/-- The matrix with the rows `(a_i, 1, -a_i k_i)`. -/
def sampleMatrix (a k : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => ![a i, 1, -(a i * k i)]

theorem sampleMatrix_mulVec (a k x : Fin 3 → ℝ) (i : Fin 3) :
    (sampleMatrix a k *ᵥ x) i = a i * x 0 + x 1 - a i * k i * x 2 := by
  simp [sampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem sampleMatrix_det_ne_zero (a : Fin 3 → ℝ) (ha : Function.Injective a) : (sampleMatrix a a).det ≠ 0 := by
  have h01 : a 0 - a 1 ≠ 0 := sub_ne_zero.2 (ha.ne (by decide))
  have h02 : a 0 - a 2 ≠ 0 := sub_ne_zero.2 (ha.ne (by decide))
  have h12 : a 1 - a 2 ≠ 0 := sub_ne_zero.2 (ha.ne (by decide))
  have h : (sampleMatrix a a).det = -((a 0 - a 1) * (a 0 - a 2) * (a 1 - a 2)) := by
    rw [Matrix.det_fin_three]
    simp [sampleMatrix]
    ring
  rw [h]
  exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero h01 h02) h12)

theorem inv_mulVec_of_eq {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.det ≠ 0) {x b : Fin 3 → ℝ} (h : M *ᵥ x = b) :
    M⁻¹ *ᵥ b = x := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM), Matrix.one_mulVec]

theorem continuous_sampleMatrix : Continuous fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => sampleMatrix q.1 q.2 := by
  refine continuous_matrix fun i j => ?_
  fin_cases j <;> simp [sampleMatrix] <;> fun_prop

/-! ## The chart -/

/-- The whitened mean of `(g, y)` relative to the true pair `(g₀, y₀)`. -/
noncomputable def whitenedMean (vp vq : ι → ℝ) (g₀ : Mobius) (y₀ : ι → ℝ) (g : Mobius) (y : ι → ℝ) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim (fun e => (Real.log (y e) - Real.log (y₀ e)) / Real.sqrt (vp e))
    fun e => (Real.log (g.eval (y e)) - Real.log (g₀.eval (y₀ e))) / Real.sqrt (vq e))

/-- The whitened means of all admissible pairs. -/
def whitenedSet (vp vq : ι → ℝ) (g₀ : Mobius) (y₀ : ι → ℝ) : Set (EuclideanSpace ℝ (ι ⊕ ι)) :=
  {s | ∃ (g : Mobius) (y : ι → ℝ), AdmissiblePair g y ∧ s = whitenedMean vp vq g₀ y₀ g y}

/-- A Möbius map near the identity. -/
def nearId (θ : Fin 3 → ℝ) : Mobius := ⟨1 + θ 0, θ 1, θ 2, 1⟩

/-- The chart. -/
noncomputable def chart (vp vq : ι → ℝ) (g₀ : Mobius) (y₀ : ι → ℝ) (η : (ι → ℝ) × (Fin 3 → ℝ)) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  whitenedMean vp vq g₀ y₀ (g₀.comp (nearId η.2)) fun e => Real.exp (η.1 e)

/-- The base point of the chart. -/
noncomputable def chartBase (y₀ : ι → ℝ) : (ι → ℝ) × (Fin 3 → ℝ) := (fun e => Real.log (y₀ e), 0)

theorem comp_nearId_zero (g₀ : Mobius) : g₀.comp (nearId 0) = g₀ := by
  cases g₀
  simp [Mobius.comp, nearId]

theorem chart_base (vp vq : ι → ℝ) (g₀ : Mobius) (y₀ : ι → ℝ) (h : AdmissiblePair g₀ y₀) :
    chart vp vq g₀ y₀ (chartBase y₀) = 0 := by
  ext i
  rcases i with e | e <;> simp [chart, chartBase, whitenedMean, comp_nearId_zero, Real.exp_log (h.1 e)]

section Admissible
variable [Fintype ι] (g₀ : Mobius) (y₀ : ι → ℝ)

omit [Fintype ι] in
theorem AdmissiblePair.den_ne {g : Mobius} {y : ι → ℝ} (h : AdmissiblePair g y) (e : ι) : g.γ * y e + g.δ ≠ 0 :=
  h.2.2.1 _ ⟨e, e, le_rfl, le_rfl⟩

omit [Fintype ι] in
theorem continuous_den (e : ι) : Continuous fun η : (ι → ℝ) × (Fin 3 → ℝ) =>
    (g₀.comp (nearId η.2)).γ * Real.exp (η.1 e) + (g₀.comp (nearId η.2)).δ := by
  simp only [Mobius.comp, nearId]
  fun_prop

omit [Fintype ι] in
theorem continuous_num (e : ι) : Continuous fun η : (ι → ℝ) × (Fin 3 → ℝ) =>
    (g₀.comp (nearId η.2)).α * Real.exp (η.1 e) + (g₀.comp (nearId η.2)).β := by
  simp only [Mobius.comp, nearId]
  fun_prop

theorem eventually_admissible (h : AdmissiblePair g₀ y₀) : ∀ᶠ η in 𝓝 (chartBase y₀),
    AdmissiblePair (g₀.comp (nearId η.2)) fun e => Real.exp (η.1 e) := by
  have hbase : ∀ e, Real.exp ((chartBase y₀).1 e) = y₀ e := fun e => Real.exp_log (h.1 e)
  have hcomp : g₀.comp (nearId (chartBase y₀).2) = g₀ := comp_nearId_zero g₀
  have hsame := (Mobius.Carries.of_poleFree h.2.1 h.2.2.1 fun _ => rfl).same
  have hdet : ∀ᶠ η in 𝓝 (chartBase y₀), 0 < (g₀.comp (nearId η.2)).det := by
    have hc : Continuous fun η : (ι → ℝ) × (Fin 3 → ℝ) => (g₀.comp (nearId η.2)).det := by
      simp only [Mobius.comp, nearId, Mobius.det]
      fun_prop
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    change 0 < (g₀.comp (nearId (chartBase y₀).2)).det
    rw [hcomp]
    exact h.2.1
  have hden : ∀ᶠ η in 𝓝 (chartBase y₀), ∀ i j : ι, 0 < ((g₀.comp (nearId η.2)).γ * Real.exp (η.1 i) + (g₀.comp (nearId η.2)).δ) *
      ((g₀.comp (nearId η.2)).γ * Real.exp (η.1 j) + (g₀.comp (nearId η.2)).δ) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    refine ((continuous_den g₀ i).mul (continuous_den g₀ j)).continuousAt.eventually (lt_mem_nhds ?_)
    simp only [Pi.mul_apply, hcomp, hbase]
    exact hsame i j
  have heval : ∀ᶠ η in 𝓝 (chartBase y₀), ∀ i : ι, 0 < (g₀.comp (nearId η.2)).eval (Real.exp (η.1 i)) := by
    refine eventually_all.2 fun i => ?_
    have hc : ContinuousAt (fun η : (ι → ℝ) × (Fin 3 → ℝ) => (g₀.comp (nearId η.2)).eval (Real.exp (η.1 i))) (chartBase y₀) := by
      refine (continuous_num g₀ i).continuousAt.div (continuous_den g₀ i).continuousAt ?_
      rw [hcomp, hbase]
      exact h.den_ne i
    refine hc.eventually (lt_mem_nhds ?_)
    change 0 < (g₀.comp (nearId (chartBase y₀).2)).eval (Real.exp ((chartBase y₀).1 i))
    rw [hcomp, hbase]
    exact h.2.2.2 i
  filter_upwards [hdet, hden, heval] with η a1 a2 a3
  exact ⟨fun e => Real.exp_pos _, a1, Mobius.Carries.poleFree (Y := fun e => (g₀.comp (nearId η.2)).eval (Real.exp (η.1 e)))
    ⟨a1, a2, fun _ => rfl⟩, a3⟩
end Admissible

/-! ## The derivative -/

section Derivative
variable [Fintype ι] (vp vq : ι → ℝ) (g₀ : Mobius) (y₀ : ι → ℝ)

theorem differentiableAt_chart (h : AdmissiblePair g₀ y₀) : DifferentiableAt ℝ (chart vp vq g₀ y₀) (chartBase y₀) := by
  have hbase : ∀ e, Real.exp ((chartBase y₀).1 e) = y₀ e := fun e => Real.exp_log (h.1 e)
  have hcomp : g₀.comp (nearId (chartBase y₀).2) = g₀ := comp_nearId_zero g₀
  refine differentiableAt_euclidean.2 fun i => ?_
  rcases i with e | e
  · simp only [chart, whitenedMean, Sum.elim_inl, Real.log_exp]
    fun_prop
  · simp only [chart, whitenedMean, Sum.elim_inr]
    have hev : DifferentiableAt ℝ (fun η : (ι → ℝ) × (Fin 3 → ℝ) => (g₀.comp (nearId η.2)).eval (Real.exp (η.1 e)))
        (chartBase y₀) := by
      unfold Mobius.eval
      simp only [div_eq_mul_inv]
      refine DifferentiableAt.fun_mul ?_ (DifferentiableAt.fun_inv ?_ ?_)
      · simp only [Mobius.comp, nearId]
        fun_prop
      · simp only [Mobius.comp, nearId]
        fun_prop
      · rw [hcomp, hbase]
        exact h.den_ne e
    simp only [div_eq_mul_inv]
    exact ((hev.log (by rw [hcomp, hbase]; exact (h.2.2.2 e).ne')).sub_const _).mul_const _

theorem injective_fderiv_chart (h : AdmissiblePair g₀ y₀) (hvp : ∀ e, 0 < vp e) (hvq : ∀ e, 0 < vq e) (idx : Fin 3 → ι)
    (hidx : Function.Injective fun i => y₀ (idx i)) :
    Function.Injective (fderiv ℝ (chart vp vq g₀ y₀) (chartBase y₀)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨ξ, θ⟩ := v
  have hline : HasDerivAt (fun t : ℝ => chartBase y₀ + t • (ξ, θ)) (ξ, θ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ξ, θ)).const_add (chartBase y₀)
  have hcurve : HasDerivAt (fun t : ℝ => chart vp vq g₀ y₀ (chartBase y₀ + t • (ξ, θ))) 0 0 := by
    have := (differentiableAt_chart vp vq g₀ y₀ h).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    rwa [hv] at this
  have hcoord : ∀ i, HasDerivAt (fun t : ℝ => chart vp vq g₀ y₀ (chartBase y₀ + t • (ξ, θ)) i) 0 0 := fun i => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve
    simpa [Function.comp_def] using this
  have hξ : ξ = 0 := by
    funext e
    have h1 := hcoord (Sum.inl e)
    have h2 : HasDerivAt (fun t : ℝ => chart vp vq g₀ y₀ (chartBase y₀ + t • (ξ, θ)) (Sum.inl e))
        (ξ e / Real.sqrt (vp e)) 0 := by
      have h3 : (fun t : ℝ => chart vp vq g₀ y₀ (chartBase y₀ + t • (ξ, θ)) (Sum.inl e)) =
          fun t => t * ξ e / Real.sqrt (vp e) := by
        funext t
        simp [chart, whitenedMean, chartBase]
      rw [h3]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ e)).div_const (Real.sqrt (vp e))
    have h4 := h2.unique h1
    rw [div_eq_zero_iff] at h4
    exact h4.resolve_right (Real.sqrt_pos.2 (hvp e)).ne'
  subst hξ
  have hpoly : ∀ e, y₀ e * θ 0 + θ 1 - y₀ e * y₀ e * θ 2 = 0 := by
    intro e
    have hD := h.den_ne e
    have hN : g₀.α * y₀ e + g₀.β ≠ 0 := fun h0 => (h.2.2.2 e).ne' (by rw [Mobius.eval, h0, zero_div])
    have h1 := hcoord (Sum.inr e)
    let N : ℝ → ℝ := fun t => (g₀.α * (1 + t * θ 0) + g₀.β * (t * θ 2)) * y₀ e + (g₀.α * (t * θ 1) + g₀.β)
    let D : ℝ → ℝ := fun t => (g₀.γ * (1 + t * θ 0) + g₀.δ * (t * θ 2)) * y₀ e + (g₀.γ * (t * θ 1) + g₀.δ)
    have h3 : (fun t : ℝ => chart vp vq g₀ y₀ (chartBase y₀ + t • ((0 : ι → ℝ), θ)) (Sum.inr e)) =
        fun t => (Real.log (N t / D t) - Real.log (g₀.eval (y₀ e))) / Real.sqrt (vq e) := by
      funext t
      simp [chart, whitenedMean, chartBase, Mobius.eval, Mobius.comp, nearId, Real.exp_log (h.1 e), N, D]
    have hid := hasDerivAt_id (0 : ℝ)
    have hN' : HasDerivAt N ((g₀.α * θ 0 + g₀.β * θ 2) * y₀ e + g₀.α * θ 1) 0 := by
      have := ((((((hid.mul_const (θ 0)).const_add 1).const_mul g₀.α).fun_add
        ((hid.mul_const (θ 2)).const_mul g₀.β)).mul_const (y₀ e))).fun_add
        (((hid.mul_const (θ 1)).const_mul g₀.α).add_const g₀.β)
      simpa [N] using this
    have hD' : HasDerivAt D ((g₀.γ * θ 0 + g₀.δ * θ 2) * y₀ e + g₀.γ * θ 1) 0 := by
      have := ((((((hid.mul_const (θ 0)).const_add 1).const_mul g₀.γ).fun_add
        ((hid.mul_const (θ 2)).const_mul g₀.δ)).mul_const (y₀ e))).fun_add
        (((hid.mul_const (θ 1)).const_mul g₀.γ).add_const g₀.δ)
      simpa [D] using this
    have hN0 : N 0 = g₀.α * y₀ e + g₀.β := by simp [N]
    have hD0 : D 0 = g₀.γ * y₀ e + g₀.δ := by simp [D]
    have h2 := (((hN'.fun_div hD' (by rw [hD0]; exact hD)).log
      (by rw [hN0, hD0]; exact div_ne_zero hN hD)).sub_const (Real.log (g₀.eval (y₀ e)))).div_const (Real.sqrt (vq e))
    rw [h3] at h1
    have h4 := h2.unique h1
    rw [hN0, hD0, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff] at h4
    have h5 := ((h4.resolve_right (Real.sqrt_pos.2 (hvq e)).ne').resolve_right (div_ne_zero hN hD)).resolve_right
      (pow_ne_zero 2 hD)
    have h6 : g₀.det * (y₀ e * θ 0 + θ 1 - y₀ e * y₀ e * θ 2) = 0 := by
      unfold Mobius.det
      linear_combination h5
    exact (mul_eq_zero.1 h6).resolve_left h.2.1.ne'
  have hθ : θ = 0 := Matrix.eq_zero_of_mulVec_eq_zero (sampleMatrix_det_ne_zero _ hidx)
    (funext fun i => by rw [sampleMatrix_mulVec]; exact hpoly (idx i))
  rw [hθ]
  rfl
end Derivative

/-! ## Whitened means of small norm lie in the chart -/

section Localisation
variable [Fintype ι] (vp vq : ι → ℝ) (g₀ : Mobius) (y₀ : ι → ℝ)

/-- If `g₀⁻¹ ∘ g` has the coefficients `(A, B, C, D)` with `D ≠ 0`, then `g₀ ∘ (A/D, B/D, C/D, 1)` has the same values as `g`. -/
theorem eval_comp_nearId (g : Mobius) (hdet : g₀.det ≠ 0) (hD : (g₀.inv.comp g).δ ≠ 0) (θ : Fin 3 → ℝ)
    (h0 : 1 + θ 0 = (g₀.inv.comp g).α / (g₀.inv.comp g).δ) (h1 : θ 1 = (g₀.inv.comp g).β / (g₀.inv.comp g).δ)
    (h2 : θ 2 = (g₀.inv.comp g).γ / (g₀.inv.comp g).δ) (x : ℝ) : (g₀.comp (nearId θ)).eval x = g.eval x := by
  have hc : g₀.det / (g₀.inv.comp g).δ ≠ 0 := div_ne_zero hdet hD
  have hnum : (g₀.comp (nearId θ)).α * x + (g₀.comp (nearId θ)).β =
      g₀.det / (g₀.inv.comp g).δ * (g.α * x + g.β) := by
    simp only [Mobius.comp, nearId, h0, h1, h2] at hD ⊢
    field_simp
    simp only [Mobius.inv, Mobius.det]
    ring
  have hden : (g₀.comp (nearId θ)).γ * x + (g₀.comp (nearId θ)).δ =
      g₀.det / (g₀.inv.comp g).δ * (g.γ * x + g.δ) := by
    simp only [Mobius.comp, nearId, h0, h1, h2] at hD ⊢
    field_simp
    simp only [Mobius.inv, Mobius.det]
    ring
  rw [Mobius.eval, hnum, hden, mul_div_mul_left _ _ hc]
  rfl

theorem tendsto_of_scaled {P : Type*} {F : Filter P} {f : P → ℝ} {c s : ℝ} (hs : s ≠ 0)
    (h : Tendsto (fun p => (f p - c) / s) F (𝓝 0)) : Tendsto f F (𝓝 c) := by
  have := (h.mul_const s).add_const c
  rw [zero_mul, zero_add] at this
  refine this.congr fun p => ?_
  rw [div_mul_cancel₀ _ hs, sub_add_cancel]

theorem exists_chart_of_small (h : AdmissiblePair g₀ y₀) (hvp : ∀ e, 0 < vp e) (hvq : ∀ e, 0 < vq e) (idx : Fin 3 → ι)
    (hidx : Function.Injective fun i => y₀ (idx i)) (U : Set ((ι → ℝ) × (Fin 3 → ℝ))) (hU : U ∈ 𝓝 (chartBase y₀)) :
    ∃ r > 0, ∀ s ∈ whitenedSet vp vq g₀ y₀, ‖s‖ ≤ r → ∃ η ∈ U, s = chart vp vq g₀ y₀ η := by
  let mean : Mobius × (ι → ℝ) → EuclideanSpace ℝ (ι ⊕ ι) := fun p => whitenedMean vp vq g₀ y₀ p.1 p.2
  let F : Filter (Mobius × (ι → ℝ)) := comap mean (𝓝 0) ⊓ 𝓟 {p | AdmissiblePair p.1 p.2}
  have hmean : Tendsto mean F (𝓝 0) := tendsto_comap.mono_left inf_le_left
  have hadm : ∀ᶠ p in F, AdmissiblePair p.1 p.2 := mem_inf_of_right (mem_principal_self _)
  have hcoord : ∀ i, Tendsto (fun p => mean p i) F (𝓝 0) := fun i => by
    have := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (0 : EuclideanSpace ℝ (ι ⊕ ι))).comp hmean
    simpa [Function.comp_def] using this
  have hlog : ∀ e, Tendsto (fun p : Mobius × (ι → ℝ) => Real.log (p.2 e)) F (𝓝 (Real.log (y₀ e))) := fun e =>
    tendsto_of_scaled (Real.sqrt_pos.2 (hvp e)).ne' (hcoord (Sum.inl e))
  have hlog' : ∀ e, Tendsto (fun p : Mobius × (ι → ℝ) => Real.log (p.1.eval (p.2 e))) F (𝓝 (Real.log (g₀.eval (y₀ e)))) :=
    fun e => tendsto_of_scaled (Real.sqrt_pos.2 (hvq e)).ne' (hcoord (Sum.inr e))
  have hy : ∀ e, Tendsto (fun p : Mobius × (ι → ℝ) => p.2 e) F (𝓝 (y₀ e)) := fun e => by
    have := (Real.continuous_exp.tendsto _).comp (hlog e)
    rw [Real.exp_log (h.1 e)] at this
    refine this.congr' ?_
    filter_upwards [hadm] with p hp
    exact Real.exp_log (hp.1 e)
  have hv : ∀ e, Tendsto (fun p : Mobius × (ι → ℝ) => p.1.eval (p.2 e)) F (𝓝 (g₀.eval (y₀ e))) := fun e => by
    have := (Real.continuous_exp.tendsto _).comp (hlog' e)
    rw [Real.exp_log (h.2.2.2 e)] at this
    refine this.congr' ?_
    filter_upwards [hadm] with p hp
    exact Real.exp_log (hp.2.2.2 e)
  have hden0 : ∀ e, g₀.inv.den (g₀.eval (y₀ e)) ≠ 0 := fun e => by
    rw [Mobius.den_inv_eval _ _ (h.den_ne e)]
    exact div_ne_zero h.2.1.ne' (h.den_ne e)
  have hdenc : ∀ e, Tendsto (fun p : Mobius × (ι → ℝ) => g₀.inv.den (p.1.eval (p.2 e))) F
      (𝓝 (g₀.inv.den (g₀.eval (y₀ e)))) := fun e => ((hv e).const_mul _).add_const _
  have hden : ∀ᶠ p in F, ∀ e, g₀.inv.den (p.1.eval (p.2 e)) ≠ 0 :=
    eventually_all.2 fun e => (hdenc e).eventually_ne (hden0 e)
  let k : Mobius × (ι → ℝ) → Fin 3 → ℝ := fun p i => g₀.inv.eval (p.1.eval (p.2 (idx i)))
  let a : Mobius × (ι → ℝ) → Fin 3 → ℝ := fun p i => p.2 (idx i)
  let a₀ : Fin 3 → ℝ := fun i => y₀ (idx i)
  have ha : Tendsto a F (𝓝 a₀) := tendsto_pi_nhds.2 fun i => hy (idx i)
  have hk : Tendsto k F (𝓝 a₀) := tendsto_pi_nhds.2 fun i => by
    have := (((hv (idx i)).const_mul g₀.inv.α).add_const g₀.inv.β).div (hdenc (idx i)) (hden0 (idx i))
    have h2 := Mobius.inv_eval g₀ (y₀ (idx i)) h.2.1.ne' (h.den_ne (idx i))
    rw [show a₀ i = g₀.inv.eval (g₀.eval (y₀ (idx i))) from h2.symm]
    exact this
  have hM : Tendsto (fun p => sampleMatrix (a p) (k p)) F (𝓝 (sampleMatrix a₀ a₀)) :=
    (continuous_sampleMatrix.tendsto (a₀, a₀)).comp (ha.prodMk_nhds hk)
  have hM0 : (sampleMatrix a₀ a₀).det ≠ 0 := sampleMatrix_det_ne_zero a₀ hidx
  have hdetM : ∀ᶠ p in F, (sampleMatrix (a p) (k p)).det ≠ 0 :=
    ((continuous_id.matrix_det.tendsto _).comp hM).eventually_ne hM0
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  have hinv : Tendsto (fun p => (sampleMatrix (a p) (k p))⁻¹ *ᵥ k p) F (𝓝 e₀) := by
    have h1 : ContinuousAt Inv.inv (sampleMatrix a₀ a₀) := continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hM0)
    have h2 := ((continuous_fst.matrix_mulVec continuous_snd).tendsto ((sampleMatrix a₀ a₀)⁻¹, a₀)).comp
      ((h1.tendsto.comp hM).prodMk_nhds hk)
    have h3 : a₀ = sampleMatrix a₀ a₀ *ᵥ e₀ := funext fun i => by
      rw [sampleMatrix_mulVec]
      simp [e₀]
    have h4 : (sampleMatrix a₀ a₀)⁻¹ *ᵥ a₀ = e₀ := inv_mulVec_of_eq hM0 h3.symm
    simp only at h2
    rw [h4] at h2
    exact h2
  let point : Mobius × (ι → ℝ) → (ι → ℝ) × (Fin 3 → ℝ) := fun p =>
    (fun e => Real.log (p.2 e), (sampleMatrix (a p) (k p))⁻¹ *ᵥ k p - e₀)
  have hpoint : Tendsto point F (𝓝 (chartBase y₀)) := by
    refine (tendsto_pi_nhds.2 hlog).prodMk_nhds ?_
    have := hinv.sub_const e₀
    rwa [sub_self] at this
  have heq : ∀ᶠ p in F, mean p = chart vp vq g₀ y₀ (point p) := by
    filter_upwards [hadm, hden, hdetM] with p hp hdp hMp
    obtain ⟨g, y⟩ := p
    have hgden : ∀ e, g.den (y e) ≠ 0 := fun e => hp.den_ne e
    have hrel : ∀ e, y e * (g₀.inv.comp g).α + (g₀.inv.comp g).β -
        y e * g₀.inv.eval (g.eval (y e)) * (g₀.inv.comp g).γ = (g₀.inv.comp g).δ * g₀.inv.eval (g.eval (y e)) := fun e => by
      have h1 : (g₀.inv.comp g).den (y e) ≠ 0 := by
        rw [Mobius.den_comp _ _ _ (hgden e)]
        exact mul_ne_zero (hdp e) (hgden e)
      have h2 := Mobius.eval_comp g₀.inv g (y e) (hgden e)
      have h3 : g₀.inv.eval (g.eval (y e)) * ((g₀.inv.comp g).γ * y e + (g₀.inv.comp g).δ) =
          (g₀.inv.comp g).α * y e + (g₀.inv.comp g).β := by
        rw [← h2]
        exact div_mul_cancel₀ _ h1
      linear_combination -h3
    have hvec : sampleMatrix (a (g, y)) (k (g, y)) *ᵥ ![(g₀.inv.comp g).α, (g₀.inv.comp g).β, (g₀.inv.comp g).γ] =
        (g₀.inv.comp g).δ • k (g, y) := funext fun i => by
      rw [sampleMatrix_mulVec]
      exact hrel (idx i)
    have hdetc : (g₀.inv.comp g).det ≠ 0 := by
      rw [Mobius.comp_det, Mobius.inv_det]
      exact (mul_pos h.2.1 hp.2.1).ne'
    have hD : (g₀.inv.comp g).δ ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at hvec
      have h1 := Matrix.eq_zero_of_mulVec_eq_zero hMp hvec
      have h2 : (g₀.inv.comp g).β = 0 := congrFun h1 1
      exact hdetc (by rw [Mobius.det, h0, h2]; ring)
    have hsol : (sampleMatrix (a (g, y)) (k (g, y)))⁻¹ *ᵥ k (g, y) =
        (g₀.inv.comp g).δ⁻¹ • ![(g₀.inv.comp g).α, (g₀.inv.comp g).β, (g₀.inv.comp g).γ] :=
      inv_mulVec_of_eq hMp (by rw [Matrix.mulVec_smul, hvec, smul_smul, inv_mul_cancel₀ hD, one_smul])
    have hθ : (point (g, y)).2 = (g₀.inv.comp g).δ⁻¹ • ![(g₀.inv.comp g).α, (g₀.inv.comp g).β, (g₀.inv.comp g).γ] - e₀ := by
      rw [← hsol]
    have hval : ∀ x, (g₀.comp (nearId (point (g, y)).2)).eval x = g.eval x :=
      eval_comp_nearId g₀ g h.2.1.ne' hD _ (by rw [hθ]; simp [e₀, div_eq_inv_mul]) (by rw [hθ]; simp [e₀, div_eq_inv_mul])
        (by rw [hθ]; simp [e₀, div_eq_inv_mul])
    have hexp : ∀ e, Real.exp ((point (g, y)).1 e) = y e := fun e => Real.exp_log (hp.1 e)
    change whitenedMean vp vq g₀ y₀ g y = whitenedMean vp vq g₀ y₀ _ _
    unfold whitenedMean
    simp only [hval, hexp]
  have hall : ∀ᶠ p in F, point p ∈ U ∧ mean p = chart vp vq g₀ y₀ (point p) := (hpoint.eventually hU).and heq
  rw [eventually_inf_principal, eventually_comap, Metric.eventually_nhds_iff] at hall
  obtain ⟨r, hr, hall⟩ := hall
  refine ⟨r / 2, by positivity, ?_⟩
  rintro s ⟨g, y, hgy, rfl⟩ hs
  obtain ⟨h1, h2⟩ := hall (y := mean (g, y)) (by rw [dist_zero_right]; exact hs.trans_lt (by linarith)) (g, y) rfl hgy
  exact ⟨_, h1, h2⟩
end Localisation

end EnhancerChannels
