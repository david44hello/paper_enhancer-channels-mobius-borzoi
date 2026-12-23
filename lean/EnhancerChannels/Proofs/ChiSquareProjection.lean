-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith

/-! # Theorem 4A: the squared distance of a standard Gaussian vector to a subspace is chi-square -/

@[expose] public section

namespace EnhancerChannels

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-- The coordinates of a standard Gaussian vector in an orthonormal basis of a subspace are standard Gaussian. -/
theorem stdGaussian_map_coordinates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (W : Submodule ℝ E) {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ W) :
    (stdGaussian E).map (fun x => b.repr (W.orthogonalProjectionOnto x)) = stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  have hc : Continuous fun x : E => b.repr (W.orthogonalProjectionOnto x) := by fun_prop
  have : IsProbabilityMeasure ((stdGaussian E).map fun x => b.repr (W.orthogonalProjectionOnto x)) :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map hc.measurable.aemeasurable (by fun_prop)]
  have hin : ∀ x : E, ⟪b.repr (W.orthogonalProjectionOnto x), t⟫ = ⟪x, ((b.repr.symm t : W) : E)⟫ := fun x => by
    rw [← W.inner_orthogonalProjectionOnto_eq_of_mem_right, ← b.repr.inner_map_map, b.repr.apply_symm_apply]
  simp_rw [hin]
  have hnorm : ‖((b.repr.symm t : W) : E)‖ = ‖t‖ := b.repr.symm.norm_map t
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, hnorm]

/-- For a subspace `V` of codimension `k` and a vector `z` of independent standard normal variables, the squared distance
of `z` to `V` has the chi-square law with `k` degrees of freedom. -/
theorem map_infDist_sq_eq_chiSquare {J : Type*} [Fintype J] (V : Submodule ℝ (EuclideanSpace ℝ J)) (k : ℕ)
    (hk : Module.finrank ℝ V + k = Fintype.card J) :
    (Measure.pi fun _ : J => gaussianReal 0 1).map
      (fun z => Metric.infDist (WithLp.toLp 2 z) (V : Set (EuclideanSpace ℝ J)) ^ 2) = chiSquare k := by
  have hW : Module.finrank ℝ Vᗮ = k := V.finrank_add_finrank_orthogonal' (by rw [hk, finrank_euclideanSpace])
  let b : OrthonormalBasis (Fin k) ℝ Vᗮ := (stdOrthonormalBasis ℝ Vᗮ).reindex (finCongr hW)
  have hdist : ∀ x : EuclideanSpace ℝ J, Metric.infDist x (V : Set (EuclideanSpace ℝ J)) ^ 2 =
      ‖b.repr (Vᗮ.orthogonalProjectionOnto x)‖ ^ 2 := fun x => by
    rw [b.repr.norm_map, ← V.dist_starProjection_eq_infDist, dist_eq_norm, ← V.starProjection_orthogonal_val]
    rfl
  have hc : Continuous fun x : EuclideanSpace ℝ J => b.repr (Vᗮ.orthogonalProjectionOnto x) := by fun_prop
  have h1 : (fun z : J → ℝ => Metric.infDist (WithLp.toLp 2 z) (V : Set (EuclideanSpace ℝ J)) ^ 2) =
      (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 2) ∘ (fun x => b.repr (Vᗮ.orthogonalProjectionOnto x)) ∘
        (WithLp.toLp 2 : (J → ℝ) → EuclideanSpace ℝ J) := funext fun z => hdist _
  have h2 : (fun z : Fin k → ℝ => ∑ i, z i ^ 2) =
      (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 2) ∘ (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) :=
    funext fun z => by simp [EuclideanSpace.real_norm_sq_eq]
  have hn : Measurable fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 2 := by fun_prop
  rw [chiSquare, h1, h2, ← Measure.map_map hn (hc.measurable.comp (by fun_prop)),
    ← Measure.map_map hc.measurable (by fun_prop), map_pi_eq_stdGaussian, stdGaussian_map_coordinates,
    ← Measure.map_map hn (by fun_prop), map_pi_eq_stdGaussian]

end EnhancerChannels
