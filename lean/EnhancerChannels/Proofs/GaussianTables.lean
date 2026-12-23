-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! # Theorem 4B: Gaussian tables, their densities, and what a test can do -/

@[expose] public section

namespace EnhancerChannels

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ## Densities -/

/-- A product of measures with densities has the product density. -/
theorem pi_withDensity_ofReal {I : Type*} [Fintype I] {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (f : ∀ i, X i → ℝ) (hf0 : ∀ i x, 0 ≤ f i x)
    (hfi : ∀ i, Integrable (f i) (μ i)) [∀ i, SigmaFinite ((μ i).withDensity fun x => ENNReal.ofReal (f i x))] :
    Measure.pi (fun i => (μ i).withDensity fun x => ENNReal.ofReal (f i x)) =
      (Measure.pi μ).withDensity fun x => ENNReal.ofReal (∏ i, f i (x i)) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  have hint : Integrable (fun x : ∀ i, X i => ∏ i, f i (x i)) (Measure.pi μ) := Integrable.fintype_prod_dep hfi
  have h0 : ∀ x : ∀ i, X i, 0 ≤ ∏ i, f i (x i) := fun x => Finset.prod_nonneg fun i _ => hf0 i _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hint.restrict (Filter.Eventually.of_forall h0),
    ← integral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : ∀ i, X i => ∏ i, f i (x i)) =
      fun x => ∏ i, (s i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_pi] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind, integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ =>
    integral_nonneg fun x => Set.indicator_nonneg (fun y _ => hf0 i y) x]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator (hs i), withDensity_apply _ (hs i),
    ofReal_integral_eq_lintegral_ofReal (hfi i).restrict (Filter.Eventually.of_forall (hf0 i))]

/-- The density of `N(m + a, v)` with respect to `N(m, v)`. -/
noncomputable def tiltOne (v : ℝ) (m a x : ℝ) : ℝ := Real.exp (a * (x - m) / v - a ^ 2 / (2 * v))

theorem gaussianReal_add_eq (m a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal (m + a) v = (gaussianReal m v).withDensity fun x => ENNReal.ofReal (tiltOne v m a x) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF m v) (by unfold tiltOne; fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, tiltOne]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem integrable_of_withDensity {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ}
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h : ν = μ.withDensity fun x => ENNReal.ofReal (f x)) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)]
  have : ν Set.univ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by rw [h, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← this]
  exact measure_lt_top ν _

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The law of a table with independent entries `N(L e p, v)`. -/
noncomputable def tableLaw (v : ℝ≥0) (L : ι → κ → ℝ) : Measure (ι → κ → ℝ) :=
  Measure.pi fun e => Measure.pi fun p => gaussianReal (L e p) v

instance (v : ℝ≥0) (L : ι → κ → ℝ) : IsProbabilityMeasure (tableLaw v L) := by
  unfold tableLaw
  infer_instance

theorem observationLaw_eq (σ : ℝ) (B : ℕ) (L : ι → κ → ℝ) :
    observationLaw σ B L = tableLaw (Real.toNNReal (σ ^ 2 / B)) L := rfl

/-- The density of the table with mean `L + a` with respect to the one with mean `L`. -/
noncomputable def tilt (v : ℝ) (L a x : ι → κ → ℝ) : ℝ := ∏ e, ∏ p, tiltOne v (L e p) (a e p) (x e p)

/-- The inner product of two tables. -/
def tableInner (a b : ι → κ → ℝ) : ℝ := ∑ e, ∑ p, a e p * b e p

theorem tilt_nonneg (v : ℝ) (L a x : ι → κ → ℝ) : 0 ≤ tilt v L a x :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le

theorem measurable_tilt (v : ℝ) (L a : ι → κ → ℝ) : Measurable (tilt v L a) := by
  unfold tilt tiltOne
  fun_prop

theorem tableLaw_add {v : ℝ≥0} (hv : v ≠ 0) (L a : ι → κ → ℝ) :
    tableLaw v (L + a) = (tableLaw v L).withDensity fun x => ENNReal.ofReal (tilt v L a x) := by
  have h1 (e : ι) (p : κ) : Integrable (tiltOne v (L e p) (a e p)) (gaussianReal (L e p) v) :=
    integrable_of_withDensity (by unfold tiltOne; fun_prop) (fun x => (Real.exp_pos _).le) (gaussianReal_add_eq _ _ hv)
  have hrow (e : ι) : Measure.pi (fun p => gaussianReal (L e p + a e p) v) =
      (Measure.pi fun p => gaussianReal (L e p) v).withDensity
        fun y => ENNReal.ofReal (∏ p, tiltOne v (L e p) (a e p) (y p)) := by
    have hs (p : κ) : SigmaFinite ((gaussianReal (L e p) v).withDensity
        fun x => ENNReal.ofReal (tiltOne v (L e p) (a e p) x)) := by
      rw [← gaussianReal_add_eq _ _ hv]
      infer_instance
    rw [← pi_withDensity_ofReal (fun p => gaussianReal (L e p) v) (fun p => tiltOne v (L e p) (a e p))
      (fun p x => (Real.exp_pos _).le) (h1 e)]
    congr 1
    funext p
    exact gaussianReal_add_eq _ _ hv
  unfold tableLaw tilt
  have hs (e : ι) : SigmaFinite ((Measure.pi fun p => gaussianReal (L e p) v).withDensity
      fun y => ENNReal.ofReal (∏ p, tiltOne v (L e p) (a e p) (y p))) := by
    rw [← hrow e]
    infer_instance
  rw [← pi_withDensity_ofReal (fun e => Measure.pi fun p => gaussianReal (L e p) v)
    (fun e y => ∏ p, tiltOne v (L e p) (a e p) (y p)) (fun e y => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    fun e => Integrable.fintype_prod_dep (h1 e)]
  congr 1
  funext e
  exact hrow e

theorem integrable_tilt {v : ℝ≥0} (hv : v ≠ 0) (L a : ι → κ → ℝ) : Integrable (tilt v L a) (tableLaw v L) :=
  integrable_of_withDensity (measurable_tilt _ _ _) (tilt_nonneg _ _ _) (tableLaw_add hv L a)

theorem integral_tableLaw_add {v : ℝ≥0} (hv : v ≠ 0) (L a : ι → κ → ℝ) (φ : (ι → κ → ℝ) → ℝ) :
    ∫ x, φ x ∂(tableLaw v (L + a)) = ∫ x, tilt v L a x * φ x ∂(tableLaw v L) := by
  rw [tableLaw_add hv, integral_withDensity_eq_integral_toReal_smul (measurable_tilt _ _ _).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (tilt_nonneg _ _ _ _), smul_eq_mul]

theorem integral_tilt {v : ℝ≥0} (hv : v ≠ 0) (L a : ι → κ → ℝ) : ∫ x, tilt v L a x ∂(tableLaw v L) = 1 := by
  have h := integral_tableLaw_add hv L a fun _ => 1
  simpa using h.symm

theorem tilt_mul (v : ℝ) (hv : v ≠ 0) (L a b x : ι → κ → ℝ) :
    tilt v L a x * tilt v L b x = Real.exp (tableInner a b / v) * tilt v L (a + b) x := by
  unfold tilt tableInner tiltOne
  rw [Finset.sum_div, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Finset.sum_div, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Pi.add_apply]
  field_simp
  ring

theorem integrable_tilt_mul {v : ℝ≥0} (hv : v ≠ 0) (L a b : ι → κ → ℝ) :
    Integrable (fun x => tilt v L a x * tilt v L b x) (tableLaw v L) := by
  simp only [tilt_mul (v : ℝ) (by exact_mod_cast hv)]
  exact (integrable_tilt hv L (a + b)).const_mul _

theorem integral_tilt_mul {v : ℝ≥0} (hv : v ≠ 0) (L a b : ι → κ → ℝ) :
    ∫ x, tilt v L a x * tilt v L b x ∂(tableLaw v L) = Real.exp (tableInner a b / v) := by
  simp only [tilt_mul (v : ℝ) (by exact_mod_cast hv)]
  rw [integral_const_mul, integral_tilt hv, mul_one]

/-! ## Tails -/

theorem gaussian_tail (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    (gaussianReal m v).real {x | s ≤ |x - m|} ≤ 2 * Real.exp (-s ^ 2 / (2 * v)) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hup : (gaussianReal m v).real {x | m + s ≤ id x} ≤ Real.exp (-s ^ 2 / (2 * v)) := by
    refine (measure_ge_le_exp_mul_mgf (X := id) (m + s) (t := s / v) (by positivity)
      (integrable_exp_mul_gaussianReal _)).trans (le_of_eq ?_)
    rw [mgf_id_gaussianReal, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hdown : (gaussianReal m v).real {x | id x ≤ m - s} ≤ Real.exp (-s ^ 2 / (2 * v)) := by
    refine (measure_le_le_exp_mul_mgf (X := id) (m - s) (t := -(s / v)) (by simp only [Left.neg_nonpos_iff]; positivity)
      (integrable_exp_mul_gaussianReal _)).trans (le_of_eq ?_)
    rw [mgf_id_gaussianReal, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hsub : {x : ℝ | s ≤ |x - m|} ⊆ {x | m + s ≤ id x} ∪ {x | id x ≤ m - s} := by
    intro x hx
    rcases le_abs.1 (show s ≤ |x - m| from hx) with h | h
    · left
      change m + s ≤ x
      linarith
    · right
      change x ≤ m - s
      linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- The event that some entry is off by at least `s`. -/
theorem table_tail {v : ℝ≥0} (hv : v ≠ 0) (L : ι → κ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (tableLaw v L).real {x | ∃ e p, s ≤ |x e p - L e p|} ≤
      Fintype.card ι * Fintype.card κ * (2 * Real.exp (-s ^ 2 / (2 * v))) := by
  have hone (e : ι) (p : κ) : (tableLaw v L).real {x | s ≤ |x e p - L e p|} ≤ 2 * Real.exp (-s ^ 2 / (2 * v)) := by
    have h1 : MeasurePreserving (fun x : ι → κ → ℝ => x e p) (tableLaw v L) (gaussianReal (L e p) v) :=
      (measurePreserving_eval (fun p => gaussianReal (L e p) v) p).comp
        (measurePreserving_eval (fun e => Measure.pi fun p => gaussianReal (L e p) v) e)
    have hm : MeasurableSet {y : ℝ | s ≤ |y - L e p|} := measurableSet_le measurable_const (by fun_prop)
    have h2 := h1.measureReal_preimage hm.nullMeasurableSet
    refine le_of_eq_of_le ?_ (gaussian_tail (L e p) hv hs)
    exact h2
  have hset : {x : ι → κ → ℝ | ∃ e p, s ≤ |x e p - L e p|} = ⋃ e, ⋃ p, {x | s ≤ |x e p - L e p|} := by
    ext x
    simp
  rw [hset]
  calc _ ≤ ∑ e, (tableLaw v L).real (⋃ p, {x | s ≤ |x e p - L e p|}) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ e : ι, ∑ p : κ, 2 * Real.exp (-s ^ 2 / (2 * v)) :=
        Finset.sum_le_sum fun e _ => (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun p _ => hone e p)
    _ = _ := by simp [mul_assoc]

/-! ## What a test can do -/

/-- A rejection region that decides correctly whenever every entry is off by less than `s` gives a test. -/
theorem hasTest_of_region {σ : ℝ} {B : ℕ} (hσ : 0 < σ) (hB : 1 ≤ B) {H₀ H₁ : Set (ι → κ → ℝ)} {α s : ℝ} (hs : 0 ≤ s)
    (hα : Fintype.card ι * Fintype.card κ * (2 * Real.exp (-s ^ 2 / (2 * (σ ^ 2 / B)))) ≤ α)
    {R : Set (ι → κ → ℝ)} (hR : MeasurableSet R)
    (h₀ : ∀ L ∈ H₀, ∀ x, (∀ e p, |x e p - L e p| < s) → x ∉ R)
    (h₁ : ∀ L ∈ H₁, ∀ x, (∀ e p, |x e p - L e p| < s) → x ∈ R) : HasTest σ B H₀ H₁ α := by
  classical
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hv0 : 0 < σ ^ 2 / (B : ℝ) := by positivity
  set v := Real.toNNReal (σ ^ 2 / B) with hvdef
  have hv : v ≠ 0 := (Real.toNNReal_pos.2 hv0).ne'
  have hvc : (v : ℝ) = σ ^ 2 / B := Real.coe_toNNReal _ hv0.le
  have htail (L : ι → κ → ℝ) : (tableLaw v L).real {x | ∃ e p, s ≤ |x e p - L e p|} ≤ α := by
    have := table_tail hv L hs
    rw [hvc] at this
    exact this.trans hα
  refine ⟨R.indicator 1, measurable_one.indicator hR, fun x => ?_, fun L hL => ?_, fun L hL => ?_⟩
  · by_cases hx : x ∈ R <;> simp [hx]
  · rw [observationLaw_eq, integral_indicator_one hR]
    refine (measureReal_mono fun x hx => ?_).trans (htail L)
    by_contra hn
    exact h₀ L hL x (by simpa using hn) hx
  · have he : (fun x => 1 - R.indicator (1 : (ι → κ → ℝ) → ℝ) x) = Rᶜ.indicator 1 := by
      funext x
      by_cases hx : x ∈ R <;> simp [hx]
    rw [observationLaw_eq, he, integral_indicator_one hR.compl]
    refine (measureReal_mono fun x hx => ?_).trans (htail L)
    by_contra hn
    exact hx (h₁ L hL x (by simpa using hn))

/-- `∫ φ (f̄ - 1)` for the average `f̄` of densities is at most `1/4 + χ²`, with either sign. -/
theorem mixture_bound {v : ℝ≥0} (hv : v ≠ 0) (L : ι → κ → ℝ) {J : Type*} [Fintype J] [Nonempty J] (a : J → ι → κ → ℝ)
    {φ : (ι → κ → ℝ) → ℝ} (hφm : Measurable φ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    |(∑ j, ∫ x, φ x ∂(tableLaw v (L + a j))) / Fintype.card J - ∫ x, φ x ∂(tableLaw v L)| ≤
      1 / 4 + ((∑ i, ∑ j, Real.exp (tableInner (a i) (a j) / v)) / Fintype.card J ^ 2 - 1) := by
  set N : ℝ := (Fintype.card J : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  set P := tableLaw v L
  let g : (ι → κ → ℝ) → ℝ := fun x => (∑ j, tilt v L (a j) x) / N - 1
  have hφi : Integrable φ P := Integrable.of_bound hφm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ x).1]; exact (hφ x).2)
  have htφ (j : J) : Integrable (fun x => tilt v L (a j) x * φ x) P :=
    (integrable_tilt hv L (a j)).mul_bdd (c := 1) hφm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ x).1]; exact (hφ x).2)
  have hsum : Integrable (fun x => ∑ j, tilt v L (a j) x) P := integrable_finsetSum _ fun j _ => integrable_tilt hv L (a j)
  have hsq (x : ι → κ → ℝ) : g x ^ 2 = (∑ i, ∑ j, tilt v L (a i) x * tilt v L (a j) x) / N ^ 2 -
      2 * ((∑ j, tilt v L (a j) x) / N) + 1 := by
    have : (∑ i, ∑ j, tilt v L (a i) x * tilt v L (a j) x) = (∑ j, tilt v L (a j) x) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
    rw [this]
    simp only [g]
    ring
  have hdd : Integrable (fun x => ∑ i, ∑ j, tilt v L (a i) x * tilt v L (a j) x) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_tilt_mul hv L (a i) (a j)
  have hgi : Integrable (fun x => g x ^ 2) P := by
    simp only [hsq]
    exact ((hdd.div_const _).sub ((hsum.div_const _).const_mul 2)).add (integrable_const _)
  have hgint : ∫ x, g x ^ 2 ∂P = (∑ i, ∑ j, Real.exp (tableInner (a i) (a j) / v)) / N ^ 2 - 1 := by
    simp only [hsq]
    have e1 : ∫ x, ∑ i, ∑ j, tilt v L (a i) x * tilt v L (a j) x ∂P =
        ∑ i, ∑ j, Real.exp (tableInner (a i) (a j) / v) := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_tilt_mul hv L (a i) (a j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => integrable_tilt_mul hv L (a i) (a j)]
      exact Finset.sum_congr rfl fun j _ => integral_tilt_mul hv L (a i) (a j)
    have e2 : ∫ x, ∑ j, tilt v L (a j) x ∂P = N := by
      rw [integral_finsetSum _ fun j _ => integrable_tilt hv L (a j)]
      simp only [integral_tilt hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hN]
    have hi : Integrable (fun x => (∑ i, ∑ j, tilt v L (a i) x * tilt v L (a j) x) / N ^ 2 -
        2 * ((∑ j, tilt v L (a j) x) / N)) P := (hdd.div_const _).sub ((hsum.div_const _).const_mul 2)
    rw [integral_add hi (integrable_const _),
      integral_sub (hdd.div_const _) ((hsum.div_const _).const_mul 2), integral_div, integral_const_mul, integral_div,
      e1, e2, div_self hN0.ne']
    simp
    ring
  have hdiff : (∑ j, ∫ x, φ x ∂(tableLaw v (L + a j))) / N - ∫ x, φ x ∂P = ∫ x, φ x * g x ∂P := by
    have h1 (x : ι → κ → ℝ) : φ x * g x = (∑ j, tilt v L (a j) x * φ x) / N - φ x := by
      simp only [g, ← Finset.sum_mul]
      ring
    simp only [h1]
    rw [integral_sub ((integrable_finsetSum _ fun j _ => htφ j).div_const _) hφi, integral_div,
      integral_finsetSum _ fun j _ => htφ j]
    simp only [integral_tableLaw_add hv L]
    rfl
  rw [hdiff, ← hgint]
  have hb : Integrable (fun x => (1 : ℝ) / 4 + g x ^ 2) P := (integrable_const _).add hgi
  have hquad (x : ι → κ → ℝ) : |φ x * g x| ≤ 1 / 4 + g x ^ 2 := by
    rw [abs_mul, abs_of_nonneg (hφ x).1]
    have h1 : φ x * |g x| ≤ |g x| := mul_le_of_le_one_left (abs_nonneg _) (hφ x).2
    nlinarith [sq_nonneg (|g x| - 1 / 2), sq_abs (g x)]
  calc |∫ x, φ x * g x ∂P| ≤ ∫ x, |φ x * g x| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ x, ((1 : ℝ) / 4 + g x ^ 2) ∂P := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hb
        (Filter.Eventually.of_forall hquad)
    _ = 1 / 4 + ∫ x, g x ^ 2 ∂P := by
        rw [integral_add (integrable_const _) hgi]
        simp

/-- One table: moving the mean by `a` changes `∫ φ` by at most `η` if `exp(|a|²/v) - 1 ≤ η²`. -/
theorem shift_bound {v : ℝ≥0} (hv : v ≠ 0) (L a : ι → κ → ℝ) {φ : (ι → κ → ℝ) → ℝ} (hφm : Measurable φ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {η : ℝ} (hη : 0 < η) (ha : Real.exp (tableInner a a / v) - 1 ≤ η ^ 2) :
    |∫ x, φ x ∂(tableLaw v (L + a)) - ∫ x, φ x ∂(tableLaw v L)| ≤ η := by
  set P := tableLaw v L
  have hφi : Integrable φ P := Integrable.of_bound hφm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ x).1]; exact (hφ x).2)
  have htφ : Integrable (fun x => tilt v L a x * φ x) P :=
    (integrable_tilt hv L a).mul_bdd (c := 1) hφm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ x).1]; exact (hφ x).2)
  have ht := integrable_tilt hv L a
  have htt := integrable_tilt_mul hv L a a
  have hsq (x : ι → κ → ℝ) : (tilt v L a x - 1) ^ 2 = tilt v L a x * tilt v L a x - 2 * tilt v L a x + 1 := by ring
  have hgi : Integrable (fun x => (tilt v L a x - 1) ^ 2) P := by
    simp only [hsq]
    exact (htt.sub (ht.const_mul 2)).add (integrable_const _)
  have hgint : ∫ x, (tilt v L a x - 1) ^ 2 ∂P = Real.exp (tableInner a a / v) - 1 := by
    simp only [hsq]
    have hi : Integrable (fun x => tilt v L a x * tilt v L a x - 2 * tilt v L a x) P := htt.sub (ht.const_mul 2)
    rw [integral_add hi (integrable_const _), integral_sub htt (ht.const_mul 2),
      integral_const_mul, integral_tilt_mul hv, integral_tilt hv]
    simp
    ring
  rw [integral_tableLaw_add hv, ← integral_sub htφ hφi]
  have hb : Integrable (fun x => η / 2 + (tilt v L a x - 1) ^ 2 / (2 * η)) P := (integrable_const _).add (hgi.div_const _)
  have hquad (x : ι → κ → ℝ) : |tilt v L a x * φ x - φ x| ≤ η / 2 + (tilt v L a x - 1) ^ 2 / (2 * η) := by
    have h1 : tilt v L a x * φ x - φ x = (tilt v L a x - 1) * φ x := by ring
    rw [h1, abs_mul, abs_of_nonneg (hφ x).1]
    have h2 : |tilt v L a x - 1| * φ x ≤ |tilt v L a x - 1| := mul_le_of_le_one_right (abs_nonneg _) (hφ x).2
    refine h2.trans ?_
    rw [← sub_nonneg]
    have h3 : η / 2 + (tilt v L a x - 1) ^ 2 / (2 * η) - |tilt v L a x - 1| =
        (|tilt v L a x - 1| - η) ^ 2 / (2 * η) := by
      rw [← sq_abs (tilt v L a x - 1)]
      field_simp
      ring
    rw [h3]
    positivity
  calc |∫ x, (tilt v L a x * φ x - φ x) ∂P| ≤ ∫ x, |tilt v L a x * φ x - φ x| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ x, (η / 2 + (tilt v L a x - 1) ^ 2 / (2 * η)) ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hb (Filter.Eventually.of_forall hquad)
    _ = η / 2 + (Real.exp (tableInner a a / v) - 1) / (2 * η) := by
        rw [integral_add (integrable_const _) (hgi.div_const _), integral_const, probReal_univ, one_smul, integral_div,
          hgint]
    _ ≤ η := by
        have : (Real.exp (tableInner a a / v) - 1) / (2 * η) ≤ η / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

/-- One table: if `∫ φ ≤ α` at `L` and `∫ φ ≥ 1 - α` at `L + a` with `α < 1/4`, then `exp(|a|²/v) ≥ 1/(2α)`. -/
theorem single_bound {v : ℝ≥0} (hv : v ≠ 0) (L a : ι → κ → ℝ) {φ : (ι → κ → ℝ) → ℝ} (hφm : Measurable φ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {α : ℝ} (hα : 0 < α) (hα4 : α < 1 / 4) (h0 : ∫ x, φ x ∂(tableLaw v L) ≤ α)
    (h1 : 1 - α ≤ ∫ x, φ x ∂(tableLaw v (L + a))) : 1 / (2 * α) ≤ Real.exp (tableInner a a / v) := by
  set P := tableLaw v L
  have hφi : Integrable φ P := Integrable.of_bound hφm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ x).1]; exact (hφ x).2)
  have htt := integrable_tilt_mul hv L a a
  rw [integral_tableLaw_add hv] at h1
  have hb : Integrable (fun x => φ x / (4 * α) + α * (tilt v L a x * tilt v L a x)) P :=
    (hφi.div_const _).add (htt.const_mul _)
  have hquad (x : ι → κ → ℝ) : tilt v L a x * φ x ≤ φ x / (4 * α) + α * (tilt v L a x * tilt v L a x) := by
    have h2 : φ x ^ 2 ≤ φ x := by nlinarith [(hφ x).1, (hφ x).2]
    have h3 : φ x / (4 * α) + α * (tilt v L a x * tilt v L a x) - tilt v L a x * φ x =
        (φ x - φ x ^ 2) / (4 * α) + (φ x - 2 * α * tilt v L a x) ^ 2 / (4 * α) := by
      field_simp
      ring
    rw [← sub_nonneg, h3]
    have h4 : 0 ≤ φ x - φ x ^ 2 := sub_nonneg.mpr h2
    positivity
  have h2 : ∫ x, tilt v L a x * φ x ∂P ≤ 1 / 4 + α * Real.exp (tableInner a a / v) := by
    calc _ ≤ ∫ x, (φ x / (4 * α) + α * (tilt v L a x * tilt v L a x)) ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => mul_nonneg (tilt_nonneg _ _ _ _) (hφ x).1) hb
            (Filter.Eventually.of_forall hquad)
      _ = (∫ x, φ x ∂P) / (4 * α) + α * Real.exp (tableInner a a / v) := by
          rw [integral_add (hφi.div_const _) (htt.const_mul _), integral_div, integral_const_mul, integral_tilt_mul hv]
      _ ≤ _ := by
          have : (∫ x, φ x ∂P) / (4 * α) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Orthogonal shifts of equal length `D`: a function `φ` that tells the average of the shifted laws from the unshifted one
by more than `1/2` forces `exp(D/v) ≥ N/4`. -/
theorem orthogonal_mixture {v : ℝ≥0} (hv : v ≠ 0) (L : ι → κ → ℝ) {J : Type*} [Fintype J] [Nonempty J]
    (a : J → ι → κ → ℝ) {D : ℝ} (horth : ∀ i j, i ≠ j → tableInner (a i) (a j) = 0)
    (hD : ∀ i, tableInner (a i) (a i) = D) {φ : (ι → κ → ℝ) → ℝ} (hφm : Measurable φ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hgap : 1 / 2 < |(∑ j, ∫ x, φ x ∂(tableLaw v (L + a j))) / Fintype.card J - ∫ x, φ x ∂(tableLaw v L)|) :
    (Fintype.card J : ℝ) / 4 ≤ Real.exp (D / v) := by
  classical
  have h := hgap.trans_le (mixture_bound hv L a hφm hφ)
  have hN : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hs : (∑ i, ∑ j, Real.exp (tableInner (a i) (a j) / v)) =
      (Fintype.card J : ℝ) ^ 2 + Fintype.card J * (Real.exp (D / v) - 1) := by
    have h1 (i j : J) : Real.exp (tableInner (a i) (a j) / v) = 1 + if i = j then Real.exp (D / v) - 1 else 0 := by
      by_cases hij : i = j
      · subst hij
        simp [hD]
      · simp [hij, horth i j hij]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    ring
  rw [hs, add_div, div_self (pow_pos hN 2).ne'] at h
  have h2 : (Fintype.card J : ℝ) * (Real.exp (D / v) - 1) / (Fintype.card J : ℝ) ^ 2 =
      (Real.exp (D / v) - 1) / Fintype.card J := by
    field_simp
  rw [h2] at h
  have h3 : 1 / 4 < (Real.exp (D / v) - 1) / Fintype.card J := by linarith
  rw [lt_div_iff₀ hN] at h3
  linarith

end EnhancerChannels
