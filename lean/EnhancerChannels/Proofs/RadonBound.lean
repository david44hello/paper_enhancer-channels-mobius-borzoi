-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith

/-!
# Theorem 3A, Models A and B, and Remark 3.1

* `thm3A_radon_bound_proved`: a Radon-bipartition witness on `d + 1` enhancers excludes every
  quasilinear `r`-cofactor model with `r ≤ d - 1` (Radon's theorem is Mathlib's
  `Convex.radon_partition`).
* `modelA_quasilinear_proved`, `modelB_quasilinear_proved`: Models A and B are quasilinear.
* `rem_swaps_vs_signed_proved`: a one-cofactor Model A with a repressing promoter already has a
  strict `2 × 2` reversal.
-/

@[expose] public section

namespace EnhancerChannels

section Helpers

variable {ι : Type*}

/-- A strict separation `v b < v a` (`a ∈ A`, `b ∈ B`) between two nonempty finite sets leaves
room for a threshold `t` strictly between them. -/
private lemma exists_threshold_between {A B : Finset ι} (hA : A.Nonempty) (hB : B.Nonempty)
    (v : ι → ℝ) (h : ∀ a ∈ A, ∀ b ∈ B, v b < v a) :
    ∃ t : ℝ, (∀ a ∈ A, t < v a) ∧ ∀ b ∈ B, v b < t := by
  obtain ⟨a₀, ha₀, hmin⟩ := A.exists_min_image v hA
  obtain ⟨b₀, hb₀, hmax⟩ := B.exists_max_image v hB
  have hgap := h a₀ ha₀ b₀ hb₀
  refine ⟨(v a₀ + v b₀) / 2, fun a ha => ?_, fun b hb => ?_⟩
  · have := hmin a ha
    linarith
  · have := hmax b hb
    linarith

/-- The core of Theorem 3A: if the strict level sets of `G` at `t` are convex inside the hull of
the latent points, then the convex hulls of a set `S` of points above `t` and a set `T` of points
below `t` cannot meet. -/
private lemma hulls_disjoint_of_threshold {r : ℕ} {u : ι → Latent r} {G : Latent r → ℝ} {t : ℝ}
    (hconv : Convex ℝ {x | x ∈ convexHull ℝ (Set.range u) ∧ t < G x} ∧
      Convex ℝ {x | x ∈ convexHull ℝ (Set.range u) ∧ G x < t})
    {S T : Set ι} (hS : ∀ i ∈ S, t < G (u i)) (hT : ∀ j ∈ T, G (u j) < t) {x : Latent r}
    (hxS : x ∈ convexHull ℝ (u '' S)) (hxT : x ∈ convexHull ℝ (u '' T)) : False := by
  have hup : convexHull ℝ (u '' S) ⊆ {x | x ∈ convexHull ℝ (Set.range u) ∧ t < G x} := by
    refine convexHull_min ?_ hconv.1
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, hS i hi⟩
  have hdown : convexHull ℝ (u '' T) ⊆ {x | x ∈ convexHull ℝ (Set.range u) ∧ G x < t} := by
    refine convexHull_min ?_ hconv.2
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨subset_convexHull ℝ _ ⟨j, rfl⟩, hT j hj⟩
  exact lt_asymm (hup hxS).2 (hdown hxT).2

/-- `d + 1` latent points in `ℝ^r` with `r ≤ d - 1` (and `d ≥ 2`) are affinely dependent. -/
private lemma not_affineIndependent_of_card {r d : ℕ} (hd : 2 ≤ d) (hr : r ≤ d - 1)
    (E₀ : Finset ι) (hcard : E₀.card = d + 1) (u : ι → Latent r) :
    ¬ AffineIndependent ℝ (u ∘ Subtype.val : E₀ → Latent r) := by
  intro hind
  have h1 := hind.card_le_finrank_succ
  have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range (u ∘ Subtype.val : E₀ → Latent r))) ≤ r :=
    (Submodule.finrank_le _).trans (by simp [Latent])
  have h3 : Fintype.card E₀ = d + 1 := by simp [hcard]
  omega

/-- The real inner product with a fixed vector is linear. -/
private lemma isLinearMap_inner {r : ℕ} (w : Latent r) : IsLinearMap ℝ (fun x => inner ℝ w x) :=
  ⟨fun x y => inner_add_right w x y, fun c x => by simp [real_inner_smul_right]⟩

end Helpers

section Radon

-- The section variables of `Paper/Statements.lean`, section `Radon`; the statements below must
-- carry exactly these binders, so unused ones are kept on purpose.
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

set_option linter.unusedSectionVars false

/-- **Theorem 3A** (Quasilinear Radon-Bipartition cofactor-dimension lower bound). If `d ≥ 2` and
every non-trivial bipartition of a set `E₀` of `d + 1` enhancers is strictly separated by some
promoter, then no quasilinear `r`-cofactor model with `r ≤ d - 1` realizes `Y`. -/
theorem thm3A_radon_bound_proved (Y : Matrix ι κ ℝ) (d : ℕ) (hd : 2 ≤ d) (E₀ : Finset ι)
    (hcard : E₀.card = d + 1) (hW : RadonWitness Y E₀) :
    ∀ r : ℕ, r ≤ d - 1 → ¬ IsQuasilinear r Y := by
  classical
  rintro r hr ⟨u, F, hconv, hYF⟩
  -- Radon's theorem on the `d + 1` points `u e`, `e ∈ E₀`.
  obtain ⟨I, x, hxI, hxJ⟩ :=
    Convex.radon_partition (not_affineIndependent_of_card hd hr E₀ hcard u)
  rw [Set.image_comp] at hxI hxJ
  -- The two sides of the Radon partition, as enhancer sets.
  set S : Set ι := Subtype.val '' I with hSdef
  set T : Set ι := Subtype.val '' Iᶜ with hTdef
  set A : Finset ι := E₀.filter (· ∈ S) with hAdef
  have hSA : ∀ i ∈ S, i ∈ A := by
    rintro _ ⟨k, hk, rfl⟩
    exact Finset.mem_filter.mpr ⟨k.2, ⟨k, hk, rfl⟩⟩
  have hTB : ∀ j ∈ T, j ∈ E₀ \ A := by
    rintro _ ⟨k, hk, rfl⟩
    refine Finset.mem_sdiff.mpr ⟨k.2, fun hkA => ?_⟩
    obtain ⟨k', hk', hkk'⟩ := (Finset.mem_filter.mp hkA).2
    exact hk (Subtype.ext hkk' ▸ hk')
  have hAne : A.Nonempty := by
    obtain ⟨_, i, hi, rfl⟩ := convexHull_nonempty_iff.mp ⟨x, hxI⟩
    exact ⟨i, hSA i hi⟩
  have hBne : (E₀ \ A).Nonempty := by
    obtain ⟨_, j, hj, rfl⟩ := convexHull_nonempty_iff.mp ⟨x, hxJ⟩
    exact ⟨j, hTB j hj⟩
  obtain ⟨p, hsep⟩ := hW A (Finset.filter_subset _ _) hAne hBne
  rcases hsep with hsep | hsep
  · -- `A` lies above `E₀ \ A` in column `p`.
    obtain ⟨t, htA, htB⟩ := exists_threshold_between hAne hBne (fun e => Y e p) hsep
    refine hulls_disjoint_of_threshold (G := F p) (hconv p t) (S := S) (T := T) ?_ ?_ hxI hxJ
    · intro i hi
      rw [← hYF]
      exact htA i (hSA i hi)
    · intro j hj
      rw [← hYF]
      exact htB j (hTB j hj)
  · -- `E₀ \ A` lies above `A` in column `p`.
    obtain ⟨t, htB, htA⟩ := exists_threshold_between hBne hAne (fun e => Y e p)
      (fun b hb a ha => hsep a ha b hb)
    refine hulls_disjoint_of_threshold (G := F p) (hconv p t) (S := T) (T := S) ?_ ?_ hxJ hxI
    · intro j hj
      rw [← hYF]
      exact htB j (hTB j hj)
    · intro i hi
      rw [← hYF]
      exact htA i (hSA i hi)

/-- **Section 4**, Model A lies in the quasilinear class. -/
theorem modelA_quasilinear_proved (r : ℕ) (Y : Matrix ι κ ℝ) (h : IsModelA r Y) :
    IsQuasilinear r Y := by
  obtain ⟨u, w, f, hf, hY⟩ := h
  refine ⟨u, fun p x => f p (inner ℝ (w p) x), fun p t => ⟨?_, ?_⟩, hY⟩
  · -- `{s | t < f s}` is an upper set of `ℝ`, hence convex; pull it back along `⟪w_p, ·⟫`.
    have hup : Convex ℝ {s : ℝ | t < f p s} :=
      (IsUpperSet.ordConnected fun _ _ hab ha =>
        lt_of_lt_of_le ha ((hf p).1.monotone hab)).convex
    exact (convex_convexHull ℝ _).inter (hup.is_linear_preimage (isLinearMap_inner (w p)))
  · have hdown : Convex ℝ {s : ℝ | f p s < t} :=
      (IsLowerSet.ordConnected fun _ _ hab ha =>
        lt_of_le_of_lt ((hf p).1.monotone hab) ha).convex
    exact (convex_convexHull ℝ _).inter (hdown.is_linear_preimage (isLinearMap_inner (w p)))

/-- **Section 4**, Model B lies in the quasilinear class. -/
theorem modelB_quasilinear_proved (r : ℕ) (Y : Matrix ι κ ℝ) (h : IsModelB r Y) :
    IsQuasilinear r Y := by
  obtain ⟨u, a, b, c, hc, hY⟩ := h
  refine ⟨u, fun p x => (a p + inner ℝ (b p) x) / (1 + inner ℝ (c p) x), fun p t => ⟨?_, ?_⟩, hY⟩
  · -- On the hull the denominator is positive, so `{F_p > t}` is a half-space there.
    have hset : {x | x ∈ convexHull ℝ (Set.range u) ∧
        t < (a p + inner ℝ (b p) x) / (1 + inner ℝ (c p) x)} =
        convexHull ℝ (Set.range u) ∩ {x | inner ℝ (t • c p - b p) x < a p - t} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, inner_sub_left, real_inner_smul_left]
      refine and_congr_right fun hx => ?_
      rw [lt_div_iff₀ (hc p x hx)]
      constructor <;> intro hlt <;> linarith
    rw [hset]
    exact (convex_convexHull ℝ _).inter
      (convex_halfSpace_lt (isLinearMap_inner (t • c p - b p)) _)
  · -- Likewise `{F_p < t}` is the opposite half-space on the hull.
    have hset : {x | x ∈ convexHull ℝ (Set.range u) ∧
        (a p + inner ℝ (b p) x) / (1 + inner ℝ (c p) x) < t} =
        convexHull ℝ (Set.range u) ∩ {x | inner ℝ (b p - t • c p) x < t - a p} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, inner_sub_left, real_inner_smul_left]
      refine and_congr_right fun hx => ?_
      rw [div_lt_iff₀ (hc p x hx)]
      constructor <;> intro hlt <;> linarith
    rw [hset]
    exact (convex_convexHull ℝ _).inter
      (convex_halfSpace_lt (isLinearMap_inner (b p - t • c p)) _)

end Radon

/-- **Remark 3.1** (activating swaps versus signed cofactor dimension): a single-channel model
with a repressing (negative-weight) promoter already produces a strict `2 × 2` reversal.
Witness: `u₀ = 0`, `u₁ = 1` in `ℝ¹`, `w₀ = 1` (activating), `w₁ = -1` (repressing),
`f_p = exp`. -/
theorem rem_swaps_vs_signed_proved :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℝ, HasStrictReversal Y ∧ IsModelA 1 Y := by
  let u : Fin 2 → Latent 1 := fun e => EuclideanSpace.single 0 (![0, 1] e)
  let w : Fin 2 → Latent 1 := fun p => EuclideanSpace.single 0 (![1, -1] p)
  refine ⟨fun e p => Real.exp (inner ℝ (w p) (u e)), ⟨1, 0, 0, 1, ?_, ?_⟩,
    ⟨u, w, fun _ => Real.exp, fun _ => ⟨Real.exp_strictMono, Real.exp_pos⟩, fun _ _ => rfl⟩⟩
  · simp [u, w, EuclideanSpace.inner_single_left]
  · simp [u, w, EuclideanSpace.inner_single_left]

end EnhancerChannels
