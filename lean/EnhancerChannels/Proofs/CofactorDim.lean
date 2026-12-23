-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.RadonBound
public import EnhancerChannels.Proofs.Thm3BSignRank
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-! # The cofactor dimension `r*` (Theorems 3A and 3B) -/

@[expose] public section

namespace EnhancerChannels

open Matrix SignRankAux

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem exists_isQuasilinear_proved (Y : Matrix ι κ ℝ) : ∃ r, IsQuasilinear r Y := by
  classical
  let eqv := Fintype.equivFin ι
  have hlin (w : Latent (Fintype.card ι)) : IsLinearMap ℝ (fun x => inner ℝ w x) :=
    ⟨fun x y => inner_add_right w x y, fun c x => by simp [inner_smul_right]⟩
  refine ⟨Fintype.card ι, fun e => EuclideanSpace.single (eqv e) 1,
    fun p x => inner ℝ (WithLp.toLp 2 fun i => Y (eqv.symm i) p) x, fun p t => ⟨?_, ?_⟩, fun e p => ?_⟩
  · exact (convex_convexHull ℝ _).inter (convex_halfSpace_gt (hlin _) t)
  · exact (convex_convexHull ℝ _).inter (convex_halfSpace_lt (hlin _) t)
  · simp [EuclideanSpace.inner_single_right]

omit [Fintype κ] in
theorem isQuasilinear_cofactorDim (Y : Matrix ι κ ℝ) : IsQuasilinear (cofactorDim Y) Y :=
  Nat.sInf_mem (exists_isQuasilinear_proved Y)

theorem thm3A_cofactorDim_proved [DecidableEq ι] (Y : Matrix ι κ ℝ) (d : ℕ) (hd : 2 ≤ d) (E₀ : Finset ι)
    (hcard : E₀.card = d + 1) (hW : RadonWitness Y E₀) : d ≤ cofactorDim Y := by
  by_contra hlt
  exact thm3A_radon_bound_proved Y d hd E₀ hcard hW _ (by omega) (isQuasilinear_cofactorDim Y)

omit [Fintype κ] in
/-- Quasilinear class: a sign-matching matrix of the form `⟪W_j, U_i⟫ + z_j`. -/
theorem quasilinear_sign_witness {m n : Type*} (r : ℕ) (Y : Matrix ι κ ℝ) (t : κ → ℝ) (row : m → ι) (col : n → κ)
    (havoid : ∀ i j, Y (row i) (col j) ≠ t (col j)) (h : IsQuasilinear r Y) :
    ∃ (U : m → Latent r) (W : n → Latent r) (z : n → ℝ), ∀ i j,
      SignType.sign (inner ℝ (W j) (U i) + z j) = SignType.sign (Y (row i) (col j) - t (col j)) := by
  obtain ⟨u, F, hconv, hYF⟩ := h
  have key : ∀ j : n, ∃ (w : Latent r) (z : ℝ), (∀ e, t (col j) < Y e (col j) → 0 < inner ℝ w (u e) + z) ∧
      ∀ e, Y e (col j) < t (col j) → inner ℝ w (u e) + z < 0 := by
    intro j
    set p := col j
    let hi : Set ι := {e | t p < Y e p}
    let lo : Set ι := {e | Y e p < t p}
    have hdisj : Disjoint (convexHull ℝ (u '' lo)) (convexHull ℝ (u '' hi)) := by
      rw [Set.disjoint_left]
      intro x hxlo hxhi
      exact hulls_disjoint_of_threshold (G := F p) (hconv p (t p)) (S := hi) (T := lo)
        (fun e he => by rw [← hYF]; exact he) (fun e he => by rw [← hYF]; exact he) hxhi hxlo
    have hfin (S : Set ι) : (u '' S).Finite := (Set.toFinite S).image u
    obtain ⟨f, a, b, ha, hab, hb⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ (u '' lo))
      ((hfin lo).isCompact_convexHull ℝ) (convex_convexHull ℝ (u '' hi)) ((hfin hi).isClosed_convexHull ℝ) hdisj
    refine ⟨(InnerProductSpace.toDual ℝ (Latent r)).symm f, -a, fun e he => ?_, fun e he => ?_⟩
    · have := hb (u e) (subset_convexHull ℝ _ ⟨e, he, rfl⟩)
      rw [InnerProductSpace.toDual_symm_apply]
      linarith
    · have := ha (u e) (subset_convexHull ℝ _ ⟨e, he, rfl⟩)
      rw [InnerProductSpace.toDual_symm_apply]
      linarith
  choose W z hpos hneg using key
  refine ⟨fun i => u (row i), W, z, fun i j => ?_⟩
  rcases lt_or_gt_of_ne (havoid i j) with hlt | hgt
  · rw [sign_neg (hneg j _ hlt), sign_neg (sub_neg.mpr hlt)]
  · rw [sign_pos (hpos j _ hgt), sign_pos (sub_pos.mpr hgt)]

omit [Fintype κ] in
theorem thm3B_signRank_proved {m n : Type*} [Fintype m] [Fintype n] (r : ℕ) (Y : Matrix ι κ ℝ) (t : κ → ℝ)
    (row : m → ι) (col : n → κ) (havoid : ∀ i j, Y (row i) (col j) ≠ t (col j)) (h : IsQuasilinear r Y) :
    signRank (signMatrix Y t row col) ≤ r + 1 := by
  obtain ⟨U, W, z, hsign⟩ := quasilinear_sign_witness r Y t row col havoid h
  unfold signRank
  refine le_trans (Nat.sInf_le ⟨Matrix.of fun i j => inner ℝ (W j) (U i) + z j, rfl,
    fun i j => ?_⟩) (rank_inner_add_le r U W z)
  simp only [signMatrix, Matrix.of_apply, sign_signType_cast]
  exact hsign i j

theorem thm3B_cofactorDim_proved (hF : ForsterTheorem) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (Y : Matrix ι κ ℝ)
    (t : κ → ℝ) (row : Fin m → ι) (col : Fin n → κ) (havoid : ∀ i j, Y (row i) (col j) ≠ t (col j)) :
    ⌈Real.sqrt (m * n) / specNorm (signMatrix Y t row col)⌉ - 1 ≤ (cofactorDim Y : ℤ) := by
  have hle := thm3B_signRank_proved _ Y t row col havoid (isQuasilinear_cofactorDim Y)
  have hbound := hF m n hm hn (signMatrix Y t row col) fun i j => by
    rcases lt_or_gt_of_ne (havoid i j) with hlt | hgt
    · right
      simp [signMatrix, sign_neg (sub_neg.mpr hlt)]
    · left
      simp [signMatrix, sign_pos (sub_pos.mpr hgt)]
  have hleR : ((signRank (signMatrix Y t row col) : ℕ) : ℝ) ≤ (((cofactorDim Y : ℤ) + 1 : ℤ) : ℝ) := by
    exact_mod_cast hle
  have hceil := Int.ceil_le.2 (hbound.trans hleR)
  omega

end EnhancerChannels
