-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic

/-!
# Theorem 3B: the sign-rank bound and the Forster consequence

* `thm3B_signRank_le_proved`: under Model A or Model B with `r` cofactors, every threshold sign
  matrix `S(t)` of a submatrix avoiding the thresholds has sign-rank at most `r + 1`.
* `thm3B_forster_proved`: with Forster's bound `hF` (a hypothesis), `⌈√(mn)/‖S(t)‖⌉ - 1 ≤ r`.

Route: in both models we exhibit one matrix `M_ij = ⟪W_j, U_i⟫ + z_j` with the signs of `S(t)`;
it factors through `ℝ^r ⊕ ℝ`, so `rank M ≤ r + 1`, and `signRank` is an `sInf` over `ℕ`.
Model A: `U_i = u_{row i}`, `W_j = w_{col j}`, `z_j = -s_j` for a threshold `s_j` strictly
between the sample scores whose link value is above `t` and those below.
Model B: `W_j = b_p - t_p c_p`, `z_j = a_p - t_p` (`p = col j`), since the denominator
`1 + ⟪c_p, u_e⟫` is positive at the sample points.
-/

@[expose] public section

namespace EnhancerChannels

namespace SignRankAux

open Matrix

theorem sign_signType_cast (s : SignType) : SignType.sign (s : ℝ) = s := by
  cases s <;> simp

theorem sign_div_of_pos {a d : ℝ} (hd : 0 < d) : SignType.sign (a / d) = SignType.sign a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [sign_neg h, sign_neg (div_neg_of_neg_of_pos h hd)]
  · simp
  · rw [sign_pos h, sign_pos (div_pos h hd)]

/-- Two finite sets of reals, one entirely above the other, are strictly separated by a real. -/
theorem exists_sep (A B : Finset ℝ) (h : ∀ a ∈ A, ∀ b ∈ B, b < a) :
    ∃ s : ℝ, (∀ a ∈ A, s < a) ∧ (∀ b ∈ B, b < s) := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · obtain ⟨M, hM⟩ := B.bddAbove
    refine ⟨M + 1, by simp [hA], fun b hb => ?_⟩
    have := hM (Finset.mem_coe.2 hb)
    linarith
  rcases B.eq_empty_or_nonempty with hB | hB
  · obtain ⟨L, hL⟩ := A.bddBelow
    refine ⟨L - 1, fun a ha => ?_, by simp [hB]⟩
    have := hL (Finset.mem_coe.2 ha)
    linarith
  have hlt : B.max' hB < A.min' hA := h _ (A.min'_mem hA) _ (B.max'_mem hB)
  refine ⟨(A.min' hA + B.max' hB) / 2, fun a ha => ?_, fun b hb => ?_⟩
  · have := A.min'_le a ha
    linarith
  · have := B.le_max' b hb
    linarith

/-- A matrix `M_ij = ⟪W_j, U_i⟫ + z_j` with `U_i, W_j ∈ ℝ^r` has rank at most `r + 1`. -/
theorem rank_inner_add_le {m n : Type*} [Fintype m] [Fintype n] (r : ℕ) (U : m → Latent r)
    (W : n → Latent r) (z : n → ℝ) :
    (Matrix.of fun i j => inner ℝ (W j) (U i) + z j).rank ≤ r + 1 := by
  classical
  let A : Matrix m (Fin r ⊕ Unit) ℝ :=
    Matrix.of fun i k => Sum.elim (fun k => U i k) (fun _ => 1) k
  let B : Matrix (Fin r ⊕ Unit) n ℝ :=
    Matrix.of fun k j => Sum.elim (fun k => W j k) (fun _ => z j) k
  have hAB : (Matrix.of fun i j => inner ℝ (W j) (U i) + z j) = A * B := by
    ext i j
    simp [A, B, Matrix.mul_apply, Fintype.sum_sum_type, PiLp.inner_apply]
  rw [hAB]
  calc (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card (Fin r ⊕ Unit) := Matrix.rank_le_card_width A
    _ = r + 1 := by simp

section Witness

variable {ι κ : Type*}

/-- Model A: a sign-matching matrix of the form `⟪W_j, U_i⟫ + z_j`. -/
theorem modelA_sign_witness {m n : Type*} [Fintype m] (r : ℕ) (Y : Matrix ι κ ℝ)
    (t : κ → ℝ) (row : m → ι) (col : n → κ) (havoid : ∀ i j, Y (row i) (col j) ≠ t (col j))
    (h : IsModelA r Y) :
    ∃ (U : m → Latent r) (W : n → Latent r) (z : n → ℝ), ∀ i j,
      SignType.sign (inner ℝ (W j) (U i) + z j) = SignType.sign (Y (row i) (col j) - t (col j)) := by
  classical
  obtain ⟨u, w, f, hf, hY⟩ := h
  have hsep : ∀ j : n, ∃ s : ℝ, ∀ i,
      (t (col j) < Y (row i) (col j) → s < inner ℝ (w (col j)) (u (row i))) ∧
      (Y (row i) (col j) < t (col j) → inner ℝ (w (col j)) (u (row i)) < s) := by
    intro j
    obtain ⟨s, hsA, hsB⟩ := exists_sep
      ((Finset.univ.filter (fun i => t (col j) < Y (row i) (col j))).image
        (fun i => inner ℝ (w (col j)) (u (row i))))
      ((Finset.univ.filter (fun i => Y (row i) (col j) < t (col j))).image
        (fun i => inner ℝ (w (col j)) (u (row i)))) (by
        intro a ha b hb
        obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.1 hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have h₁ := hY (row i₁) (col j)
        have h₂ := hY (row i₂) (col j)
        exact (hf (col j)).1.lt_iff_lt.1 (by linarith))
    refine ⟨s, fun i => ⟨fun hi => hsA _ (Finset.mem_image.2 ⟨i, by simp [hi], rfl⟩),
      fun hi => hsB _ (Finset.mem_image.2 ⟨i, by simp [hi], rfl⟩)⟩⟩
  choose s hs using hsep
  refine ⟨fun i => u (row i), fun j => w (col j), fun j => -s j, fun i j => ?_⟩
  rcases lt_or_gt_of_ne (havoid i j) with hlt | hgt
  · have := (hs j i).2 hlt
    rw [sign_neg (sub_neg.2 hlt), sign_neg (by linarith)]
  · have := (hs j i).1 hgt
    rw [sign_pos (sub_pos.2 hgt), sign_pos (by linarith)]

/-- Model B: a sign-matching matrix of the form `⟪W_j, U_i⟫ + z_j`. -/
theorem modelB_sign_witness {m n : Type*} (r : ℕ) (Y : Matrix ι κ ℝ)
    (t : κ → ℝ) (row : m → ι) (col : n → κ) (h : IsModelB r Y) :
    ∃ (U : m → Latent r) (W : n → Latent r) (z : n → ℝ), ∀ i j,
      SignType.sign (inner ℝ (W j) (U i) + z j) = SignType.sign (Y (row i) (col j) - t (col j)) := by
  obtain ⟨u, a, b, c, hc, hY⟩ := h
  have hden : ∀ e p, 0 < 1 + inner ℝ (c p) (u e) := fun e p =>
    hc p (u e) (subset_convexHull ℝ (Set.range u) (Set.mem_range_self e))
  refine ⟨fun i => u (row i), fun j => b (col j) - t (col j) • c (col j),
    fun j => a (col j) - t (col j), fun i j => ?_⟩
  have hD := hden (row i) (col j)
  have key : Y (row i) (col j) - t (col j) =
      (inner ℝ (b (col j) - t (col j) • c (col j)) (u (row i)) + (a (col j) - t (col j))) /
        (1 + inner ℝ (c (col j)) (u (row i))) := by
    rw [hY, inner_sub_left, real_inner_smul_left, eq_div_iff hD.ne', sub_mul,
      div_mul_cancel₀ _ hD.ne']
    ring
  simp only
  rw [key, sign_div_of_pos hD]

end Witness

end SignRankAux

section Radon

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

open SignRankAux

-- The section binders are kept so that the type matches the statement exactly.
set_option linter.unusedSectionVars false in
/-- **Theorem 3B**, first part: for any thresholds `t` and any submatrix avoiding them, the
sign matrix `S(t)` has sign-rank at most `r + 1` under Model A and under Model B. -/
theorem thm3B_signRank_le_proved {m n : Type*} [Fintype m] [Fintype n] (r : ℕ)
    (Y : Matrix ι κ ℝ)
    (t : κ → ℝ) (row : m → ι) (col : n → κ) (havoid : ∀ i j, Y (row i) (col j) ≠ t (col j))
    (hmodel : IsModelA r Y ∨ IsModelB r Y) :
    signRank (signMatrix Y t row col) ≤ r + 1 := by
  obtain ⟨U, W, z, hsign⟩ : ∃ (U : m → Latent r) (W : n → Latent r) (z : n → ℝ), ∀ i j,
      SignType.sign (inner ℝ (W j) (U i) + z j) =
        SignType.sign (Y (row i) (col j) - t (col j)) := by
    rcases hmodel with hA | hB
    · exact modelA_sign_witness r Y t row col havoid hA
    · exact modelB_sign_witness r Y t row col hB
  unfold signRank
  refine le_trans (Nat.sInf_le ⟨Matrix.of fun i j => inner ℝ (W j) (U i) + z j, rfl,
    fun i j => ?_⟩) (rank_inner_add_le r U W z)
  simp only [signMatrix, Matrix.of_apply, sign_signType_cast]
  exact hsign i j

/-- **Theorem 3B**, Forster bound: with Forster's theorem `hF` for the sign matrix `S(t)`, any
Model A or Model B realization with `r` cofactors has `r ≥ ⌈√(mn)/‖S(t)‖_op⌉ - 1`. -/
theorem thm3B_forster_proved {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (r : ℕ)
    (Y : Matrix ι κ ℝ) (t : κ → ℝ) (row : m → ι) (col : n → κ)
    (havoid : ∀ i j, Y (row i) (col j) ≠ t (col j))
    (hF : ForsterBound (signMatrix Y t row col)) (hmodel : IsModelA r Y ∨ IsModelB r Y) :
    ⌈Real.sqrt (Fintype.card m * Fintype.card n) / specNorm (signMatrix Y t row col)⌉ - 1
      ≤ (r : ℤ) := by
  have hle := thm3B_signRank_le_proved r Y t row col havoid hmodel
  have hleR : ((signRank (signMatrix Y t row col) : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by
    exact_mod_cast hle
  have hbound : Real.sqrt (Fintype.card m * Fintype.card n) /
      specNorm (signMatrix Y t row col) ≤ (((r : ℤ) + 1 : ℤ) : ℝ) := by
    unfold ForsterBound at hF
    push_cast
    linarith
  have hceil := Int.ceil_le.2 hbound
  omega

end Radon

end EnhancerChannels
