-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Trees
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# The Markov chain tree theorem

We prove `MarkovChainTreeTheorem G` for every finite Markov graph `G`, from the definitions of
`IsInTree`, `kingAltmanWeight`, `kingAltmanNormaliser` and `IsStationary` in `Defs/Trees.lean` and `Defs/Basic.lean`.

* **Balance.** For all rates `k` and every state `s`,
  `(∑_{ℓ : s → ·} k ℓ) ρ_s = ∑_{ℓ : · → s} k ℓ ρ_{src ℓ}`. Both sides equal the sum, over all
  out-arc choices `F : V → A` (one arc out of every state) whose functional graph `tgt ∘ F` leads
  every state to `s`, of `∏_v k (F v)`. On the left, `F` is a tree rooted at `s` plus an arc out
  of `s`; on the right, `F` is a tree rooted at `u` plus an arc `u → s`, where `u` is the
  predecessor of `s` on the unique cycle of `tgt ∘ F` (`cyclePred`).
* **Uniqueness.** If `Z > 0` then some tree rooted at some `s₀` has all rates positive. By the
  maximum principle the right kernel of the generator `Q` is the constants, so by rank-nullity and
  `rank Qᵀ = rank Q` its left kernel is one-dimensional. It contains `ρ ≠ 0` (balance) and every
  stationary `π`, so `π = c ρ`, and `∑ π = 1` forces `c = 1 / Z`.
-/

@[expose] public section

namespace EnhancerChannels

namespace MarkovChainTreeProof

open MarkovGraph Matrix

section Iterate

variable {V : Type*}

/-! ## Reaching a state by iteration -/

/-- If `f` and `g` agree away from `u` and the `f`-orbit of `v` hits `u`, so does the `g`-orbit. -/
theorem reaches_of_agree {f g : V → V} {u : V} (hfg : ∀ x, x ≠ u → f x = g x) :
    ∀ (n : ℕ) (v : V), f^[n] v = u → ∃ m : ℕ, g^[m] v = u := by
  intro n
  induction n with
  | zero => intro v hv; exact ⟨0, hv⟩
  | succ n ih =>
    intro v hv
    by_cases hvu : v = u
    · exact ⟨0, hvu⟩
    · rw [Function.iterate_succ_apply, hfg v hvu] at hv
      obtain ⟨m, hm⟩ := ih (g v) hv
      exact ⟨m + 1, by rwa [Function.iterate_succ_apply]⟩

/-! ## The predecessor on the cycle through `s` -/

/-- The predecessor of `s` on the cycle of `f` through `s`. -/
noncomputable def cyclePred (f : V → V) (s : V) : V := f^[Function.minimalPeriod f s - 1] s

theorem minimalPeriod_pos_of_reaches {f : V → V} {s : V} (h : ∃ n : ℕ, f^[n] (f s) = s) :
    0 < Function.minimalPeriod f s := by
  obtain ⟨n, hn⟩ := h
  have hper : Function.IsPeriodicPt f (n + 1) s := by
    show f^[n + 1] s = s
    rw [Function.iterate_succ_apply]
    exact hn
  exact hper.minimalPeriod_pos (Nat.succ_pos n)

theorem apply_cyclePred {f : V → V} {s : V} (hp : 0 < Function.minimalPeriod f s) :
    f (cyclePred f s) = s := by
  unfold cyclePred
  rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  exact Function.iterate_minimalPeriod

/-- A state `u` with `f u = s` that `s` reaches is the predecessor of `s` on its cycle. -/
theorem eq_cyclePred {f : V → V} {s u : V} (hu : f u = s) (a : ℕ) (ha : f^[a] s = u) :
    u = cyclePred f s := by
  have hper : Function.IsPeriodicPt f (a + 1) s := by
    show f^[a + 1] s = s
    rw [Function.iterate_succ_apply', ha, hu]
  have hp : 0 < Function.minimalPeriod f s := hper.minimalPeriod_pos (Nat.succ_pos a)
  obtain ⟨q, hq⟩ := hper.minimalPeriod_dvd
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := by
    rcases q with _ | q'
    · simp at hq
    · exact ⟨q', rfl⟩
  have hmul : Function.minimalPeriod f s * (q' + 1) =
      Function.minimalPeriod f s * q' + Function.minimalPeriod f s := by ring
  have ha' : a = (Function.minimalPeriod f s - 1) + Function.minimalPeriod f s * q' := by
    omega
  unfold cyclePred
  rw [← ha, ha', Function.iterate_add_apply]
  congr 1
  exact ((Function.isPeriodicPt_minimalPeriod f s).mul_const q').eq

end Iterate

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-! ## Out-arc choices -/

/-- Extend a choice of arcs on the states `≠ u` by the arc `ℓ` at `u`. -/
def extendAt (u : V) (ℓ : A) (T : {w // w ≠ u} → A) : V → A :=
  fun v => if h : v = u then ℓ else T ⟨v, h⟩

open Classical in
/-- Out-arc choices `F` with `F u = ℓ` whose functional graph `tgt ∘ F` leads every state to
`u`. -/
noncomputable def rootedChoices (G : MarkovGraph V A) (u : V) (ℓ : A) : Finset (V → A) :=
  Finset.univ.filter (fun F => F u = ℓ ∧ (∀ v, G.src (F v) = v) ∧
    ∀ v, ∃ n : ℕ, (G.tgt ∘ F)^[n] v = u)

open Classical in
/-- Out-arc choices `F` whose functional graph `tgt ∘ F` leads every state to `s`. -/
noncomputable def cycleChoices (G : MarkovGraph V A) (s : V) : Finset (V → A) :=
  Finset.univ.filter (fun F => (∀ v, G.src (F v) = v) ∧ ∀ v, ∃ n : ℕ, (G.tgt ∘ F)^[n] v = s)

/-- For an arc `ℓ` out of `u`, `k ℓ ρ_u` is the weight of the out-arc choices rooted at `u` that
pick `ℓ` at `u`. -/
theorem mul_weight_eq (G : MarkovGraph V A) (k : A → ℝ) (u : V) (ℓ : A) (hℓ : G.src ℓ = u) :
    k ℓ * G.kingAltmanWeight u k = ∑ F ∈ rootedChoices G u ℓ, ∏ v, k (F v) := by
  classical
  unfold kingAltmanWeight
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (extendAt u ℓ) (fun F w => F w.1) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    simp only [rootedChoices, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simp [extendAt], fun v => ?_, fun v => ?_⟩
    · by_cases hv : v = u
      · subst hv; simp [extendAt, hℓ]
      · simp [extendAt, hv, hT.1 ⟨v, hv⟩]
    · obtain ⟨n, hn⟩ := hT.2 v
      refine reaches_of_agree (fun x hx => ?_) n v hn
      simp [treeStep, extendAt, hx]
  · intro F hF
    simp only [rootedChoices, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun w => hF.2.1 w.1, fun w => ?_⟩
    obtain ⟨n, hn⟩ := hF.2.2 w
    refine reaches_of_agree (fun x hx => ?_) n w hn
    simp [treeStep, hx]
  · intro T _
    funext w
    simp [extendAt, w.2]
  · intro F hF
    simp only [rootedChoices, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    funext v
    by_cases hv : v = u
    · subst hv; simp [extendAt, hF.1]
    · simp [extendAt, hv]
  · intro T _
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ u]
    congr 1
    · simp [extendAt]
    · refine Finset.prod_congr rfl (fun w _ => ?_)
      simp [extendAt, w.2]

/-- The out-flux of the tree weights at `s` is the weight of `cycleChoices s`. -/
theorem out_flux_eq (G : MarkovGraph V A) (k : A → ℝ) (s : V) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = s), k ℓ * G.kingAltmanWeight s k =
      ∑ F ∈ cycleChoices G s, ∏ v, k (F v) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun F : V → A => F s)
    (t := Finset.univ.filter (fun ℓ => G.src ℓ = s))]
  · refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
    rw [Finset.mem_filter] at hℓ
    rw [mul_weight_eq G k s ℓ hℓ.2]
    congr 1
    ext F
    simp only [rootedChoices, cycleChoices, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  · intro F hF
    simp only [cycleChoices, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    simp [hF.1 s]

theorem rootedChoices_eq_filter (G : MarkovGraph V A) (s : V) (ℓ : A) (hℓ : G.tgt ℓ = s) :
    rootedChoices G (G.src ℓ) ℓ =
      (cycleChoices G s).filter (fun F => F (cyclePred (G.tgt ∘ F) s) = ℓ) := by
  ext F
  simp only [rootedChoices, cycleChoices, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hFu, hsrc, hreach⟩
    have hfu : (G.tgt ∘ F) (G.src ℓ) = s := by simp [hFu, hℓ]
    refine ⟨⟨hsrc, fun v => ?_⟩, ?_⟩
    · obtain ⟨n, hn⟩ := hreach v
      exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn, hfu]⟩
    · obtain ⟨a, ha⟩ := hreach s
      rw [← eq_cyclePred hfu a ha, hFu]
  · rintro ⟨⟨hsrc, hreach⟩, hpred⟩
    have hu : G.src ℓ = cyclePred (G.tgt ∘ F) s := by rw [← hpred, hsrc]
    refine ⟨by rw [hu, hpred], hsrc, fun v => ?_⟩
    obtain ⟨n, hn⟩ := hreach v
    refine ⟨(Function.minimalPeriod (G.tgt ∘ F) s - 1) + n, ?_⟩
    rw [Function.iterate_add_apply, hn, hu]
    rfl

/-- The in-flux of the tree weights at `s` is the weight of `cycleChoices s`. -/
theorem in_flux_eq (G : MarkovGraph V A) (k : A → ℝ) (s : V) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.tgt ℓ = s), k ℓ * G.kingAltmanWeight (G.src ℓ) k =
      ∑ F ∈ cycleChoices G s, ∏ v, k (F v) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun F : V → A => F (cyclePred (G.tgt ∘ F) s))
    (t := Finset.univ.filter (fun ℓ => G.tgt ℓ = s))]
  · refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
    rw [Finset.mem_filter] at hℓ
    rw [mul_weight_eq G k (G.src ℓ) ℓ rfl, rootedChoices_eq_filter G s ℓ hℓ.2]
  · intro F hF
    simp only [cycleChoices, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    have hp := minimalPeriod_pos_of_reaches (hF.2 ((G.tgt ∘ F) s))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact apply_cyclePred hp

/-- **Balance**: the tree weights balance the flux at every state, for all rates. -/
theorem tree_balance (G : MarkovGraph V A) (k : A → ℝ) (s : V) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = s), k ℓ * G.kingAltmanWeight s k =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.tgt ℓ = s), k ℓ * G.kingAltmanWeight (G.src ℓ) k := by
  rw [out_flux_eq, in_flux_eq]

/-! ## The generator matrix -/

/-- The generator `Q x y = ∑_{ℓ : x → ·} k ℓ ([tgt ℓ = y] - [x = y])`. -/
noncomputable def generator (G : MarkovGraph V A) (k : A → ℝ) : Matrix V V ℝ :=
  fun x y => ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = x),
    k ℓ * ((if G.tgt ℓ = y then 1 else 0) - (if x = y then 1 else 0))

omit [DecidableEq A] in
theorem generator_mulVec (G : MarkovGraph V A) (k : A → ℝ) (h : V → ℝ) (x : V) :
    (generator G k *ᵥ h) x =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = x), k ℓ * (h (G.tgt ℓ) - h x) := by
  simp only [Matrix.mulVec, dotProduct, generator, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq A] in
theorem generator_vecMul (G : MarkovGraph V A) (k : A → ℝ) (π : V → ℝ) (y : V) :
    (π ᵥ* generator G k) y =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.tgt ℓ = y), k ℓ * π (G.src ℓ) -
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = y), k ℓ * π y := by
  have step : (π ᵥ* generator G k) y = ∑ ℓ, π (G.src ℓ) *
      (k ℓ * ((if G.tgt ℓ = y then 1 else 0) - (if G.src ℓ = y then 1 else 0))) := by
    simp only [Matrix.vecMul, dotProduct, generator, Finset.mul_sum]
    rw [← Finset.sum_fiberwise Finset.univ G.src]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun ℓ hℓ => ?_))
    rw [Finset.mem_filter] at hℓ
    rw [hℓ.2]
  rw [step, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  by_cases h1 : G.tgt ℓ = y <;> by_cases h2 : G.src ℓ = y
  · subst h2; simp [h1]
  · simp [h1, h2]; ring
  · subst h2; simp [h1]; ring
  · simp [h1, h2]

/-! ## Uniqueness -/

omit [DecidableEq A] in
/-- A positive normaliser gives a tree with all rates positive. -/
theorem exists_positive_tree (G : MarkovGraph V A) (k : A → ℝ) (hk : ∀ ℓ, 0 ≤ k ℓ)
    (hZ : 0 < G.kingAltmanNormaliser k) :
    ∃ (s₀ : V) (T : {w // w ≠ s₀} → A), G.IsInTree s₀ T ∧ ∀ w, 0 < k (T w) := by
  classical
  unfold kingAltmanNormaliser at hZ
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ.ne'
  unfold kingAltmanWeight at hs₀
  obtain ⟨T, hTmem, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs₀
  rw [Finset.mem_filter] at hTmem
  refine ⟨s₀, T, hTmem.2, fun w => lt_of_le_of_ne (hk _) ?_⟩
  exact (Finset.prod_ne_zero_iff.1 hT w (Finset.mem_univ w)).symm

omit [DecidableEq A] in
/-- **Maximum principle**: a function harmonic for the rates attains its maximum at the root of a
positive tree. -/
theorem le_root_of_harmonic (G : MarkovGraph V A) (k : A → ℝ) (hk : ∀ ℓ, 0 ≤ k ℓ) (s₀ : V)
    (T : {w // w ≠ s₀} → A) (hT : G.IsInTree s₀ T) (hpos : ∀ w, 0 < k (T w)) (g : V → ℝ)
    (hg : ∀ x, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = x), k ℓ * (g (G.tgt ℓ) - g x) = 0)
    (x : V) : g x ≤ g s₀ := by
  obtain ⟨xm, -, hxm⟩ := Finset.exists_max_image Finset.univ g ⟨s₀, Finset.mem_univ _⟩
  have hstep : ∀ z, g z = g xm → g (G.treeStep s₀ T z) = g xm := by
    intro z hz
    by_cases hzs : z = s₀
    · simp only [treeStep, hzs, dite_true]
      rw [← hzs, hz]
    · have hsum := hg z
      rw [hz] at hsum
      have hnonpos : ∀ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = z),
          k ℓ * (g (G.tgt ℓ) - g xm) ≤ 0 := fun ℓ _ =>
        mul_nonpos_of_nonneg_of_nonpos (hk ℓ) (by linarith [hxm (G.tgt ℓ) (Finset.mem_univ _)])
      have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).1 hsum (T ⟨z, hzs⟩)
        (by simp [hT.1 ⟨z, hzs⟩])
      have hkpos := hpos ⟨z, hzs⟩
      simp only [treeStep, hzs, dite_false]
      rcases mul_eq_zero.1 hzero with h | h
      · linarith
      · linarith
  have hiter : ∀ n : ℕ, g ((G.treeStep s₀ T)^[n] xm) = g xm := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  obtain ⟨n, hn⟩ := hT.2 xm
  have hroot := hiter n
  rw [hn] at hroot
  rw [hroot]
  exact hxm x (Finset.mem_univ x)

omit [DecidableEq A] in
/-- The right kernel of the generator consists of constants. -/
theorem eq_root_of_mulVec_eq_zero (G : MarkovGraph V A) (k : A → ℝ) (hk : ∀ ℓ, 0 ≤ k ℓ)
    (s₀ : V) (T : {w // w ≠ s₀} → A) (hT : G.IsInTree s₀ T) (hpos : ∀ w, 0 < k (T w))
    (h : V → ℝ) (hh : generator G k *ᵥ h = 0) (x : V) : h x = h s₀ := by
  have hg : ∀ x, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = x), k ℓ * (h (G.tgt ℓ) - h x) = 0 :=
    fun x => by rw [← generator_mulVec, hh]; rfl
  have hg' : ∀ x, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = x),
      k ℓ * ((-h) (G.tgt ℓ) - (-h) x) = 0 := fun x => by
    have hx := hg x
    calc ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = x), k ℓ * ((-h) (G.tgt ℓ) - (-h) x)
        = -∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = x), k ℓ * (h (G.tgt ℓ) - h x) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun ℓ _ => ?_)
          simp only [Pi.neg_apply]
          ring
      _ = 0 := by rw [hx, neg_zero]
  have hle := le_root_of_harmonic G k hk s₀ T hT hpos h hg x
  have hge := le_root_of_harmonic G k hk s₀ T hT hpos (-h) hg' x
  simp only [Pi.neg_apply, neg_le_neg_iff] at hge
  exact le_antisymm hle hge

omit [DecidableEq A] in
theorem finrank_ker_generator (G : MarkovGraph V A) (k : A → ℝ) (hk : ∀ ℓ, 0 ≤ k ℓ)
    (s₀ : V) (T : {w // w ≠ s₀} → A) (hT : G.IsInTree s₀ T) (hpos : ∀ w, 0 < k (T w)) :
    Module.finrank ℝ (LinearMap.ker (generator G k).mulVecLin) = 1 := by
  have hone : (fun _ => (1 : ℝ)) ∈ LinearMap.ker (generator G k).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext x
    rw [generator_mulVec]
    simp
  have hne : (⟨_, hone⟩ : LinearMap.ker (generator G k).mulVecLin) ≠ 0 := by
    intro h0
    have := congrArg (fun v : LinearMap.ker (generator G k).mulVecLin => (v : V → ℝ) s₀) h0
    simp at this
  rw [finrank_eq_one_iff_of_nonzero' _ hne]
  intro w
  refine ⟨(w : V → ℝ) s₀, ?_⟩
  have hw := w.2
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
  ext x
  simp [eq_root_of_mulVec_eq_zero G k hk s₀ T hT hpos w hw x]

omit [DecidableEq V] in
theorem finrank_ker_transpose (Q : Matrix V V ℝ) :
    Module.finrank ℝ (LinearMap.ker Qᵀ.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker Q.mulVecLin) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker Qᵀ.mulVecLin
  have h3 : Qᵀ.rank = Q.rank := Matrix.rank_transpose Q
  unfold Matrix.rank at h3
  omega

omit [DecidableEq A] in
/-- Every balanced vector is in the left kernel of the generator. -/
theorem vecMul_eq_zero_of_balance (G : MarkovGraph V A) (k : A → ℝ) (π : V → ℝ)
    (hπ : ∀ s, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = s), k ℓ * π s =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.tgt ℓ = s), k ℓ * π (G.src ℓ)) :
    π ∈ LinearMap.ker (generator G k)ᵀ.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
  funext y
  rw [generator_vecMul, hπ y, sub_self]
  rfl

end MarkovChainTreeProof

open Matrix MarkovGraph MarkovChainTreeProof in
/-- **The Markov chain tree theorem**, proved: for nonnegative rates with positive normaliser,
every stationary distribution is `π_s = ρ_s / Z`. -/
theorem markovChainTreeTheorem_proved {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    [DecidableEq A] (G : MarkovGraph V A) : MarkovChainTreeTheorem G := by
  intro k hk hZ π hπ s
  obtain ⟨s₀, T, hT, hpos⟩ := exists_positive_tree G k hk hZ
  have hρker : (fun s => G.kingAltmanWeight s k) ∈
      LinearMap.ker (generator G k)ᵀ.mulVecLin :=
    vecMul_eq_zero_of_balance G k _ (tree_balance G k)
  have hπker : π ∈ LinearMap.ker (generator G k)ᵀ.mulVecLin :=
    vecMul_eq_zero_of_balance G k π hπ.2.2
  have hρne : (⟨_, hρker⟩ : LinearMap.ker (generator G k)ᵀ.mulVecLin) ≠ 0 := by
    intro h0
    have hzero : ∀ x, G.kingAltmanWeight x k = 0 := fun x => by
      have := congrArg (fun v : LinearMap.ker (generator G k)ᵀ.mulVecLin => (v : V → ℝ) x) h0
      simpa using this
    have hZ0 : G.kingAltmanNormaliser k = 0 := by
      unfold kingAltmanNormaliser
      simp [hzero]
    linarith
  have hdim : Module.finrank ℝ (LinearMap.ker (generator G k)ᵀ.mulVecLin) = 1 := by
    rw [finrank_ker_transpose, finrank_ker_generator G k hk s₀ T hT hpos]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hρne).1 hdim ⟨π, hπker⟩
  have hπx : ∀ x, π x = c * G.kingAltmanWeight x k := fun x => by
    have := congrArg (fun v : LinearMap.ker (generator G k)ᵀ.mulVecLin => (v : V → ℝ) x) hc
    simpa using this.symm
  have hsum : c * G.kingAltmanNormaliser k = 1 := by
    rw [← hπ.2.1]
    unfold kingAltmanNormaliser
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => (hπx x).symm)
  rw [hπx s, eq_div_iff hZ.ne']
  calc c * G.kingAltmanWeight s k * G.kingAltmanNormaliser k
      = G.kingAltmanWeight s k * (c * G.kingAltmanNormaliser k) := by ring
    _ = G.kingAltmanWeight s k := by rw [hsum, mul_one]

end EnhancerChannels
