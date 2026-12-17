-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Theorem 1A: King–Altman rational collapse (proofs)

Proofs of `thm1A_rational_collapse` and `thm1A_multistate_degree` of `Paper/Statements.lean`.

Route. The rate of every arc is the polynomial `k⁰_ℓ + γ_ℓ X` evaluated at `u`; each tree weight
`ρ_s` is then a polynomial (`weightPoly`) with nonnegative coefficients. In a tree rooted at `s`
only the arcs leaving the states of `U \ {s}` carry an `X`, so `deg ρ_s ≤ |U \ {s}|`. The
numerator `∑ r_s ρ_s + ∑ φ_ℓ k_ℓ ρ_{src ℓ}` and the normaliser `∑ ρ_s` therefore have degree at
most `|U|`. The cited Markov chain tree theorem `hMCT` gives `π = ρ / Z`, so the readout is
numerator / normaliser. Positivity of `Z` comes from an in-tree built from strong connectivity
(`exists_isInTree`). For `U = {u⋆}` the degree is at most `1`, which gives `(a + b u)/(1 + c u)`.
-/

@[expose] public section

namespace EnhancerChannels

open Polynomial MarkovGraph

namespace Thm1AProof

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]

/-! ### An in-tree from strong connectivity -/

/-- `w` reaches `s` along exactly `n` arcs of `G`. -/
def ReachIn (G : MarkovGraph V A) (s : V) : ℕ → V → Prop
  | 0, w => w = s
  | n + 1, w => ∃ ℓ, G.src ℓ = w ∧ ReachIn G s n (G.tgt ℓ)

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem exists_reachIn (G : MarkovGraph V A) (hconn : G.StronglyConnected) (s w : V) :
    ∃ n, ReachIn G s n w := by
  have h := hconn w s
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hac _ ih =>
    obtain ⟨ℓ, hsrc, htgt⟩ := hac
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ℓ, hsrc, ?_⟩
    rw [htgt]
    exact hn

omit [Fintype V] [Fintype A] in
/-- A strongly connected graph has an in-tree rooted at any state: at each `w ≠ s` pick an arc
that decreases the length of a shortest path to `s`. -/
theorem exists_isInTree (G : MarkovGraph V A) (hconn : G.StronglyConnected) (s : V) :
    ∃ T, G.IsInTree s T := by
  classical
  have hex := exists_reachIn G hconn s
  let d : V → ℕ := fun w => Nat.find (hex w)
  have hd_spec : ∀ w, ReachIn G s (d w) w := fun w => Nat.find_spec (hex w)
  have hd_min : ∀ w n, ReachIn G s n w → d w ≤ n := fun w n h => Nat.find_min' (hex w) h
  have hstep : ∀ w : {w // w ≠ s}, ∃ ℓ, G.src ℓ = w.1 ∧ d (G.tgt ℓ) < d w.1 := by
    intro w
    have h := hd_spec w.1
    obtain ⟨m, hm⟩ : ∃ m, d w.1 = m + 1 := by
      rcases hdw : d w.1 with _ | m
      · rw [hdw] at h
        exact absurd h w.2
      · exact ⟨m, rfl⟩
    rw [hm] at h
    obtain ⟨ℓ, hsrc, hreach⟩ := h
    have := hd_min _ _ hreach
    exact ⟨ℓ, hsrc, by omega⟩
  choose T hTsrc hTd using hstep
  refine ⟨T, hTsrc, ?_⟩
  have key : ∀ n w, d w ≤ n → ∃ m, (G.treeStep s T)^[m] w = s := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have h := hd_spec w
      rw [Nat.le_zero.mp hw] at h
      exact ⟨0, h⟩
    | succ n ih =>
      intro w hw
      by_cases hws : w = s
      · exact ⟨0, hws⟩
      · have hlt := hTd ⟨w, hws⟩
        dsimp only at hlt
        obtain ⟨m, hm⟩ := ih (G.tgt (T ⟨w, hws⟩)) (by omega)
        refine ⟨m + 1, ?_⟩
        have hstep1 : G.treeStep s T w = G.tgt (T ⟨w, hws⟩) := by
          simp [treeStep, hws]
        rw [Function.iterate_succ_apply, hstep1, hm]
  exact fun w => key (d w) w le_rfl

/-! ### Positivity of tree weights -/

theorem kingAltmanWeight_nonneg (G : MarkovGraph V A) (s : V) (k : A → ℝ)
    (hk : ∀ ℓ, 0 ≤ k ℓ) : 0 ≤ G.kingAltmanWeight s k := by
  unfold kingAltmanWeight
  exact Finset.sum_nonneg fun T _ => Finset.prod_nonneg fun w _ => hk _

theorem kingAltmanWeight_pos (G : MarkovGraph V A) (s : V) (k : A → ℝ) (hk : ∀ ℓ, 0 ≤ k ℓ)
    (T : {w // w ≠ s} → A) (hT : G.IsInTree s T) (hTpos : ∀ w, 0 < k (T w)) :
    0 < G.kingAltmanWeight s k := by
  classical
  unfold kingAltmanWeight
  refine lt_of_lt_of_le (Finset.prod_pos (s := Finset.univ) fun w _ => hTpos w) ?_
  exact Finset.single_le_sum (f := fun T => ∏ w, k (T w))
    (fun T _ => Finset.prod_nonneg fun w _ => hk _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)

theorem kingAltmanNormaliser_pos (G : MarkovGraph V A) (k : A → ℝ) (hk : ∀ ℓ, 0 ≤ k ℓ)
    (s : V) (hs : 0 < G.kingAltmanWeight s k) : 0 < G.kingAltmanNormaliser k := by
  unfold kingAltmanNormaliser
  exact lt_of_lt_of_le hs
    (Finset.single_le_sum (fun t _ => kingAltmanWeight_nonneg G t k hk) (Finset.mem_univ s))

/-! ### Polynomials with nonnegative coefficients -/

/-- All coefficients of `p` are nonnegative. -/
def NonnegCoeffs (p : ℝ[X]) : Prop := ∀ i, 0 ≤ p.coeff i

theorem nonnegCoeffs_C {a : ℝ} (ha : 0 ≤ a) : NonnegCoeffs (C a) := by
  intro i
  rw [coeff_C]
  split_ifs <;> simp [ha]

theorem nonnegCoeffs_one : NonnegCoeffs (1 : ℝ[X]) := by
  intro i
  rw [coeff_one]
  split_ifs <;> norm_num

theorem nonnegCoeffs_X : NonnegCoeffs (X : ℝ[X]) := by
  intro i
  rw [coeff_X]
  split_ifs <;> norm_num

theorem nonnegCoeffs_add {p q : ℝ[X]} (hp : NonnegCoeffs p) (hq : NonnegCoeffs q) :
    NonnegCoeffs (p + q) := fun i => by
  rw [coeff_add]
  exact add_nonneg (hp i) (hq i)

theorem nonnegCoeffs_mul {p q : ℝ[X]} (hp : NonnegCoeffs p) (hq : NonnegCoeffs q) :
    NonnegCoeffs (p * q) := fun i => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

theorem nonnegCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (h : ∀ i ∈ s, NonnegCoeffs (f i)) : NonnegCoeffs (∑ i ∈ s, f i) := fun n => by
  rw [finsetSum_coeff]
  exact Finset.sum_nonneg fun i hi => h i hi n

theorem nonnegCoeffs_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (h : ∀ i ∈ s, NonnegCoeffs (f i)) : NonnegCoeffs (∏ i ∈ s, f i) :=
  Finset.prod_induction f NonnegCoeffs (fun _ _ => nonnegCoeffs_mul) nonnegCoeffs_one h

/-! ### Rate, tree-weight, numerator and normaliser polynomials -/

/-- The rate `k⁰_ℓ + γ_ℓ X` of arc `ℓ`, as a polynomial in the enhancer strength. -/
noncomputable def ratePoly (k₀ γ : A → ℝ) (ℓ : A) : ℝ[X] := C (k₀ ℓ) + C (γ ℓ) * X

open Classical in
/-- The King–Altman tree weight `ρ_s` as a polynomial in the enhancer strength. -/
noncomputable def weightPoly (G : MarkovGraph V A) (k₀ γ : A → ℝ) (s : V) : ℝ[X] :=
  ∑ T ∈ Finset.univ.filter (fun T => G.IsInTree s T), ∏ w, ratePoly k₀ γ (T w)

/-- The normaliser `Z = ∑_s ρ_s` as a polynomial. -/
noncomputable def normPoly (G : MarkovGraph V A) (k₀ γ : A → ℝ) : ℝ[X] :=
  ∑ s, weightPoly G k₀ γ s

/-- The readout numerator `∑_s r_s ρ_s + ∑_ℓ φ_ℓ k_ℓ ρ_{src ℓ}` as a polynomial. -/
noncomputable def numPoly (G : MarkovGraph V A) (k₀ γ : A → ℝ) (r : V → ℝ) (φ : A → ℝ) :
    ℝ[X] :=
  ∑ s, C (r s) * weightPoly G k₀ γ s +
    ∑ ℓ, C (φ ℓ) * ratePoly k₀ γ ℓ * weightPoly G k₀ γ (G.src ℓ)

omit [Fintype A] in
theorem eval_ratePoly (k₀ γ : A → ℝ) (ℓ : A) (u : ℝ) :
    (ratePoly k₀ γ ℓ).eval u = affineRate k₀ γ u ℓ := by
  simp [ratePoly, affineRate]

theorem eval_weightPoly (G : MarkovGraph V A) (k₀ γ : A → ℝ) (s : V) (u : ℝ) :
    (weightPoly G k₀ γ s).eval u = G.kingAltmanWeight s (affineRate k₀ γ u) := by
  simp only [weightPoly, kingAltmanWeight, eval_finsetSum, eval_prod, eval_ratePoly]

theorem eval_normPoly (G : MarkovGraph V A) (k₀ γ : A → ℝ) (u : ℝ) :
    (normPoly G k₀ γ).eval u = G.kingAltmanNormaliser (affineRate k₀ γ u) := by
  simp only [normPoly, kingAltmanNormaliser, eval_finsetSum, eval_weightPoly]

theorem eval_numPoly (G : MarkovGraph V A) (k₀ γ : A → ℝ) (r : V → ℝ) (φ : A → ℝ) (u : ℝ) :
    (numPoly G k₀ γ r φ).eval u =
      ∑ s, r s * G.kingAltmanWeight s (affineRate k₀ γ u) +
        ∑ ℓ, φ ℓ * affineRate k₀ γ u ℓ * G.kingAltmanWeight (G.src ℓ) (affineRate k₀ γ u) := by
  simp only [numPoly, eval_add, eval_finsetSum, eval_mul, eval_C, eval_ratePoly,
    eval_weightPoly]

/-! ### Nonnegative coefficients -/

section Nonneg

variable (G : MarkovGraph V A) {k₀ γ : A → ℝ} (hkγ : ∀ ℓ, 0 ≤ k₀ ℓ ∧ 0 ≤ γ ℓ)
include hkγ

omit [Fintype A] in
theorem nonnegCoeffs_ratePoly (ℓ : A) : NonnegCoeffs (ratePoly k₀ γ ℓ) :=
  nonnegCoeffs_add (nonnegCoeffs_C (hkγ ℓ).1)
    (nonnegCoeffs_mul (nonnegCoeffs_C (hkγ ℓ).2) nonnegCoeffs_X)

theorem nonnegCoeffs_weightPoly (s : V) : NonnegCoeffs (weightPoly G k₀ γ s) :=
  nonnegCoeffs_sum _ _ fun T _ =>
    nonnegCoeffs_prod _ _ fun w _ => nonnegCoeffs_ratePoly hkγ (T w)

theorem nonnegCoeffs_normPoly : NonnegCoeffs (normPoly G k₀ γ) :=
  nonnegCoeffs_sum _ _ fun s _ => nonnegCoeffs_weightPoly G hkγ s

theorem nonnegCoeffs_numPoly {r : V → ℝ} {φ : A → ℝ} (hr : ∀ s, 0 ≤ r s)
    (hφ : ∀ ℓ, 0 ≤ φ ℓ) : NonnegCoeffs (numPoly G k₀ γ r φ) :=
  nonnegCoeffs_add
    (nonnegCoeffs_sum _ _ fun s _ =>
      nonnegCoeffs_mul (nonnegCoeffs_C (hr s)) (nonnegCoeffs_weightPoly G hkγ s))
    (nonnegCoeffs_sum _ _ fun ℓ _ =>
      nonnegCoeffs_mul (nonnegCoeffs_mul (nonnegCoeffs_C (hφ ℓ)) (nonnegCoeffs_ratePoly hkγ ℓ))
        (nonnegCoeffs_weightPoly G hkγ (G.src ℓ)))

end Nonneg

/-! ### Degree bounds -/

section Degree

variable (G : MarkovGraph V A) (U : Finset V) {k₀ γ : A → ℝ}
  (hU : ∀ ℓ, G.src ℓ ∉ U → γ ℓ = 0)
include hU

omit [Fintype V] [Fintype A] in
theorem natDegree_ratePoly_le_ite (ℓ : A) :
    (ratePoly k₀ γ ℓ).natDegree ≤ if G.src ℓ ∈ U then 1 else 0 := by
  split_ifs with h
  · unfold ratePoly
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · simp [ratePoly, hU ℓ h]

omit [Fintype A] in
theorem natDegree_treeProd_le (s : V) (T : {w // w ≠ s} → A)
    (hT : ∀ w, G.src (T w) = w.1) :
    (∏ w, ratePoly k₀ γ (T w)).natDegree ≤ (U.erase s).card := by
  classical
  calc (∏ w, ratePoly k₀ γ (T w)).natDegree
      ≤ ∑ w, (ratePoly k₀ γ (T w)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ w : {w // w ≠ s}, if w.1 ∈ U then 1 else 0 := by
        refine Finset.sum_le_sum fun w _ => ?_
        have h := natDegree_ratePoly_le_ite G U (k₀ := k₀) hU (T w)
        rwa [hT w] at h
    _ = (Finset.univ.filter fun w : {w // w ≠ s} => w.1 ∈ U).card := by
        rw [Finset.card_filter]
    _ ≤ (U.erase s).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
        intro w hw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hw
        have hw' : w.1 ∈ U := hw
        simp [hw', w.2]

theorem natDegree_weightPoly_le (s : V) :
    (weightPoly G k₀ γ s).natDegree ≤ (U.erase s).card := by
  classical
  unfold weightPoly
  refine natDegree_sum_le_of_forall_le _ _ fun T hT => ?_
  exact natDegree_treeProd_le G U hU s T (Finset.mem_filter.mp hT).2.1

theorem natDegree_normPoly_le : (normPoly G k₀ γ).natDegree ≤ U.card :=
  natDegree_sum_le_of_forall_le _ _ fun s _ =>
    (natDegree_weightPoly_le G U (k₀ := k₀) hU s).trans (Finset.card_erase_le)

theorem natDegree_numPoly_le (r : V → ℝ) (φ : A → ℝ) :
    (numPoly G k₀ γ r φ).natDegree ≤ U.card := by
  unfold numPoly
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_weightPoly_le G U (k₀ := k₀) hU s).trans Finset.card_erase_le)
  · refine natDegree_sum_le_of_forall_le _ _ fun ℓ _ => ?_
    refine natDegree_mul_le.trans ?_
    have h1 := (natDegree_C_mul_le (φ ℓ) (ratePoly k₀ γ ℓ)).trans
      (natDegree_ratePoly_le_ite G U (k₀ := k₀) hU ℓ)
    have h2 := natDegree_weightPoly_le G U (k₀ := k₀) hU (G.src ℓ)
    by_cases hmem : G.src ℓ ∈ U
    · simp only [hmem, ↓reduceIte] at h1
      have h3 := Finset.card_erase_add_one hmem
      omega
    · simp only [hmem, ↓reduceIte] at h1
      have h3 : (U.erase (G.src ℓ)).card ≤ U.card := Finset.card_erase_le
      omega

end Degree

/-! ### The readout as numerator over normaliser -/

/-- With the cited Markov chain tree theorem, at any `u` where the rates are nonnegative and the
normaliser is positive, the readout at every stationary distribution is `N(u) / Z(u)`. -/
theorem readout_eq_eval_div (G : MarkovGraph V A) (hMCT : MarkovChainTreeTheorem G)
    (k₀ γ : A → ℝ) (r : V → ℝ) (φ : A → ℝ) (u : ℝ)
    (hk : ∀ ℓ, 0 ≤ affineRate k₀ γ u ℓ) (hZ : 0 < (normPoly G k₀ γ).eval u)
    (π : V → ℝ) (hπ : G.IsStationary (affineRate k₀ γ u) π) :
    G.readout r φ (affineRate k₀ γ u) π =
      (numPoly G k₀ γ r φ).eval u / (normPoly G k₀ γ).eval u := by
  rw [eval_normPoly] at hZ ⊢
  have hπs := hMCT _ hk hZ π hπ
  rw [eval_numPoly, readout, eq_div_iff hZ.ne', add_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [hπs s]
    field_simp
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hπs (G.src ℓ)]
    field_simp

/-! ### The common polynomial package -/

/-- The polynomial package shared by both parts: numerator and normaliser polynomials with
nonnegative coefficients and degree at most `|U|`, the normaliser polynomial evaluating to `Z`,
and the readout equal to their quotient wherever `hMCT` applies. -/
theorem exists_readout_polys (G : MarkovGraph V A) (hMCT : MarkovChainTreeTheorem G)
    (U : Finset V) (k₀ γ : A → ℝ)
    (hout : ∀ ℓ, G.src ℓ ∈ U → 0 ≤ k₀ ℓ ∧ 0 ≤ γ ℓ)
    (hother : ∀ ℓ, G.src ℓ ∉ U → 0 < k₀ ℓ ∧ γ ℓ = 0)
    (r : V → ℝ) (φ : A → ℝ) (hr : ∀ s, 0 ≤ r s) (hφ : ∀ ℓ, 0 ≤ φ ℓ) :
    ∃ N Z : ℝ[X], NonnegCoeffs N ∧ NonnegCoeffs Z ∧ N.natDegree ≤ U.card ∧
      Z.natDegree ≤ U.card ∧
      (∀ u, Z.eval u = G.kingAltmanNormaliser (affineRate k₀ γ u)) ∧
      ∀ u, (∀ ℓ, 0 ≤ affineRate k₀ γ u ℓ) → 0 < Z.eval u →
        ∀ π : V → ℝ, G.IsStationary (affineRate k₀ γ u) π →
          G.readout r φ (affineRate k₀ γ u) π = N.eval u / Z.eval u := by
  have hU : ∀ ℓ, G.src ℓ ∉ U → γ ℓ = 0 := fun ℓ h => (hother ℓ h).2
  have hkγ : ∀ ℓ, 0 ≤ k₀ ℓ ∧ 0 ≤ γ ℓ := by
    intro ℓ
    by_cases h : G.src ℓ ∈ U
    · exact hout ℓ h
    · exact ⟨(hother ℓ h).1.le, (hother ℓ h).2.ge⟩
  exact ⟨numPoly G k₀ γ r φ, normPoly G k₀ γ, nonnegCoeffs_numPoly G hkγ hr hφ,
    nonnegCoeffs_normPoly G hkγ, natDegree_numPoly_le G U (k₀ := k₀) hU r φ, natDegree_normPoly_le G U (k₀ := k₀) hU,
    eval_normPoly G k₀ γ, fun u hk hZ π hπ => readout_eq_eval_div G hMCT k₀ γ r φ u hk hZ π hπ⟩

/-! ### Degree-one polynomials and the orientation trichotomy -/

theorem eval_of_natDegree_le_one {p : ℝ[X]} (h : p.natDegree ≤ 1) (u : ℝ) :
    p.eval u = p.coeff 0 + p.coeff 1 * u := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

/-- The sign of `b - a c` decides the monotonicity of `u ↦ (a + b u)/(1 + c u)` on `u ≥ 0`. -/
theorem mobius_trichotomy (a b c : ℝ) (hc : 0 ≤ c) :
    (0 < b - a * c → StrictMonoOn (fun u => (a + b * u) / (1 + c * u)) (Set.Ici 0)) ∧
    (b - a * c < 0 → StrictAntiOn (fun u => (a + b * u) / (1 + c * u)) (Set.Ici 0)) ∧
    (b - a * c = 0 → ∀ u : ℝ, 0 ≤ u → (a + b * u) / (1 + c * u) = a) := by
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 < 1 + c * u := fun u hu => by nlinarith
  refine ⟨fun h u hu v hv huv => ?_, fun h u hu v hv huv => ?_, fun h u hu => ?_⟩
  · simp only [Set.mem_Ici] at hu hv
    dsimp only
    rw [div_lt_div_iff₀ (hpos u hu) (hpos v hv)]
    nlinarith [mul_pos h (sub_pos.2 huv)]
  · simp only [Set.mem_Ici] at hu hv
    dsimp only
    rw [div_lt_div_iff₀ (hpos v hv) (hpos u hu)]
    nlinarith [mul_pos (neg_pos.2 h) (sub_pos.2 huv)]
  · rw [div_eq_iff (hpos u hu).ne']
    linear_combination u * h

end Thm1AProof

open Thm1AProof

section Thm1A

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

-- The binder `[DecidableEq A]` is part of the paper statements (it is a section variable of
-- `Paper/Statements.lean`), so it is kept for identity of the statement types although the
-- proofs do not need it.
set_option linter.unusedSectionVars false in
/-- **Theorem 1A(1)** (exact degree-`(1,1)` rational collapse and orientation trichotomy). -/
theorem thm1A_rational_collapse_proved (G : MarkovGraph V A) (hconn : G.StronglyConnected)
    (hMCT : MarkovChainTreeTheorem G) (uStar : V) (k₀ γ : A → ℝ)
    (hout : ∀ ℓ, G.src ℓ = uStar → 0 ≤ k₀ ℓ ∧ 0 ≤ γ ℓ)
    (hother : ∀ ℓ, G.src ℓ ≠ uStar → 0 < k₀ ℓ ∧ γ ℓ = 0)
    (r : V → ℝ) (φ : A → ℝ) (hr : ∀ s, 0 ≤ r s) (hφ : ∀ ℓ, 0 ≤ φ ℓ) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      (∀ u : ℝ, 0 ≤ u → 0 < 1 + c * u ∧
        ∀ π : V → ℝ, G.IsStationary (affineRate k₀ γ u) π →
          G.readout r φ (affineRate k₀ γ u) π = (a + b * u) / (1 + c * u)) ∧
      (0 < b - a * c → StrictMonoOn (fun u => (a + b * u) / (1 + c * u)) (Set.Ici 0)) ∧
      (b - a * c < 0 → StrictAntiOn (fun u => (a + b * u) / (1 + c * u)) (Set.Ici 0)) ∧
      (b - a * c = 0 → ∀ u : ℝ, 0 ≤ u → (a + b * u) / (1 + c * u) = a) := by
  have hout' : ∀ ℓ, G.src ℓ ∈ ({uStar} : Finset V) → 0 ≤ k₀ ℓ ∧ 0 ≤ γ ℓ :=
    fun ℓ h => hout ℓ (Finset.mem_singleton.mp h)
  have hother' : ∀ ℓ, G.src ℓ ∉ ({uStar} : Finset V) → 0 < k₀ ℓ ∧ γ ℓ = 0 :=
    fun ℓ h => hother ℓ fun h' => h (Finset.mem_singleton.mpr h')
  obtain ⟨N, Z, hNnn, hZnn, hNdeg, hZdeg, hZeval, hread⟩ :=
    exists_readout_polys G hMCT {uStar} k₀ γ hout' hother' r φ hr hφ
  rw [Finset.card_singleton] at hNdeg hZdeg
  -- the rates are nonnegative for `u ≥ 0`
  have hk : ∀ u : ℝ, 0 ≤ u → ∀ ℓ, 0 ≤ affineRate k₀ γ u ℓ := by
    intro u hu ℓ
    unfold affineRate
    by_cases h : G.src ℓ = uStar
    · obtain ⟨h1, h2⟩ := hout ℓ h
      positivity
    · obtain ⟨h1, h2⟩ := hother ℓ h
      rw [h2, zero_mul, add_zero]
      exact h1.le
  -- `Z(u) ≥ ρ_{u⋆}(u) > 0`: an in-tree rooted at `u⋆` uses only constant positive rates
  obtain ⟨T, hT⟩ := exists_isInTree G hconn uStar
  have hZpos : ∀ u : ℝ, 0 ≤ u → 0 < Z.eval u := by
    intro u hu
    rw [hZeval]
    refine kingAltmanNormaliser_pos G _ (hk u hu) uStar
      (kingAltmanWeight_pos G uStar _ (hk u hu) T hT fun w => ?_)
    have hsrc : G.src (T w) ≠ uStar := by rw [hT.1 w]; exact w.2
    obtain ⟨h1, h2⟩ := hother (T w) hsrc
    simp [affineRate, h1, h2]
  have hZ0 : 0 < Z.coeff 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact hZpos 0 le_rfl
  have hc : 0 ≤ Z.coeff 1 / Z.coeff 0 := div_nonneg (hZnn 1) hZ0.le
  refine ⟨N.coeff 0 / Z.coeff 0, N.coeff 1 / Z.coeff 0, Z.coeff 1 / Z.coeff 0,
    div_nonneg (hNnn 0) hZ0.le, div_nonneg (hNnn 1) hZ0.le, hc, ?_,
    mobius_trichotomy _ _ _ hc⟩
  intro u hu
  have hden : 0 < 1 + Z.coeff 1 / Z.coeff 0 * u := by
    have := mul_nonneg hc hu
    linarith
  refine ⟨hden, fun π hπ => ?_⟩
  rw [hread u (hk u hu) (hZpos u hu) π hπ, eval_of_natDegree_le_one hNdeg,
    eval_of_natDegree_le_one hZdeg]
  field_simp

set_option linter.unusedSectionVars false in
/-- **Theorem 1A(2)** (multi-state degree-`(m,m)` bound). -/
theorem thm1A_multistate_degree_proved (G : MarkovGraph V A) (hconn : G.StronglyConnected)
    (hMCT : MarkovChainTreeTheorem G) (U : Finset V) (k₀ γ : A → ℝ)
    (hout : ∀ ℓ, G.src ℓ ∈ U → 0 ≤ k₀ ℓ ∧ 0 ≤ γ ℓ)
    (hother : ∀ ℓ, G.src ℓ ∉ U → 0 < k₀ ℓ ∧ γ ℓ = 0)
    (r : V → ℝ) (φ : A → ℝ) (hr : ∀ s, 0 ≤ r s) (hφ : ∀ ℓ, 0 ≤ φ ℓ) :
    ∃ P Q : Polynomial ℝ, (∀ i, 0 ≤ P.coeff i) ∧ (∀ i, 0 ≤ Q.coeff i) ∧
      P.natDegree ≤ U.card ∧ Q.natDegree ≤ U.card ∧
      ∀ u : ℝ, 0 ≤ u → (∀ ℓ, G.src ℓ ∈ U → 0 < k₀ ℓ + γ ℓ * u) →
        0 < Q.eval u ∧ ∀ π : V → ℝ, G.IsStationary (affineRate k₀ γ u) π →
          G.readout r φ (affineRate k₀ γ u) π = P.eval u / Q.eval u := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · -- no states: no stationary distribution exists (`∑ π = 0 ≠ 1`)
    refine ⟨0, 1, by simp, nonnegCoeffs_one, by simp, by simp, fun u _ _ => ⟨by simp, ?_⟩⟩
    intro π hπ
    have h := hπ.2.1
    simp at h
  · obtain ⟨N, Z, hNnn, hZnn, hNdeg, hZdeg, hZeval, hread⟩ :=
      exists_readout_polys G hMCT U k₀ γ hout hother r φ hr hφ
    refine ⟨N, Z, hNnn, hZnn, hNdeg, hZdeg, fun u _ hpos => ?_⟩
    have hrate : ∀ ℓ, 0 < affineRate k₀ γ u ℓ := by
      intro ℓ
      by_cases h : G.src ℓ ∈ U
      · exact hpos ℓ h
      · obtain ⟨h1, h2⟩ := hother ℓ h
        simp [affineRate, h1, h2]
    obtain ⟨T, hT⟩ := exists_isInTree G hconn v₀
    have hZ : 0 < Z.eval u := by
      rw [hZeval]
      exact kingAltmanNormaliser_pos G _ (fun ℓ => (hrate ℓ).le) v₀
        (kingAltmanWeight_pos G v₀ _ (fun ℓ => (hrate ℓ).le) T hT fun w => hrate _)
    exact ⟨hZ, hread u (fun ℓ => (hrate ℓ).le) hZ⟩

end Thm1A

end EnhancerChannels
