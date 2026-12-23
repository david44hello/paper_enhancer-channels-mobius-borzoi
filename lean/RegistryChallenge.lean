-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# At least three enhancer channels: rational collapse, kinetic tiers and Radon bounds

The compared statements of *Mammalian Enhancers Use at Least Three Channels While Zero-Shot Borzoi Collapses to One* by
Dave Goel: Theorems 1A, 1B, 2, 3A, 3B, 4A, 4B and 5, and the bounds on `r*` for the printed values of Tables 3 and 4.
The file imports Mathlib only.

* First come the definitions: Möbius maps, activity tables and their tiers, Markov graphs with stationary distributions,
  quasilinear cofactor models, the profile-likelihood statistic, tests and detection thresholds.
* `ForsterTheorem` is a definition of type `Prop` that states a result of another author. Only `thm3B_spectral_bound` has it
  as a hypothesis.
* Then come twenty-eight theorems with open proofs. The library `EnhancerChannels` proves them.

The statements are about tables of real numbers and about Gaussian or asymptotically Gaussian errors. No statement speaks about
measured data, except that Tables 3 and 4 enter with their printed point values.

Outside the range for which a definition is meant, Lean still gives a value: a quotient by zero, the logarithm of zero and the
infimum of the empty set are `0`. The theorems name the range of all parameters.
-/

@[expose] public section

namespace EnhancerChannels

section Definitions

open Matrix

/-! ## Cross-ratio and Möbius maps -/

/-- The cross-ratio `CR(y₁, y₂; y₃, y₄) = (y₁ - y₃)(y₂ - y₄) / ((y₁ - y₄)(y₂ - y₃))`, for `y₁ ≠ y₄` and
`y₂ ≠ y₃`. -/
noncomputable def crossRatio (y₁ y₂ y₃ y₄ : ℝ) : ℝ :=
  (y₁ - y₃) * (y₂ - y₄) / ((y₁ - y₄) * (y₂ - y₃))

/-- A real Möbius map `y ↦ (α y + β) / (γ y + δ)`, given by its four coefficients. The theorems ask for a determinant that is
positive or not zero. -/
structure Mobius where
  /-- the coefficient `α` -/
  α : ℝ
  /-- the coefficient `β` -/
  β : ℝ
  /-- the coefficient `γ` -/
  γ : ℝ
  /-- the coefficient `δ` -/
  δ : ℝ

namespace Mobius

/-- The value `(α y + β) / (γ y + δ)`. -/
noncomputable def eval (g : Mobius) (y : ℝ) : ℝ := (g.α * y + g.β) / (g.γ * y + g.δ)

/-- `det g = α δ - β γ`; the map lies in `PGL₂⁺(ℝ)` when `det g > 0`. -/
def det (g : Mobius) : ℝ := g.α * g.δ - g.β * g.γ

/-- `g` has no pole on the set `S`: its denominator `γ y + δ` does not vanish there. -/
def PoleFreeOn (g : Mobius) (S : Set ℝ) : Prop := ∀ y ∈ S, g.γ * y + g.δ ≠ 0

/-- The composition `g ∘ h` away from poles (product of the coefficient matrices). -/
def comp (g h : Mobius) : Mobius :=
  ⟨g.α * h.α + g.β * h.γ, g.α * h.β + g.β * h.δ, g.γ * h.α + g.δ * h.γ, g.γ * h.β + g.δ * h.δ⟩

/-- The inverse map, for `det g ≠ 0` and away from poles (adjugate coefficients `(δ, -β, -γ, α)`). -/
def inv (g : Mobius) : Mobius := ⟨g.δ, -g.β, -g.γ, g.α⟩

/-- Equality in `PGL₂(ℝ)`: the coefficient vectors are proportional by a nonzero scalar. -/
def ProjEq (g h : Mobius) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ h.α = c * g.α ∧ h.β = c * g.β ∧ h.γ = c * g.γ ∧ h.δ = c * g.δ

end Mobius

/-! ## Activity matrices -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A positive activity matrix: `Y e p > 0` for every enhancer `e` and promoter `p`. -/
def IsPositive (Y : Matrix ι κ ℝ) : Prop := ∀ e p, 0 < Y e p

/-- Column `p` of `Y` takes at least `n` distinct values. -/
def ColumnHasDistinct (Y : Matrix ι κ ℝ) (n : ℕ) (p : κ) : Prop :=
  n ≤ (Set.range fun e => Y e p).ncard

/-- The Hadamard-lifted matrix `M_pq = [1, Y·p, Y·q, Y·p ⊙ Y·q] ∈ ℝ^{E×4}`. -/
def hadamardLift (Y : Matrix ι κ ℝ) (p q : κ) : Matrix ι (Fin 4) ℝ :=
  fun e => ![1, Y e p, Y e q, Y e p * Y e q]

/-- The null vector `(-β, -α, δ, γ)` attached to a Möbius map `g`. -/
def nullVector (g : Mobius) : Fin 4 → ℝ := ![-g.β, -g.α, g.δ, g.γ]

/-- All columns are strictly comonotonic with matching tie classes:
`Y e₁ p < Y e₂ p ↔ Y e₁ q < Y e₂ q` for all `e₁, e₂, p, q`. -/
def StrictlyComonotone (Y : Matrix ι κ ℝ) : Prop :=
  ∀ e₁ e₂ p q, Y e₁ p < Y e₂ p ↔ Y e₁ q < Y e₂ q

/-- The interval `[min_e u_e, max_e u_e]` spanned by finitely many latent strengths. -/
def sampleHull (u : ι → ℝ) : Set ℝ := {y | ∃ e₁ e₂, u e₁ ≤ y ∧ y ≤ u e₂}

/-! ## The four statements of Theorem 1B -/

/-- Theorem 1B(1): an activating positive-coefficient King–Altman realization. -/
def ActivatingKARealization (Y : Matrix ι κ ℝ) : Prop :=
  ∃ (u : ι → ℝ) (a b c : κ → ℝ), (∀ e, 0 ≤ u e) ∧
    (∀ p, 0 < a p ∧ 0 < b p ∧ 0 < c p ∧ 0 < b p - a p * c p) ∧
    ∀ e p, Y e p = (a p + b p * u e) / (1 + c p * u e)

/-- Theorem 1B(2): a pole-free `PGL₂⁺(ℝ)` latent realization `Y e p = g_p (u_e)`. -/
def PoleFreePGLRealization (Y : Matrix ι κ ℝ) : Prop :=
  ∃ (u : ι → ℝ) (g : κ → Mobius),
    (∀ p, 0 < (g p).det ∧ (g p).PoleFreeOn (sampleHull u)) ∧ ∀ e p, Y e p = (g p).eval (u e)

/-- The conditions of Theorem 1B(3) on one Möbius map `g` for the pair `(p, q)`:
`det g > 0`, its vector `(-β, -α, δ, γ)` lies in `ker M_pq`, and `γ Y_ep + δ` is nonzero with
constant sign across the enhancers. -/
def IsOrientedNullMap (Y : Matrix ι κ ℝ) (p q : κ) (g : Mobius) : Prop :=
  0 < g.det ∧ hadamardLift Y p q *ᵥ nullVector g = 0 ∧
    ((∀ e, 0 < g.γ * Y e p + g.δ) ∨ (∀ e, g.γ * Y e p + g.δ < 0))

/-- Theorem 1B(3): for every promoter pair, `rank M_pq = 3` and its (one-dimensional) kernel is
spanned by the vector of an oriented null map. -/
def HadamardRankThreeOriented (Y : Matrix ι κ ℝ) : Prop :=
  ∀ p q, (hadamardLift Y p q).rank = 3 ∧ ∃ g : Mobius, IsOrientedNullMap Y p q g

/-- Theorem 1B(4): strict comonotonicity with matching tie classes and equality of the
cross-ratios of every four enhancers taking distinct values in column `p`. -/
def CrossRatioInvariant (Y : Matrix ι κ ℝ) : Prop :=
  StrictlyComonotone Y ∧
    ∀ (p q : κ) (e₁ e₂ e₃ e₄ : ι), [Y e₁ p, Y e₂ p, Y e₃ p, Y e₄ p].Nodup →
      crossRatio (Y e₁ p) (Y e₂ p) (Y e₃ p) (Y e₄ p) =
        crossRatio (Y e₁ q) (Y e₂ q) (Y e₃ q) (Y e₄ q)

/-- The gauge map `ψ_{λ,s,V*}(v) = λ v / (1 - v / V*) + s` of the proof of Theorem 1B. -/
noncomputable def gaugeMap (lam s Vstar v : ℝ) : ℝ := lam * v / (1 - v / Vstar) + s

/-- For maps with `det g_p > 0`, the smallest pole beyond `V_max` of the shifted maps `v ↦ g_p(m₀ + v)`, and `+∞` if there is
none: `V⁺_pole` in the proof of Theorem 1B. This is an extended real number. -/
noncomputable def polePlus (g : κ → Mobius) (m₀ Vmax : ℝ) : EReal :=
  sInf {x | ∃ p, ∃ v : ℝ, x = v ∧ Vmax < v ∧ (g p).γ * (m₀ + v) + (g p).δ = 0}

/-- The pole of `v ↦ g(m₀ + v)` in the coordinate `x = ψ_{λ,0,V*}(v)`. The formula also covers a pole at `v = ∞`
(`γ = 0`), which goes to `x = -λ V*`. There must be no pole at `v = V*`. -/
noncomputable def gaugePole (g : Mobius) (m₀ lam Vstar : ℝ) : ℝ :=
  -(lam * Vstar * (g.γ * m₀ + g.δ)) / (g.γ * (m₀ + Vstar) + g.δ)

/-- The zero of `v ↦ g(m₀ + v)` in the coordinate `x = ψ_{λ,0,V*}(v)`. The formula also covers a zero at `v = ∞` (`α = 0`), which
goes to `x = -λ V*`. There must be no zero at `v = V*`. -/
noncomputable def gaugeZero (g : Mobius) (m₀ lam Vstar : ℝ) : ℝ :=
  -(lam * Vstar * (g.α * m₀ + g.β)) / (g.α * (m₀ + Vstar) + g.β)

/-- `s_max(λ, V*)`: the minimum over the promoters, at least one, of `|pole|` and, if the zero is negative, `|zero|`. -/
noncomputable def sMax (g : κ → Mobius) (m₀ lam Vstar : ℝ) : ℝ :=
  ⨅ p, min |gaugePole (g p) m₀ lam Vstar|
    (if gaugeZero (g p) m₀ lam Vstar < 0 then |gaugeZero (g p) m₀ lam Vstar|
      else |gaugePole (g p) m₀ lam Vstar|)

/-! ## The kinetic tiers of Section 3 -/

/-- `𝒴₄`: positive matrices whose columns each take at least `4` distinct values. -/
def Y4 : Set (Matrix ι κ ℝ) := {Y | IsPositive Y ∧ ∀ p, ColumnHasDistinct Y 4 p}

/-- Tier 1 (multiplicative): `Y e p = u_e v_p` with `u_e, v_p > 0`. -/
def Tier1 : Set (Matrix ι κ ℝ) :=
  {Y | ∃ (u : ι → ℝ) (v : κ → ℝ), (∀ e, 0 < u e) ∧ (∀ p, 0 < v p) ∧ ∀ e p, Y e p = u e * v p}

/-- Tier 2 (activating single-step King–Altman): `Y e p = (a_p + b_p u_e)/(1 + c_p u_e)` with
`a_p, b_p, c_p ≥ 0`, `b_p - a_p c_p > 0`, and enhancer strengths `u_e ≥ 0` (as in Theorem 1A). -/
def Tier2 : Set (Matrix ι κ ℝ) :=
  {Y | ∃ (u : ι → ℝ) (a b c : κ → ℝ), (∀ e, 0 ≤ u e) ∧
    (∀ p, 0 ≤ a p ∧ 0 ≤ b p ∧ 0 ≤ c p ∧ 0 < b p - a p * c p) ∧
    ∀ e p, Y e p = (a p + b p * u e) / (1 + c p * u e)}

/-- Tier 2B: `Y e p = f_p (u_e)` for strictly increasing `f_p : ℝ → ℝ_{>0}`. -/
def Tier2B : Set (Matrix ι κ ℝ) :=
  {Y | ∃ (u : ι → ℝ) (f : κ → ℝ → ℝ), (∀ p, StrictMono (f p) ∧ ∀ x, 0 < f p x) ∧
    ∀ e p, Y e p = f p (u e)}

/-- The weak variant of Tier 2B: `Y e p = f_p (u_e)` for weakly non-decreasing
`f_p : ℝ → ℝ_{>0}`. -/
def Tier2BWeak : Set (Matrix ι κ ℝ) :=
  {Y | ∃ (u : ι → ℝ) (f : κ → ℝ → ℝ), (∀ p, Monotone (f p) ∧ ∀ x, 0 < f p x) ∧
    ∀ e p, Y e p = f p (u e)}

/-- A strict `2 × 2` rank reversal: `Y e₁ p > Y e₂ p` and `Y e₁ q < Y e₂ q`. -/
def HasStrictReversal (Y : Matrix ι κ ℝ) : Prop :=
  ∃ e₁ e₂ p q, Y e₂ p < Y e₁ p ∧ Y e₁ q < Y e₂ q

/-! ## Markov promoter graphs (Theorem 1A) -/

/-- A directed Markov graph: states `V`, arcs `A`, each arc with a source and a target (parallel arcs and loops allowed). The
theorems assume finitely many states and arcs. -/
structure MarkovGraph (V A : Type*) where
  /-- the source state of an arc -/
  src : A → V
  /-- the target state of an arc -/
  tgt : A → V

namespace MarkovGraph

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- Strong connectivity: every state reaches every state along arcs. -/
def StronglyConnected (G : MarkovGraph V A) : Prop :=
  ∀ v w, Relation.ReflTransGen (fun x y => ∃ ℓ, G.src ℓ = x ∧ G.tgt ℓ = y) v w

/-- `π` is a stationary distribution for rates `k`: nonnegative, summing to `1`, and balancing
the probability flux out of and into every state. -/
def IsStationary (G : MarkovGraph V A) (k : A → ℝ) (π : V → ℝ) : Prop :=
  (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1 ∧
    ∀ s, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = s), k ℓ * π s =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.tgt ℓ = s), k ℓ * π (G.src ℓ)

/-- Rates `k_ℓ(u) = k⁰_ℓ + γ_ℓ u`, affine in the enhancer strength `u`. -/
def affineRate (k₀ γ : A → ℝ) (u : ℝ) : A → ℝ := fun ℓ => k₀ ℓ + γ ℓ * u

/-- Transcriptional output: `∑_s r_s π_s + ∑_ℓ φ_ℓ k_ℓ π_{src ℓ}`. -/
def readout (G : MarkovGraph V A) (r : V → ℝ) (φ : A → ℝ) (k : A → ℝ) (π : V → ℝ) : ℝ :=
  ∑ s, r s * π s + ∑ ℓ, φ ℓ * k ℓ * π (G.src ℓ)

end MarkovGraph

/-! ## The three-state Pol II cycle (Theorem 2) -/

/-- Parameters of one promoter's Pol II cycle `S₀ → S₁ → S₂ → S₀` (with `S₁ → S₀`):
`k_on = α₀ + α₁ u`, `k_rel = β₀ + β₁ u`, `k_term`, `k_off`. -/
structure PolIIParams where
  /-- recruitment intercept -/
  α₀ : ℝ
  /-- recruitment slope -/
  α₁ : ℝ
  /-- pause-release intercept -/
  β₀ : ℝ
  /-- pause-release slope -/
  β₁ : ℝ
  /-- termination rate -/
  kTerm : ℝ
  /-- unbinding rate -/
  kOff : ℝ

namespace PolIIParams

/-- `k_on(u) = α₀ + α₁ u`. -/
def kOn (P : PolIIParams) (u : ℝ) : ℝ := P.α₀ + P.α₁ * u

/-- `k_rel(u) = β₀ + β₁ u`. -/
def kRel (P : PolIIParams) (u : ℝ) : ℝ := P.β₀ + P.β₁ * u

/-- The King–Altman steady-state flux of Theorem 2,
`k_term k_on k_rel / (k_term (k_off + k_rel) + k_on (k_term + k_rel))`. -/
noncomputable def flux (P : PolIIParams) (u : ℝ) : ℝ :=
  P.kTerm * P.kOn u * P.kRel u /
    (P.kTerm * (P.kOff + P.kRel u) + P.kOn u * (P.kTerm + P.kRel u))

/-- Rate constants of a Pol II cycle whose recruitment the enhancer accelerates:
`k_term > 0`, `k_off ≥ 0`, `α₀, β₀, β₁ ≥ 0`, `α₁ > 0`, and `k_rel` not identically zero. -/
def Admissible (P : PolIIParams) : Prop :=
  0 < P.kTerm ∧ 0 ≤ P.kOff ∧ 0 ≤ P.α₀ ∧ 0 < P.α₁ ∧ 0 ≤ P.β₀ ∧ 0 ≤ P.β₁ ∧ 0 < P.β₀ + P.β₁

end PolIIParams

/-! ## Quasilinear cofactor models (Section 4) -/

/-- The latent cofactor space `ℝ^r`. -/
abbrev Latent (r : ℕ) := EuclideanSpace ℝ (Fin r)

/-- `Y` lies in the quasilinear `r`-cofactor class: `Y e p = F_p(u_e)` for `u_e ∈ ℝ^r`, where
every strict superlevel set `{F_p > t}` and strict sublevel set `{F_p < t}` is convex as a subset
of `conv{u_e}`. -/
def IsQuasilinear (r : ℕ) (Y : Matrix ι κ ℝ) : Prop :=
  ∃ (u : ι → Latent r) (F : κ → Latent r → ℝ),
    (∀ p (t : ℝ), Convex ℝ {x | x ∈ convexHull ℝ (Set.range u) ∧ t < F p x} ∧
      Convex ℝ {x | x ∈ convexHull ℝ (Set.range u) ∧ F p x < t}) ∧
    ∀ e p, Y e p = F p (u e)

/-- Model A (monotone `r`-cofactor linear index): `Y e p = f_p(⟪w_p, u_e⟫)` with
`f_p : ℝ → ℝ_{>0}` strictly increasing (not necessarily continuous) and signed weights `w_p`. -/
def IsModelA (r : ℕ) (Y : Matrix ι κ ℝ) : Prop :=
  ∃ (u : ι → Latent r) (w : κ → Latent r) (f : κ → ℝ → ℝ),
    (∀ p, StrictMono (f p) ∧ ∀ x, 0 < f p x) ∧ ∀ e p, Y e p = f p (inner ℝ (w p) (u e))

/-- Model B (`r`-cofactor rational King–Altman): `Y e p = (a_p + ⟪b_p, u_e⟫)/(1 + ⟪c_p, u_e⟫)`
with `1 + ⟪c_p, x⟫ > 0` on `conv{u_e}`. -/
def IsModelB (r : ℕ) (Y : Matrix ι κ ℝ) : Prop :=
  ∃ (u : ι → Latent r) (a : κ → ℝ) (b c : κ → Latent r),
    (∀ p, ∀ x ∈ convexHull ℝ (Set.range u), 0 < 1 + inner ℝ (c p) x) ∧
    ∀ e p, Y e p = (a p + inner ℝ (b p) (u e)) / (1 + inner ℝ (c p) (u e))

/-- The cofactor dimension `r*(Y)`: the least `r` for which `Y` lies in the quasilinear `r`-cofactor class. Such an `r`
exists for every `Y` (first part of `thm3A_radon_bound`), so the infimum is a minimum. -/
noncomputable def cofactorDim (Y : Matrix ι κ ℝ) : ℕ := sInf {r | IsQuasilinear r Y}

/-- Promoter `p` strictly separates the enhancer sets `A` and `B`, in one orientation or the
other: `min_A Y_·p > max_B Y_·p` or `min_B Y_·p > max_A Y_·p`. The sets are meant to be nonempty. -/
def SeparatesCut (Y : Matrix ι κ ℝ) (A B : Finset ι) (p : κ) : Prop :=
  (∀ a ∈ A, ∀ b ∈ B, Y b p < Y a p) ∨ (∀ a ∈ A, ∀ b ∈ B, Y a p < Y b p)

/-- A Radon-bipartition witness on `E₀`: every non-trivial bipartition `{A, E₀ \ A}` of `E₀` is
strictly separated by some promoter. -/
def RadonWitness [DecidableEq ι] (Y : Matrix ι κ ℝ) (E₀ : Finset ι) : Prop :=
  ∀ A ⊆ E₀, A.Nonempty → (E₀ \ A).Nonempty → ∃ p, SeparatesCut Y A (E₀ \ A) p

/-- The threshold sign matrix `S_ij = sgn(Y_{row i, col j} - t_{col j})` of a submatrix with rows `row : m → ι` and columns
`col : n → κ`, which may repeat. Its entries are `1` and `-1` if no entry of the submatrix meets its threshold, as Theorem 3B
assumes. -/
noncomputable def signMatrix {m n : Type*} (Y : Matrix ι κ ℝ) (t : κ → ℝ) (row : m → ι)
    (col : n → κ) : Matrix m n ℝ :=
  fun i j => ((SignType.sign (Y (row i) (col j) - t (col j)) : SignType) : ℝ)

/-- The sign-rank of a sign matrix: the least rank of a real matrix whose entries have the same
signs. -/
noncomputable def signRank {m n : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) : ℕ :=
  sInf {k | ∃ M : Matrix m n ℝ, M.rank = k ∧ ∀ i j, SignType.sign (M i j) = SignType.sign (S i j)}

/-- The spectral (`ℓ²` operator) norm `‖S‖_op` of a real matrix. -/
noncomputable def specNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (S : Matrix m n ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)‖

/-- **Forster's theorem** (J. Comput. System Sci. 65 (2002), 612–625): every sign matrix `S ∈ {-1, +1}^{m × n}` with `m, n ≥ 1` has
`sign-rank(S) ≥ √(mn) / ‖S‖_op`. -/
def ForsterTheorem : Prop :=
  ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ S : Matrix (Fin m) (Fin n) ℝ, (∀ i j, S i j = 1 ∨ S i j = -1) →
    Real.sqrt (m * n) / specNorm S ≤ signRank S

/-! ## The projective profile-likelihood statistic (Theorem 4A) -/

/-- The admissible pairs `(g, y)` of Theorem 4A: `y_e > 0`, `g ∈ PGL₂⁺(ℝ)` without a pole on `[min_e y_e, max_e y_e]`,
and `g(y_e) > 0`. -/
def AdmissiblePair (g : Mobius) (y : ι → ℝ) : Prop :=
  (∀ e, 0 < y e) ∧ 0 < g.det ∧ g.PoleFreeOn (sampleHull y) ∧ ∀ e, 0 < g.eval (y e)

/-- The weighted sum of squares of Theorem 4A for log-activities `Lp, Lq` with positive standard deviations `σp, σq`. -/
noncomputable def projectiveObjective (Lp Lq σp σq : ι → ℝ) (g : Mobius) (y : ι → ℝ) : ℝ :=
  ∑ e, ((Lp e - Real.log (y e)) ^ 2 / σp e ^ 2 + (Lq e - Real.log (g.eval (y e))) ^ 2 / σq e ^ 2)

/-- The exact symmetric projective profile-likelihood statistic `Q_PGL(p, q)`: the infimum of the weighted sum of squares
over all admissible pairs, for positive standard deviations. -/
noncomputable def profileStatistic (Lp Lq σp σq : ι → ℝ) : ℝ :=
  sInf {x | ∃ (g : Mobius) (y : ι → ℝ), AdmissiblePair g y ∧ x = projectiveObjective Lp Lq σp σq g y}

/-- The chi-square law with `k` degrees of freedom: the law of `∑ z_i²` for `k` independent standard normal variables. -/
noncomputable def chiSquare (k : ℕ) : MeasureTheory.Measure ℝ :=
  (MeasureTheory.Measure.pi fun _ : Fin k => ProbabilityTheory.gaussianReal 0 1).map fun z => ∑ i, z i ^ 2

instance isProbabilityMeasure_chiSquare (k : ℕ) : MeasureTheory.IsProbabilityMeasure (chiSquare k) :=
  (MeasureTheory.Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable fun z : Fin k → ℝ => ∑ i, z i ^ 2).aemeasurable).2 inferInstance

/-! ## Detection thresholds (Theorem 4B) -/

/-- The law of the log-activity table with mean `L`: independent entries `N(L e p, σ²/B)`, the noise of a mean over `B ≥ 1`
barcodes. -/
noncomputable def observationLaw (σ : ℝ) (B : ℕ) (L : ι → κ → ℝ) : MeasureTheory.Measure (ι → κ → ℝ) :=
  MeasureTheory.Measure.pi fun e => MeasureTheory.Measure.pi fun p =>
    ProbabilityTheory.gaussianReal (L e p) (Real.toNNReal (σ ^ 2 / B))

/-- There is a (possibly randomized) test `φ` of `H₀` against `H₁` with both error probabilities at most `α`, for every mean
table in `H₀` and in `H₁`. `φ x` is the probability of rejecting `H₀` when `x` is observed. -/
def HasTest (σ : ℝ) (B : ℕ) (H₀ H₁ : Set (ι → κ → ℝ)) (α : ℝ) : Prop :=
  ∃ φ : (ι → κ → ℝ) → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
    (∀ L ∈ H₀, ∫ x, φ x ∂(observationLaw σ B L) ≤ α) ∧
    ∀ L ∈ H₁, ∫ x, (1 - φ x) ∂(observationLaw σ B L) ≤ α

/-- The minimax detection threshold: the infimum of the margins `δ > 0` for which `H₀` can be tested against `H₁ δ` with both
errors at most `α`. The theorems prove that there is such a margin. -/
noncomputable def detectionThreshold (σ : ℝ) (B : ℕ) (H₀ : Set (ι → κ → ℝ)) (H₁ : ℝ → Set (ι → κ → ℝ)) (α : ℝ) :
    ℝ :=
  sInf {δ | 0 < δ ∧ HasTest σ B H₀ (H₁ δ) α}

/-- The log-activity tables of the activating one-dimensional models: `exp(L)` lies in Tier 2B. -/
def activatingNull : Set (ι → κ → ℝ) := {L | (fun e p => Real.exp (L e p)) ∈ (Tier2B : Set (Matrix ι κ ℝ))}

/-- The same for weakly non-decreasing responses. -/
def activatingNullWeak : Set (ι → κ → ℝ) :=
  {L | (fun e p => Real.exp (L e p)) ∈ (Tier2BWeak : Set (Matrix ι κ ℝ))}

/-- A swap with log-margin `δ > 0` on the quadruple `(e₁, e₂, p, q)`: `e₁` is above `e₂` by at least `δ` in column `p` and below it
by at least `δ` in column `q`. -/
def SwapWithMargin (L : ι → κ → ℝ) (δ : ℝ) (e₁ e₂ : ι) (p q : κ) : Prop :=
  δ ≤ L e₁ p - L e₂ p ∧ δ ≤ L e₂ q - L e₁ q

/-- Pre-selected columns and orientations for the bipartitions of `d + 1` enhancers: column `k` has the high side `A k`, and
every bipartition into two nonempty parts belongs to exactly one column. So there are `2^d - 1` distinct columns. -/
def IsOrientedCutSystem {d : ℕ} (A : κ → Finset (Fin (d + 1))) : Prop :=
  (∀ k, (A k).Nonempty ∧ (A k)ᶜ.Nonempty) ∧
    ∀ S : Finset (Fin (d + 1)), S.Nonempty → Sᶜ.Nonempty → ∃! k, A k = S ∨ A k = Sᶜ

/-- The null hypothesis of Theorem 4B(2): `exp(L)` is a Model A table with at most `d - 1` cofactors. -/
def modelANull (d : ℕ) : Set (Fin (d + 1) → κ → ℝ) :=
  {L | ∃ r ≤ d - 1, IsModelA r (fun e p => Real.exp (L e p))}

/-- The alternative of Theorem 4B(2): `r* ≥ d`, and in every column `k` each enhancer of `A k` is
above each other one by at least the log-margin `δ > 0`. For an oriented cut system this separates every bipartition. -/
def radonAlternative {d : ℕ} (A : κ → Finset (Fin (d + 1))) (δ : ℝ) : Set (Fin (d + 1) → κ → ℝ) :=
  {L | d ≤ cofactorDim (fun e p => Real.exp (L e p) : Matrix (Fin (d + 1)) κ ℝ) ∧
    ∀ k, ∀ a ∈ A k, ∀ b ∉ A k, δ ≤ L a k - L b k}

/-! ## Response functions of one promoter (Theorem 1A) -/

/-- The activating subclass of Theorem 1A as functions of the enhancer strength `u ≥ 0`:
`(a + b u)/(1 + c u)` with `a, b, c ≥ 0` and `b - a c > 0`. -/
def activatingResponses : Set (NNReal → ℝ) :=
  {f | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < b - a * c ∧ ∀ u : NNReal, f u = (a + b * u) / (1 + c * u)}

/-- Multiplicative scaling `b u` with `b > 0`. -/
def multiplicativeResponses : Set (NNReal → ℝ) := {f | ∃ b : ℝ, 0 < b ∧ ∀ u : NNReal, f u = b * u}

/-- Additive basal-plus-enhancer scaling `a + b u` with `a ≥ 0` and `b > 0`. -/
def additiveResponses : Set (NNReal → ℝ) := {f | ∃ a b : ℝ, 0 ≤ a ∧ 0 < b ∧ ∀ u : NNReal, f u = a + b * u}

/-- Two-state telegraph bursting: `r k_on / (k_on + k_off)` with `k_on = k₀ + γ u`, `r, γ, k_off > 0` and `k₀ ≥ 0`. -/
def telegraphResponses : Set (NNReal → ℝ) :=
  {f | ∃ r k₀ γ kOff : ℝ, 0 < r ∧ 0 ≤ k₀ ∧ 0 < γ ∧ 0 < kOff ∧
    ∀ u : NNReal, f u = r * (k₀ + γ * u) / (k₀ + γ * u + kOff)}

/-- Equilibrium Shea–Ackers recruitment at a single site: `(r₀ + r₁ K u)/(1 + K u)` with `r₁ > r₀ ≥ 0` and `K > 0`. -/
def sheaAckersResponses : Set (NNReal → ℝ) :=
  {f | ∃ r₀ r₁ K : ℝ, 0 ≤ r₀ ∧ r₀ < r₁ ∧ 0 < K ∧ ∀ u : NNReal, f u = (r₀ + r₁ * K * u) / (1 + K * u)}

/-- The hypotheses of Theorem 1A(1) on one promoter: a strongly connected graph, the enhancer acts linearly, with nonnegative
intercept and slope, on arcs out of the one state `uStar`, all other arcs have positive constant rates, and the readout weights are nonnegative. Arcs that leave
`uStar` without enhancer input have `γ = 0`. -/
structure IsSingleStateInput {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : MarkovGraph V A) (uStar : V) (k₀ γ : A → ℝ) (r : V → ℝ) (φ : A → ℝ) : Prop where
  connected : G.StronglyConnected
  input : ∀ ℓ, G.src ℓ = uStar → 0 ≤ k₀ ℓ ∧ 0 ≤ γ ℓ
  other : ∀ ℓ, G.src ℓ ≠ uStar → 0 < k₀ ℓ ∧ γ ℓ = 0
  readout_nonneg : (∀ s, 0 ≤ r s) ∧ ∀ ℓ, 0 ≤ φ ℓ

/-- The responses of driven promoter cycles with input at a single state (Theorem 1A(1)), for graphs whose arcs join different
states: the readout at the stationary distribution, as a function of `u ≥ 0`. -/
def cycleResponses : Set (NNReal → ℝ) :=
  {f | ∃ (S N : ℕ) (G : MarkovGraph (Fin S) (Fin N)) (uStar : Fin S) (k₀ γ : Fin N → ℝ) (r : Fin S → ℝ)
      (φ : Fin N → ℝ), (∀ ℓ, G.src ℓ ≠ G.tgt ℓ) ∧ IsSingleStateInput G uStar k₀ γ r φ ∧
      ∀ u : NNReal, ∃ π, G.IsStationary (MarkovGraph.affineRate k₀ γ u) π ∧
        f u = G.readout r φ (MarkovGraph.affineRate k₀ γ u) π}

/-! ## Calibration links (Theorem 5) -/

/-- The matrix `K` of the proof of Theorem 5, `(1, x', y', x'y') ↦ (C_p x' + D_p)(C_q y' + D_q) (1, x, y, xy)`, as a map of null
vectors. For links with positive determinant and without a pole on the interval of their column, `c` is a null relation in the
old coordinates iff `calibrationMatrix h_p h_q *ᵥ c` is one in the new. -/
def calibrationMatrix (hp hq : Mobius) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a := hp.inv; let b := hq.inv
  !![a.δ * b.δ, a.β * b.δ, a.δ * b.β, a.β * b.β;
     a.γ * b.δ, a.α * b.δ, a.γ * b.β, a.α * b.β;
     a.δ * b.γ, a.β * b.γ, a.δ * b.α, a.β * b.α;
     a.γ * b.γ, a.α * b.γ, a.γ * b.α, a.α * b.α]

/-! ## The printed log-activity tables -/

/-- Table 3 (human K562 `100x100`, held-out barcode Half B): `log(activity)` point values,
rows `E0, E1, E2`, columns `P0, P1, P2`. -/
noncomputable def humanLogTable : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-3.133, 0.557, -0.645;
     -5.520, -1.486, -1.363;
     -4.508, 1.418, 0.721]

/-- Table 4 (mouse ESC *Tfcp2l1*, held-out replicate `br3`): `log(activity)` point values,
rows `E017, E086, E170, E263`, columns `P007, P012, P013, P014, P025, P033`. -/
noncomputable def mouseLogTable : Matrix (Fin 4) (Fin 6) ℝ :=
  !![0.396, 2.868, 2.161, 1.570, 2.000, -0.071;
     -1.498, -2.945, -2.847, -3.543, 0.396, 0.327;
     1.991, -0.087, -1.989, -2.661, 0.457, -3.470;
     0.370, -3.289, -2.178, -0.348, -1.004, -2.423]

end Definitions

/-! # The compared statements -/

open Matrix MarkovGraph MeasureTheory ProbabilityTheory Filter Topology

/-! ## Theorem 1A -/

/-- **Theorem 1A(1)**, the rational collapse and the trichotomy. The enhancer strength `u ≥ 0` enters linearly on arcs out of
one state `uStar` of a finite strongly connected Markov graph. The rates out of the other states are positive constants, and the
output weights are nonnegative. There are `a, b, c ≥ 0`, independent of `u`, such that for
every `u ≥ 0` the stationary distribution exists and is unique, `1 + c u > 0`, and the output is `(a + b u)/(1 + c u)`. This
function of `u` is strictly increasing if `b - a c > 0`, strictly decreasing if `b - a c < 0`, and constant if
`b - a c = 0`. -/
theorem thm1A_single_state {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (G : MarkovGraph V A)
    (uStar : V) (k₀ γ : A → ℝ) (r : V → ℝ) (φ : A → ℝ) (h : IsSingleStateInput G uStar k₀ γ r φ) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      (∀ u : ℝ, 0 ≤ u → 0 < 1 + c * u ∧ (∃! π, G.IsStationary (affineRate k₀ γ u) π) ∧
        ∀ π, G.IsStationary (affineRate k₀ γ u) π →
          G.readout r φ (affineRate k₀ γ u) π = (a + b * u) / (1 + c * u)) ∧
      (0 < b - a * c → StrictMonoOn (fun u => (a + b * u) / (1 + c * u)) (Set.Ici 0)) ∧
      (b - a * c < 0 → StrictAntiOn (fun u => (a + b * u) / (1 + c * u)) (Set.Ici 0)) ∧
      (b - a * c = 0 → ∀ u : ℝ, 0 ≤ u → (a + b * u) / (1 + c * u) = a) := by
  sorry

/-- **Theorem 1A(1)**, the repressing example: the two-state cycle with rate `1 + u` from state `0` to state `1` and rate `1`
back has for `u ≥ 0` one stationary distribution, and the occupancy of state `0` is `1/(2 + u)`. -/
theorem thm1A_repressing_example (u : ℝ) (hu : 0 ≤ u) :
    (∃! π, (⟨![0, 1], ![1, 0]⟩ : MarkovGraph (Fin 2) (Fin 2)).IsStationary ![1 + u, 1] π) ∧
    ∀ π, (⟨![0, 1], ![1, 0]⟩ : MarkovGraph (Fin 2) (Fin 2)).IsStationary ![1 + u, 1] π → π 0 = 1 / (2 + u) := by
  sorry

/-- **Theorem 1A(1)**, the activating subclass strictly contains multiplicative scaling, additive scaling, two-state telegraph
bursting, Shea–Ackers recruitment at a single site, and the activating responses of driven cycles whose arcs join different
states. All of these are sets of functions of `u ≥ 0`. -/
theorem thm1A_activating_subclass :
    multiplicativeResponses ⊂ activatingResponses ∧ additiveResponses ⊂ activatingResponses ∧
    telegraphResponses ⊂ activatingResponses ∧ sheaAckersResponses ⊂ activatingResponses ∧
    cycleResponses ∩ activatingResponses ⊂ activatingResponses := by
  sorry

/-- **Theorem 1A(2)**, input at the states of a set `U` of a finite strongly connected graph with at least one state, positive
constant rates out of the other states and nonnegative output weights: the output is `P(u)/Q(u)` for polynomials with nonnegative
coefficients and degree at most the number of states in `U`. This holds at every `u ≥ 0` at which the rates out of `U` are
positive, and there the stationary distribution exists and is unique. -/
theorem thm1A_multistate {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (G : MarkovGraph V A)
    (hconn : G.StronglyConnected) (hV : Nonempty V) (U : Finset V) (k₀ γ : A → ℝ)
    (hin : ∀ ℓ, G.src ℓ ∈ U → 0 ≤ k₀ ℓ ∧ 0 ≤ γ ℓ) (hother : ∀ ℓ, G.src ℓ ∉ U → 0 < k₀ ℓ ∧ γ ℓ = 0)
    (r : V → ℝ) (φ : A → ℝ) (hr : ∀ s, 0 ≤ r s) (hφ : ∀ ℓ, 0 ≤ φ ℓ) :
    ∃ P Q : Polynomial ℝ, (∀ i, 0 ≤ P.coeff i) ∧ (∀ i, 0 ≤ Q.coeff i) ∧ P.natDegree ≤ U.card ∧ Q.natDegree ≤ U.card ∧
      ∀ u : ℝ, 0 ≤ u → (∀ ℓ, G.src ℓ ∈ U → 0 < k₀ ℓ + γ ℓ * u) →
        0 < Q.eval u ∧ (∃! π, G.IsStationary (affineRate k₀ γ u) π) ∧
        ∀ π, G.IsStationary (affineRate k₀ γ u) π → G.readout r φ (affineRate k₀ γ u) π = P.eval u / Q.eval u := by
  sorry

/-! ## Theorem 1B -/

/-- **Theorem 1B**: for a positive table with at least four enhancers and two promoters, whose columns take at least four
distinct values each, the statements (1) to (4) are equivalent. -/
theorem thm1B_equivalence {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (hcol : ∀ p, ColumnHasDistinct Y 4 p) :
    List.TFAE [ActivatingKARealization Y, PoleFreePGLRealization Y, HadamardRankThreeOriented Y, CrossRatioInvariant Y] := by
  sorry

/-- **Theorem 1B(3)**, consequences, for a positive table with at least four distinct values in each column: with oriented null
maps `g p q` for all pairs, all columns have the same strict order and
the same ties, and `g p r = g q r ∘ g p q` in `PGL₂(ℝ)`. -/
theorem thm1B_cocycle {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (hcol : ∀ p, ColumnHasDistinct Y 4 p) (g : κ → κ → Mobius) (hg : ∀ p q, IsOrientedNullMap Y p q (g p q)) :
    (∀ p q e₁ e₂, Y e₁ p < Y e₂ p ↔ Y e₁ q < Y e₂ q) ∧ ∀ p q r, Mobius.ProjEq ((g q r).comp (g p q)) (g p r) := by
  sorry

/-- **Theorem 1B**, identification, for tables as in `thm1B_equivalence`: the strengths of two realizations as in (2) differ by one map in `PGL₂⁺(ℝ)` without a pole
on the interval of the strengths. -/
theorem thm1B_identification {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (hcol : ∀ p, ColumnHasDistinct Y 4 p) (u u' : ι → ℝ)
    (g g' : κ → Mobius) (hg : ∀ p, 0 < (g p).det ∧ (g p).PoleFreeOn (sampleHull u))
    (hg' : ∀ p, 0 < (g' p).det ∧ (g' p).PoleFreeOn (sampleHull u')) (hY : ∀ e p, Y e p = (g p).eval (u e))
    (hY' : ∀ e p, Y e p = (g' p).eval (u' e)) :
    ∃ φ : Mobius, 0 < φ.det ∧ φ.PoleFreeOn (sampleHull u) ∧ ∀ e, u' e = φ.eval (u e) := by
  sorry

/-- **Theorem 1B**, the physical gauge family, for tables as in `thm1B_equivalence` with oriented null maps from one reference
promoter, `λ > 0`, and the printed bounds `V* ∈ (V_max, V⁺_pole)` and `0 ≤ s < s_max(λ, V*)`. The
interval for `V*` is not empty and `s_max > 0`. Every point `(λ, s, V*)` of the region gives strengths
`u_e = ψ_{λ,s,V*}(v_e)` with smallest value `s` and a realization with `a_p, b_p, c_p > 0` and `b_p > a_p c_p`. Different
parameters give different strengths. -/
theorem thm1B_gauge_family {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (hpos : IsPositive Y)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (hcol : ∀ p, ColumnHasDistinct Y 4 p) (p₀ : κ) (g : κ → Mobius)
    (hg : ∀ p, IsOrientedNullMap Y p₀ p (g p)) (m₀ Vmax : ℝ) (hm₀ : IsLeast (Set.range fun e => Y e p₀) m₀)
    (hVmax : IsGreatest (Set.range fun e => Y e p₀ - m₀) Vmax) :
    ((Vmax : EReal) < polePlus g m₀ Vmax) ∧
    (∀ lam Vstar : ℝ, 0 < lam → Vmax < Vstar → (Vstar : EReal) < polePlus g m₀ Vmax →
      0 < sMax g m₀ lam Vstar ∧
      ∀ s, 0 ≤ s → s < sMax g m₀ lam Vstar →
        IsLeast (Set.range fun e => gaugeMap lam s Vstar (Y e p₀ - m₀)) s ∧
        ∃ a b c : κ → ℝ, (∀ p, 0 < a p ∧ 0 < b p ∧ 0 < c p ∧ 0 < b p - a p * c p) ∧
          ∀ e p, Y e p = (a p + b p * gaugeMap lam s Vstar (Y e p₀ - m₀)) /
            (1 + c p * gaugeMap lam s Vstar (Y e p₀ - m₀))) ∧
    ∀ lam s Vstar lam' s' Vstar' : ℝ, 0 < lam → Vmax < Vstar → 0 < lam' → Vmax < Vstar' →
      (∀ e, gaugeMap lam s Vstar (Y e p₀ - m₀) = gaugeMap lam' s' Vstar' (Y e p₀ - m₀)) →
      lam = lam' ∧ s = s' ∧ Vstar = Vstar' := by
  sorry

/-! ## Theorem 2 -/

/-- **Theorem 2**, the strict chain `𝒯₁ ⊊ 𝒯₂ ⊊ 𝒯₂B ⊊ 𝒴₄`, for every size `E, P ≥ 4`. -/
theorem thm2_strict_chain {ι κ : Type*} [Fintype ι] [Fintype κ] (hE : 4 ≤ Fintype.card ι) (hP : 4 ≤ Fintype.card κ) :
    Tier1 ∩ Y4 ⊂ (Tier2 ∩ Y4 : Set (Matrix ι κ ℝ)) ∧ Tier2 ∩ Y4 ⊂ (Tier2B ∩ Y4 : Set (Matrix ι κ ℝ)) ∧
    Tier2B ∩ Y4 ⊂ (Y4 : Set (Matrix ι κ ℝ)) := by
  sorry

/-- **Theorem 2**, the flux of the three-state Pol II cycle `S₀ → S₁ → S₂ → S₀` with unbinding `S₁ → S₀`, for nonnegative rates
with `k_term > 0`: if `k_on > 0` or `k_off + k_rel > 0`, there is one stationary distribution, and the flux `k_term π₂` has the
printed value. In the remaining case `k_on = k_off = k_rel = 0` the printed denominator is zero. -/
theorem thm2_polII_flux (kOn kRel kTerm kOff : ℝ) (hOn : 0 ≤ kOn) (hRel : 0 ≤ kRel) (hTerm : 0 < kTerm) (hOff : 0 ≤ kOff)
    (hlive : 0 < kOn ∨ 0 < kOff + kRel) :
    (∃! π, (⟨![0, 1, 2, 1], ![1, 2, 0, 0]⟩ : MarkovGraph (Fin 3) (Fin 4)).IsStationary ![kOn, kRel, kTerm, kOff] π) ∧
    ∀ π, (⟨![0, 1, 2, 1], ![1, 2, 0, 0]⟩ : MarkovGraph (Fin 3) (Fin 4)).IsStationary ![kOn, kRel, kTerm, kOff] π →
      kTerm * π 2 = kTerm * kOn * kRel / (kTerm * (kOff + kRel) + kOn * (kTerm + kRel)) := by
  sorry

/-- **Theorem 2**, the Pol II witness: column `p` is recruitment-only, column `q` is dual-step with `k_off > 0` and the two
non-cancellation conditions, and every other column is positive and strictly increasing in the strength. For any `E ≥ 4` distinct strengths
`u_e > 0` the table lies in Tier 2B, `rank M_pq = 4`, and the table is not in Tier 2. -/
theorem thm2_polII_witness {ι κ : Type*} [Fintype ι] [Fintype κ] (hE : 4 ≤ Fintype.card ι) (u : ι → ℝ)
    (hu : Function.Injective u) (hupos : ∀ e, 0 < u e) (Y : Matrix ι κ ℝ) (p q : κ) (P Q : PolIIParams)
    (hP : P.Admissible) (hQ : Q.Admissible) (hp : P.β₁ = 0) (hq : 0 < Q.β₁) (hqoff : 0 < Q.kOff)
    (hnc₁ : Q.kOff + Q.kRel (-Q.α₀ / Q.α₁) ≠ 0) (hnc₂ : Q.kOff + Q.kOn (-Q.β₀ / Q.β₁) ≠ 0)
    (hYp : ∀ e, Y e p = P.flux (u e)) (hYq : ∀ e, Y e q = Q.flux (u e))
    (hrest : ∀ p', p' ≠ p → p' ≠ q → (∀ e, 0 < Y e p') ∧ ∀ e₁ e₂, u e₁ < u e₂ → Y e₁ p' < Y e₂ p') :
    Y ∈ (Y4 ∩ Tier2B : Set (Matrix ι κ ℝ)) ∧ (hadamardLift Y p q).rank = 4 ∧ Y ∉ (Tier2 : Set (Matrix ι κ ℝ)) := by
  sorry

/-! ## Theorems 3A and 3B -/

/-- **Section 4**: Models A and B with `r` cofactors lie in the quasilinear class. So a lower bound on `r*` also bounds the
number of cofactors in each of the two models. -/
theorem models_quasilinear {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ℕ) (Y : Matrix ι κ ℝ)
    (h : IsModelA r Y ∨ IsModelB r Y) : IsQuasilinear r Y := by
  sorry

/-- **Theorem 3A**: the least number `r*(Y)` of cofactors of a quasilinear model exists for every table, and a set of `d + 1`
enhancers with `d ≥ 2`, for which every bipartition is strictly separated by some promoter, gives `r*(Y) ≥ d`. -/
theorem thm3A_radon_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (Y : Matrix ι κ ℝ) :
    IsQuasilinear (cofactorDim Y) Y ∧ (∀ r, IsQuasilinear r Y → cofactorDim Y ≤ r) ∧
    ∀ (d : ℕ) (E₀ : Finset ι), 2 ≤ d → E₀.card = d + 1 → RadonWitness Y E₀ → d ≤ cofactorDim Y := by
  sorry

/-- **Table 3**: the printed human point values form a Radon witness on three enhancers, and `r* ≥ 2` for them. -/
theorem table3_human_radon : RadonWitness (fun e p => Real.exp (humanLogTable e p)) Finset.univ ∧
    2 ≤ cofactorDim (fun e p => Real.exp (humanLogTable e p)) := by
  sorry

/-- **Table 4**, on which the title rests: the printed point values of the native mouse *Tfcp2l1* table form a Radon witness on four
enhancers, and `r* ≥ 3` for them. -/
theorem table4_mouse_radon : RadonWitness (fun e p => Real.exp (mouseLogTable e p)) Finset.univ ∧
    3 ≤ cofactorDim (fun e p => Real.exp (mouseLogTable e p)) := by
  sorry

/-- **Theorem 3B**, the sign-rank: for thresholds `t` that no entry of the submatrix meets, the sign matrix has sign-rank at
most `r + 1`. This holds for the whole quasilinear class with `r` cofactors, which contains Models A and B. -/
theorem thm3B_signRank {ι κ : Type*} [Fintype ι] [Fintype κ] {m n : Type*} [Fintype m] [Fintype n] (r : ℕ)
    (Y : Matrix ι κ ℝ) (t : κ → ℝ) (row : m → ι) (col : n → κ) (havoid : ∀ i j, Y (row i) (col j) ≠ t (col j))
    (h : IsQuasilinear r Y) : signRank (signMatrix Y t row col) ≤ r + 1 := by
  sorry

/-- **Theorem 3B**, the spectral bound `r*(Y) ≥ ⌈√(mn)/‖S(t)‖_op⌉ - 1` for `m, n ≥ 1` and thresholds that
no entry of the submatrix meets. Forster's theorem is a hypothesis. -/
theorem thm3B_spectral_bound (hF : ForsterTheorem) {ι κ : Type*} [Fintype ι] [Fintype κ] {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (Y : Matrix ι κ ℝ) (t : κ → ℝ) (row : Fin m → ι) (col : Fin n → κ)
    (havoid : ∀ i j, Y (row i) (col j) ≠ t (col j)) :
    ⌈Real.sqrt (m * n) / specNorm (signMatrix Y t row col)⌉ - 1 ≤ (cofactorDim Y : ℤ) := by
  sorry

/-! ## Theorem 4A -/

/-- **Theorem 4A**, symmetry: `Q_PGL(p, q) = Q_PGL(q, p)` for all data and all positive standard deviations. -/
theorem thm4A_symmetry {ι : Type*} [Fintype ι] (Lp Lq σp σq : ι → ℝ) (_hσp : ∀ e, 0 < σp e) (_hσq : ∀ e, 0 < σq e) :
    profileStatistic Lp Lq σp σq = profileStatistic Lq Lp σq σp := by
  sorry

/-- **Theorem 4A**, the involution: `(g, y) ↦ (g⁻¹, g(y))` maps admissible pairs to admissible pairs, and doing it twice gives
back `(g, y)`. -/
theorem thm4A_involution {ι : Type*} (g : Mobius) (y : ι → ℝ) (h : AdmissiblePair g y) :
    AdmissiblePair g.inv (fun e => g.eval (y e)) ∧ g.inv.inv = g ∧ ∀ e, g.inv.eval (g.eval (y e)) = y e := by
  sorry

/-- **Theorem 4A**: inverting `g` at a fixed `y` need not preserve admissibility. -/
theorem thm4A_inverse_not_admissible : ∃ (g : Mobius) (y : Fin 4 → ℝ), Function.Injective y ∧ AdmissiblePair g y ∧
    ¬ AdmissiblePair g.inv y := by
  sorry

/-- **Theorem 4A**, the limit law, for two different promoters, so that the two columns have separate errors. The true pair
`(g₀, y₀)` is admissible and `y₀` takes at least four distinct values. The standard deviations are `τ √v`. For every index `t`
the standardized errors `ζ t` are independent, and along the filter `l` the noise scale `τ` tends to `0` and each
standardized error converges in distribution to `N(0, 1)`. Gaussian errors are a special case. Then the statistic converges in
distribution to chi-square with `E - 3` degrees of freedom. -/
theorem thm4A_limit {ι : Type*} [Fintype ι] {T : Type*} {l : Filter T} (τ : T → ℝ) (hτ : ∀ t, 0 < τ t)
    (hτ0 : Tendsto τ l (𝓝 0)) (vp vq : ι → ℝ) (hvp : ∀ e, 0 < vp e) (hvq : ∀ e, 0 < vq e) (g₀ : Mobius) (y₀ : ι → ℝ)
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
  sorry

/-! ## Theorem 4B

A test may be randomized, and both of its error probabilities are at most `α`, uniformly over the null and over the
alternative. The constants `c` and `C` depend on nothing. -/

/-- **Theorem 4B(1)**: on a fixed quadruple the detection threshold for an activating-1D swap with log-margin `δ` is of order
`σ √(log(1/α)/B)`, for `0 < α < 1/4`. The null consists of the strictly increasing one-dimensional models, or of the weakly
increasing ones. -/
theorem thm4B_swap : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (σ : ℝ) (B : ℕ) (α : ℝ), 0 < σ → 1 ≤ B → 0 < α → α < 1 / 4 →
    ∀ H₀ : Set (Fin 2 → Fin 2 → ℝ), H₀ = activatingNull ∨ H₀ = activatingNullWeak →
      let rate := σ * Real.sqrt (Real.log (1 / α) / B)
      let H₁ := fun δ : ℝ => {L : Fin 2 → Fin 2 → ℝ | SwapWithMargin L δ 0 1 0 1 ∨ SwapWithMargin L δ 1 0 0 1}
      c * rate ≤ detectionThreshold σ B H₀ H₁ α ∧ detectionThreshold σ B H₀ H₁ α ≤ C * rate ∧
      ∀ δ, C * rate ≤ δ → HasTest σ B H₀ (H₁ δ) α := by
  sorry

/-- **Theorem 4B(1)**, search in the full matrix: for a swap at an unknown place of an `E × P` table with `E, P ≥ 2`
the threshold is of order `σ √((log(1/α) + log(E P))/B)`, for `0 < α < 1/4` and the same two nulls. -/
theorem thm4B_search : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (E P : ℕ) (σ : ℝ) (B : ℕ) (α : ℝ), 2 ≤ E → 2 ≤ P → 0 < σ → 1 ≤ B →
    0 < α → α < 1 / 4 → ∀ H₀ : Set (Fin E → Fin P → ℝ), H₀ = activatingNull ∨ H₀ = activatingNullWeak →
      let rate := σ * Real.sqrt ((Real.log (1 / α) + Real.log (E * P)) / B)
      let H₁ := fun δ : ℝ => {L : Fin E → Fin P → ℝ | ∃ e₁ e₂ p q, SwapWithMargin L δ e₁ e₂ p q}
      c * rate ≤ detectionThreshold σ B H₀ H₁ α ∧ detectionThreshold σ B H₀ H₁ α ≤ C * rate ∧
      ∀ δ, C * rate ≤ δ → HasTest σ B H₀ (H₁ δ) α := by
  sorry

/-- **Theorem 4B(2)**: with pre-selected columns and orientations for all `2^d - 1` bipartitions of `d + 1` enhancers, the
detection threshold for `r* ≥ d` against Model A with at most `d - 1` cofactors is of order `σ √((d + log(1/α))/B)`,
for `d ≥ 2` and `0 < α < 1/4`. The margin is the log-margin in every column. -/
theorem thm4B_radon : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (d N : ℕ) (A : Fin N → Finset (Fin (d + 1))) (σ : ℝ) (B : ℕ) (α : ℝ),
    2 ≤ d → IsOrientedCutSystem A → 0 < σ → 1 ≤ B → 0 < α → α < 1 / 4 →
      let rate := σ * Real.sqrt ((d + Real.log (1 / α)) / B)
      N = 2 ^ d - 1 ∧
      c * rate ≤ detectionThreshold σ B (modelANull d) (radonAlternative A) α ∧
      detectionThreshold σ B (modelANull d) (radonAlternative A) α ≤ C * rate ∧
      ∀ δ, C * rate ≤ δ → HasTest σ B (modelANull d) (radonAlternative A δ) α := by
  sorry

/-! ## Theorem 5 -/

/-- **Theorem 5(1)**: calibration links `h p` that increase strictly on the values of column `p` change neither the strict
reversals, for each quadruple, nor which promoters separate two sets of enhancers, nor the Radon witnesses. -/
theorem thm5_ordinal_invariance {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (Y : Matrix ι κ ℝ) (h : κ → ℝ → ℝ)
    (hh : ∀ p, StrictMonoOn (h p) (Set.range fun e => Y e p)) :
    (∀ e₁ e₂ p q, (h p (Y e₂ p) < h p (Y e₁ p) ∧ h q (Y e₁ q) < h q (Y e₂ q)) ↔ (Y e₂ p < Y e₁ p ∧ Y e₁ q < Y e₂ q)) ∧
    (HasStrictReversal (fun e p => h p (Y e p)) ↔ HasStrictReversal Y) ∧
    (∀ A B p, SeparatesCut (fun e p => h p (Y e p)) A B p ↔ SeparatesCut Y A B p) ∧
    ∀ E₀, RadonWitness (fun e p => h p (Y e p)) E₀ ↔ RadonWitness Y E₀ := by
  sorry

/-- **Theorem 5(2)**, cross-ratios: a Möbius map with nonzero determinant and without a pole at four distinct values preserves
their cross-ratio. -/
theorem thm5_crossRatio_invariance (h : Mobius) (hdet : h.det ≠ 0) (y₁ y₂ y₃ y₄ : ℝ) (hd : [y₁, y₂, y₃, y₄].Nodup)
    (hpole : ∀ y ∈ [y₁, y₂, y₃, y₄], h.γ * y + h.δ ≠ 0) :
    crossRatio (h.eval y₁) (h.eval y₂) (h.eval y₃) (h.eval y₄) = crossRatio y₁ y₂ y₃ y₄ := by
  sorry

/-- **Theorem 5(2)**, for tables in `𝒴₄` with `E ≥ 4` and `P ≥ 2` and for links `h p` in `PGL₂⁺(ℝ)` without a pole on the interval of their column and with positive calibrated
values: membership in Tier 2 and Hadamard rank `3` do not change, and an oriented null map `g` becomes `h_q ∘ g ∘ h_p⁻¹`. -/
theorem thm5_projective_invariance {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (hY : Y ∈ Y4)
    (hE : 4 ≤ Fintype.card ι) (hP : 2 ≤ Fintype.card κ) (h : κ → Mobius) (hdet : ∀ p, 0 < (h p).det)
    (hpole : ∀ p, (h p).PoleFreeOn (sampleHull fun e => Y e p)) (hpos' : IsPositive (fun e p => (h p).eval (Y e p))) :
    ((fun e p => (h p).eval (Y e p)) ∈ (Tier2 : Set (Matrix ι κ ℝ)) ↔ Y ∈ Tier2) ∧
    (∀ p q, (hadamardLift (fun e p => (h p).eval (Y e p)) p q).rank = 3 ↔ (hadamardLift Y p q).rank = 3) ∧
    ∀ p q g, IsOrientedNullMap Y p q g →
      IsOrientedNullMap (fun e p => (h p).eval (Y e p)) p q ((h q).comp (g.comp (h p).inv)) := by
  sorry

/-- **Theorem 5(2)**, covariance of the null line without a condition on its generator, for links in `PGL₂⁺(ℝ)` without a pole on
the interval of their column: the kernel of the lifted matrix of the
calibrated table is the image of the old kernel under one invertible matrix. -/
theorem thm5_kernel_covariance {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ) (h : κ → Mobius)
    (hdet : ∀ p, 0 < (h p).det) (hpole : ∀ p, (h p).PoleFreeOn (sampleHull fun e => Y e p)) (p q : κ) :
    IsUnit (calibrationMatrix (h p) (h q)).det ∧
    ∀ c : Fin 4 → ℝ, hadamardLift Y p q *ᵥ c = 0 ↔
      hadamardLift (fun e p => (h p).eval (Y e p)) p q *ᵥ (calibrationMatrix (h p) (h q) *ᵥ c) = 0 := by
  sorry
end EnhancerChannels
