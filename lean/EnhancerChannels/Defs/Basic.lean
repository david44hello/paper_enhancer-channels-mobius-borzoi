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
# The definitions that the compared statements use

* Cross-ratios and real Möbius maps, given by four coefficients.
* Activity matrices `Y : Matrix ι κ ℝ`, rows = enhancers, columns = promoters, and the four statements of Theorem 1B.
* The kinetic tiers of Section 3.
* Markov promoter graphs with their stationary distributions and readouts (Theorem 1A), and the three-state Pol II cycle
  (Theorem 2).
* Quasilinear cofactor models, the cofactor dimension `r*`, Radon witnesses and sign matrices (Theorems 3A and 3B). The
  one result of another author, `ForsterTheorem`, is a definition of type `Prop`.
* The profile-likelihood statistic of Theorem 4A, and tests and detection thresholds of Theorem 4B.
* Response functions of one promoter (Theorem 1A), calibration links (Theorem 5) and the printed tables.

Outside the range for which a definition is meant, Lean still gives a value: a quotient by zero, the logarithm of zero and
the infimum of the empty set of real numbers are `0`. The theorems name the range of all parameters.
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

end EnhancerChannels
