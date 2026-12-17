-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Sign.Basic

/-!
# Definitions for the enhancer-channel statements

The named objects that the statements use.

* `crossRatio`, `Mobius` (a real Möbius map by its four coefficients), `Mobius.eval`,
  `Mobius.det`, `Mobius.PoleFreeOn`, `Mobius.comp`, `Mobius.inv`, `Mobius.ProjEq`.
* Activity matrices `Y : Matrix ι κ ℝ` (rows = enhancers, columns = promoters): `IsPositive`,
  `hadamardLift` (the matrix `M_pq`), `StrictlyComonotone`, `sampleHull`.
* The four statements of Theorem 1B: `ActivatingKARealization`, `PoleFreePGLRealization`,
  `HadamardRankThreeOriented`, `CrossRatioInvariant`; the gauge map `gaugeMap`.
* The tiers of Section 3: `Y4`, `Tier1`, `Tier2`, `Tier2B`, `Tier2BWeak`, `HasStrictReversal`.
* Markov promoter graphs for Theorem 1A: `MarkovGraph`, `IsInTree`, `kingAltmanWeight`,
  `kingAltmanNormaliser`, `IsStationary`, `MarkovChainTreeTheorem` (the cited theorem, as a
  proposition), `affineRate`, `readout`.
* The three-state Pol II cycle of Theorem 2: `PolIIParams`.
* Section 4: `Latent`, `IsQuasilinear`, `IsModelA`, `IsModelB`, `SeparatesCut`, `RadonWitness`,
  `signMatrix`, `signRank`, `specNorm`, `ForsterBound` (the cited theorem, as a proposition).
* The printed log-activity tables: `humanLogTable` (Table 3), `mouseLogTable` (Table 4).
-/

@[expose] public section

namespace EnhancerChannels

open Matrix

/-! ## Cross-ratio and Möbius maps -/

/-- The cross-ratio `CR(y₁, y₂; y₃, y₄) = (y₁ - y₃)(y₂ - y₄) / ((y₁ - y₄)(y₂ - y₃))`. -/
noncomputable def crossRatio (y₁ y₂ y₃ y₄ : ℝ) : ℝ :=
  (y₁ - y₃) * (y₂ - y₄) / ((y₁ - y₄) * (y₂ - y₃))

/-- A real Möbius map `y ↦ (α y + β) / (γ y + δ)`, given by its four coefficients. -/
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

/-- The composition `g ∘ h` (product of the coefficient matrices). -/
def comp (g h : Mobius) : Mobius :=
  ⟨g.α * h.α + g.β * h.γ, g.α * h.β + g.β * h.δ, g.γ * h.α + g.δ * h.γ, g.γ * h.β + g.δ * h.δ⟩

/-- The inverse map (adjugate coefficients `(δ, -β, -γ, α)`). -/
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

/-- A finite directed Markov graph: states `V`, arcs `A`, each arc with a source and a target
(parallel arcs and loops allowed). -/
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

/-- One step towards the root along a choice `T` of outgoing arcs. -/
def treeStep (G : MarkovGraph V A) (s : V) (T : {w // w ≠ s} → A) (w : V) : V :=
  if h : w = s then s else G.tgt (T ⟨w, h⟩)

/-- `T` is a directed spanning tree rooted at `s` (an in-arborescence): it picks one outgoing
arc at every state `w ≠ s`, and following the picked arcs from any state reaches `s`. -/
def IsInTree (G : MarkovGraph V A) (s : V) (T : {w // w ≠ s} → A) : Prop :=
  (∀ w, G.src (T w) = w.1) ∧ ∀ w, ∃ n : ℕ, (G.treeStep s T)^[n] w = s

open Classical in
/-- The King–Altman (Kirchhoff) tree weight
`ρ_s(k) = ∑_{T ∈ Θ_s} ∏_{ℓ ∈ T} k_ℓ` over the directed spanning trees rooted at `s`. -/
noncomputable def kingAltmanWeight (G : MarkovGraph V A) (s : V) (k : A → ℝ) : ℝ :=
  ∑ T ∈ Finset.univ.filter (fun T => G.IsInTree s T), ∏ w, k (T w)

/-- The normaliser `Z(k) = ∑_s ρ_s(k)`. -/
noncomputable def kingAltmanNormaliser (G : MarkovGraph V A) (k : A → ℝ) : ℝ :=
  ∑ s, G.kingAltmanWeight s k

/-- `π` is a stationary distribution for rates `k`: nonnegative, summing to `1`, and balancing
the probability flux out of and into every state. -/
def IsStationary (G : MarkovGraph V A) (k : A → ℝ) (π : V → ℝ) : Prop :=
  (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1 ∧
    ∀ s, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.src ℓ = s), k ℓ * π s =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => G.tgt ℓ = s), k ℓ * π (G.src ℓ)

/-- The Markov chain tree theorem (Kirchhoff's matrix-tree theorem for Markov chains; cited in the
paper as [KingAltman1956, Estrada2016]; for nonnegative rates with positive normaliser see
P. De Leenheer, SIAM Review 62 (2020), Theorem 3, doi:10.1137/19M1265193), on the graph `G`: for
nonnegative rates with positive normaliser, every stationary distribution is `π_s = ρ_s / Z`. -/
def MarkovChainTreeTheorem (G : MarkovGraph V A) : Prop :=
  ∀ k : A → ℝ, (∀ ℓ, 0 ≤ k ℓ) → 0 < G.kingAltmanNormaliser k →
    ∀ π : V → ℝ, G.IsStationary k π → ∀ s, π s = G.kingAltmanWeight s k / G.kingAltmanNormaliser k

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

/-- Promoter `p` strictly separates the enhancer sets `A` and `B`, in one orientation or the
other: `min_A Y_·p > max_B Y_·p` or `min_B Y_·p > max_A Y_·p`. -/
def SeparatesCut (Y : Matrix ι κ ℝ) (A B : Finset ι) (p : κ) : Prop :=
  (∀ a ∈ A, ∀ b ∈ B, Y b p < Y a p) ∨ (∀ a ∈ A, ∀ b ∈ B, Y a p < Y b p)

/-- A Radon-bipartition witness on `E₀`: every non-trivial bipartition `{A, E₀ \ A}` of `E₀` is
strictly separated by some promoter. -/
def RadonWitness [DecidableEq ι] (Y : Matrix ι κ ℝ) (E₀ : Finset ι) : Prop :=
  ∀ A ⊆ E₀, A.Nonempty → (E₀ \ A).Nonempty → ∃ p, SeparatesCut Y A (E₀ \ A) p

/-- The threshold sign matrix `S_ij = sgn(Y_{row i, col j} - t_{col j}) ∈ {-1, +1}` of a
submatrix with rows `row : m → ι` and columns `col : n → κ`. -/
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

/-- Forster's theorem [Forster2002], for the sign matrix `S ∈ {-1, +1}^{m × n}`:
`sign-rank(S) ≥ √(mn) / ‖S‖_op`. -/
def ForsterBound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (S : Matrix m n ℝ) : Prop :=
  Real.sqrt (Fintype.card m * Fintype.card n) / specNorm S ≤ signRank S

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

end EnhancerChannels
