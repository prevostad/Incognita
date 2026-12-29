/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Incognita.StochasticBandits.LocalGame
public import Incognita.StochasticBandits.PosteriorStates
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.ConditionalProbability

/-! # Policies that are good at all times, and short windows near a tie

The objects of [INC-P017, Assumption `ass:good`, Definitions `def:vectors`, `def:windows` and
`def:excursion`]: the policy whose existence the proof of [INC-P017, Theorem `thm:strict`]
contradicts, the limit of the least favourable priors, the vectors of the local game at a state,
the law of a policy on a short window that starts near a tie, and the ends of the excursions.

## Main definitions

* `IsGoodPolicy α Q`: Assumption `ass:good`, `V_K > V_{K-1}` and `Q ∈ 𝒲^inv` has
  `r_t(Q, h) ≤ V_K √t` for all `t ∈ (0, 1]` and `h`.
* `IsLeastFavourableLimit α ρ`: `ρ` is a limit of least favourable priors [INC-P017, Lemma
  `lem:prior`].
* `stateDist s s'`, `closeStates 𝒦 η`: the Euclidean distance of two states, and the states at
  distance at most `η` from `𝒦`.
* `stateVector ρ s l`: the vector `v_l = g_l - ḡ` of `L²(Λ_g(s) ρ_{|a|}(dg))`.
* `windowTime u ζ`, `windowMap u ζ`, `windowLaw Q u ζ F`: the change of time `r ↦ u + ζ r`, the
  pair `(χ, ω)` of the rewards and clocks of a path on the window `[u, u + ζ]`, and its law given
  `F`.
* `IsTieWindows Q ρ s₀ J ζ u F`, `IsWindowLimit Q ζ u F R`: the windows of Definition `def:windows`
  and the limit points of their laws `(R_i)`.
* `restrictArms J`: a pair of paths seen as a pair for the arms of `J`.
* `excursionEnd ρ ω u`: the end of the excursion that contains the time `u`.

The checks of AGENTS.md §6.4 are in `Incognita.StochasticBandits.TieWindowsChecks`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal unitInterval Topology

namespace Incognita.StochasticBandits.LimitGame

/-! ### A policy that is good at all times, and the limit of the priors -/

section Good

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- A **policy that is good at all times** [INC-P017, Assumption `ass:good`]: `V_K > V_{K-1}`, where
`V_1 := 0`, and `Q ∈ 𝒲^inv` satisfies `r_t(Q, h) ≤ V_K √t` for all `t ∈ (0, 1]` and `h ∈ ℝ^K`. Here
`V_{K-1}` is the value for the arms `Fin (|α| - 1)`; for `K = 2` there is one arm and its value is
`0`. For `K ≥ 2` no such policy exists, by [INC-P017, Theorem `thm:strict`]: the assumption is made
for a proof by contradiction. -/
structure IsGoodPolicy (Q : Measure (Omega α)) : Prop where
  value_lt : value (Fin (Fintype.card α - 1)) < value α
  isInvariantPolicy : IsInvariantPolicy α Q
  riskAt_le : ∀ t : I, 0 < t → ∀ h : α → ℝ, riskAt Q h t ≤ value α * ENNReal.ofReal √(t : ℝ)

/-- A **limit of least favourable priors** [INC-P017, Lemma `lem:prior`]: a measure `ρ` on
`S = {g | ∑_k g_k = 0}`, exchangeable, of mass at most `1`, with `ρ(g_i ≠ g_k) > 0` for all `i ≠ k`
(`(eq:nondeg)`), and such that `∫ f dρ^n → ∫ f dρ` for every continuous `f` that tends to `0` at
infinity, for some finitely supported exchangeable probabilities `ρ^n` on `S` with
`b(ρ^n) ≥ V_K - 1/n` (`n ≥ 1`, written `n + 1` with `n ≥ 0`). -/
structure IsLeastFavourableLimit (ρ : Measure (α → ℝ)) : Prop where
  isExchangeablePrior : IsExchangeablePrior ρ
  mass_le_one : ρ Set.univ ≤ 1
  nondegenerate : ∀ i k : α, i ≠ k → 0 < ρ {g | g i ≠ g k}
  exists_seq : ∃ ρs : ℕ → Measure (α → ℝ),
    (∀ n, IsProbabilityMeasure (ρs n) ∧ (∃ F : Finset (α → ℝ), ρs n (↑F)ᶜ = 0) ∧
      IsExchangeablePrior (ρs n) ∧ value α ≤ invariantBayesValue α (ρs n) + ((n : ℝ≥0∞) + 1)⁻¹) ∧
    ∀ f : (α → ℝ) → ℝ, Continuous f → Tendsto f (cocompact (α → ℝ)) (𝓝 0) →
      Tendsto (fun n ↦ ∫ g, f g ∂ρs n) atTop (𝓝 (∫ g, f g ∂ρ))

end Good

/-! ### Distances of states, and the vectors at a state -/

section Vectors

variable {α : Type*} [Fintype α]

/-- The **distance of two states** `|s - s'|`, for `s = (y, a)` and `s' = (y', a')` in
`ℝ^K × ℝ^K`: the Euclidean one, `(∑_k (y_k - y'_k)² + ∑_k (a_k - a'_k)²)^{1/2}`. It is
Mathlib's distance of `WithLp 2 (EuclideanSpace ℝ α × EuclideanSpace ℝ α)` (`stateDist_eq_dist`);
the `dist` of Mathlib on the plain product is that of the maximum norm. -/
noncomputable def stateDist (s s' : (α → ℝ) × (α → ℝ)) : ℝ :=
  √(∑ k, (s.1 k - s'.1 k) ^ 2 + ∑ k, (s.2 k - s'.2 k) ^ 2)

/-- The set `𝒦'` of the **states at distance at most `η` from `𝒦`** [INC-P017, Lemma
`lem:window`]. For a compact `𝒦` and `η ≥ 0`, it is the set of the states in Mathlib's
`Metric.cthickening η 𝒦`, for the distance of `stateDist_eq_dist` (`closeStates_eq_cthickening`). -/
def closeStates (𝒦 : Set ((α → ℝ) × (α → ℝ))) (η : ℝ) : Set ((α → ℝ) × (α → ℝ)) :=
  {s | s ∈ stateSpace α ∧ ∃ s' ∈ 𝒦, stateDist s s' ≤ η}

/-- The measure `Λ_g(s) ρ_{|a|}(dg)` of a state `s = (y, a)` [INC-P017, Definition `def:vectors`]:
up to its mass, the posterior law at the time `|a|` for the prior `ρ_{|a|}`. -/
noncomputable def stateMeasure (ρ : Measure (α → ℝ)) (s : (α → ℝ) × (α → ℝ)) : Measure (α → ℝ) :=
  (scaledPrior (∑ k, s.2 k) ρ).withDensity fun g ↦ ENNReal.ofReal (stateLikelihood g s)

open Classical in
/-- The **vectors at a state** `s = (y, a)` [INC-P017, Definition `def:vectors`]: `v_l` is the
function `g ↦ g_l - ḡ`, `ḡ = ∑_k a_k g_k / |a|`, in `L²(Λ_g(s) ρ_{|a|}(dg))`. The function is in
this space when `ρ` is finite and carried by `S` and `s` is a state
(`memLp_sub_clockMean_stateMeasure`); by convention `v_l = 0` when it is not. -/
noncomputable def stateVector (ρ : Measure (α → ℝ)) (s : (α → ℝ) × (α → ℝ)) (l : α) :
    Lp ℝ 2 (stateMeasure ρ s) :=
  if h : MemLp (fun g : α → ℝ ↦ g l - clockMean g s) 2 (stateMeasure ρ s) then h.toLp _ else 0

end Vectors

/-! ### Short windows -/

section Windows

variable {α : Type*}

/-- The change of time `r ↦ u + ζ r` from `[0, 1]` to the window `[u, u + ζ]`. It is used for
`0 ≤ ζ ≤ 1 - u`; the values are projected on `[0, 1]`. On the cell `[t_i, t_{i+1}]` of a grid, it is
the change of time of `TimeGrid.cellPath`. -/
noncomputable def windowTime (u : I) (ζ : ℝ) : C(I, I) :=
  ⟨fun r ↦ Set.projIcc 0 1 zero_le_one ((u : ℝ) + ζ * r), by fun_prop⟩

/-- The **rewards and clocks on a window** [INC-P017, Definition `def:windows`]: the pair
`χ(r) = ζ^{-1/2} (X(u + ζ r) - X(u))`, `ω(r) = ζ⁻¹ (τ(u + ζ r) - τ(u))`, `r ∈ [0, 1]`. On the cell
`[t_i, t_{i+1}]` of a grid, these are the cell paths `TimeGrid.cellPath` of `X` and `τ`, multiplied
by `ζ^{-1/2}` and `ζ⁻¹` (`windowMap_eq_cellPath`). -/
noncomputable def windowMap (u : I) (ζ : ℝ) (ω : Omega α) : Omega α :=
  rescaleMap ζ (windowTime u ζ)
    (ω.1 - ContinuousMap.const I (ω.1 u), ω.2 - ContinuousMap.const I (ω.2 u))

/-- The **law of a policy on a window** [INC-P017, Definition `def:windows`]: the law `R_i` of the
pair `windowMap u ζ` under `Q(· | F)`. -/
noncomputable def windowLaw (Q : Measure (Omega α)) (u : I) (ζ : ℝ) (F : Set (Omega α)) :
    Measure (Omega α) :=
  (ProbabilityTheory.cond Q F).map (windowMap u ζ)

/-- A pair of paths for the arms `α`, seen as a pair of paths for the arms of `J`: the coordinates
of the other arms are forgotten. -/
def restrictArms (J : Finset α) (ω : Omega α) : Omega J :=
  (⟨fun r j ↦ ω.1 r j, by fun_prop⟩, ⟨fun r j ↦ ω.2 r j, by fun_prop⟩)

/-- `R` is a **limit point** of the laws `R_i` on the windows `[u_i, u_i + ζ_i]` given `F_i`
[INC-P017, Definition `def:windows`]: a probability that is the weak limit of a subsequence. The
weak convergence is written with the bounded continuous functions; it is Mathlib's
`TendstoInDistribution` for the maps `windowMap` under `Q(· | F_i)`
(`isWindowLimit_iff_tendstoInDistribution`). -/
structure IsWindowLimit (Q : Measure (Omega α)) (ζ : ℕ → ℝ) (u : ℕ → I)
    (F : ℕ → Set (Omega α)) (R : Measure (Omega α)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure R
  exists_subseq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ f : BoundedContinuousFunction (Omega α) ℝ,
    Tendsto (fun i ↦ ∫ p, f p ∂windowLaw Q (u (φ i)) (ζ (φ i)) (F (φ i))) atTop (𝓝 (∫ p, f p ∂R))

variable [Fintype α]

/-- The **windows near a tie** `s₀` with the leaders `J` [INC-P017, Definition `def:windows`]: the
lengths `ζ_i > 0` tend to `0`, `u_i ∈ (0, 1 - ζ_i)`, and `F_i ∈ 𝒥_{u_i}` is an event with
`Q(F_i) > 0` on which `(eq:start)` holds: `|st(u_i) - s₀| ≤ 1/i` and
`max_{j, k ∈ J} |m_j - m_k|(u_i, st(u_i)) ≤ √ζ_i / i`. The paper's `i ≥ 1` is `i + 1` with
`i ≥ 0`. That `s₀` is a tie with `|a⁰| < 1` and `L(s₀) = J` is not a field: the statements say
it. -/
structure IsTieWindows (Q : Measure (Omega α)) (ρ : Measure (α → ℝ)) (s₀ : (α → ℝ) × (α → ℝ))
    (J : Finset α) (ζ : ℕ → ℝ) (u : ℕ → I) (F : ℕ → Set (Omega α)) : Prop where
  length_pos : ∀ i, 0 < ζ i
  tendsto_length : Tendsto ζ atTop (𝓝 0)
  start_pos : ∀ i, 0 < u i
  end_lt_one : ∀ i, (u i : ℝ) < 1 - ζ i
  measurableSet : ∀ i, MeasurableSet[invariantFiltration α (u i)] (F i)
  measure_pos : ∀ i, 0 < Q (F i)
  stateDist_le : ∀ i, ∀ ω ∈ F i, stateDist (pathState (u i) ω) s₀ ≤ 1 / ((i : ℝ) + 1)
  abs_postMean_sub_le : ∀ i, ∀ ω ∈ F i, ∀ j ∈ J, ∀ k ∈ J,
    |postMean ρ (u i) (pathState (u i) ω) j - postMean ρ (u i) (pathState (u i) ω) k| ≤
      √(ζ i) / ((i : ℝ) + 1)

/-- The **end of an excursion** [INC-P017, Definition `def:excursion`]: the supremum, in `[0, 1]`,
of the excursion that contains `u ∈ 𝒪`, that is, of the connected component of `u` in
`𝒪 = oneLeaderTimes ρ ω`. -/
noncomputable def excursionEnd (ρ : Measure (α → ℝ)) (ω : Omega α) (u : I) : I :=
  sSup (connectedComponentIn (oneLeaderTimes ρ ω) u)

end Windows

end Incognita.StochasticBandits.LimitGame
