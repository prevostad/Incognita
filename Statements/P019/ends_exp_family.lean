/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FutureEnds
public import LMLExplore.Probability.Distributions.ExponentialFamily.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-! # P019, `cor:ends`(iii): the future ends needed for an exponential family

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Corollary `cor:ends`(iii)] Let `K ≥ 2`, and let `F = {P_θ : θ ∈ Θ}` be a canonical
regular one-parameter exponential family, or its restriction to an open interval `Θ` of parameters.
Then `k⋆(F) = 0` if `inf Θ > -∞` or if the support of `ρ` has a smallest element which is an atom of
`ρ`, and `k⋆(F) = 2` otherwise.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* `k⋆(F) = k` is `IsLeast (exactFutureEnds α F) k`: `exactFutureEnds α F` is the set of the `k` such
  that some learner of `𝓜_k` for the arms `α` satisfies the limit of the corollary. "Whatever `K`"
  is the quantifier on `α`.
* A canonical regular one-parameter exponential family has the densities `e^{θ y - b(θ)}` with
  respect to a fixed measure `ρ ≠ 0`, for `θ` in the natural parameter set `integrableExpSet id ρ`,
  which is an open interval: it is always an interval, so `hreg` says that it is open.
* `P_θ` is LMLExplore's `ρ.expFamily id θ`. The full family is the case
  `Θ = integrableExpSet id ρ`. An open interval, bounded or not, is a non-empty open
  order-connected set.
* The two conditions are `inf Θ > -∞`, that is `BddBelow Θ`, and: the support `ρ.support` has a
  least element `y₀`, with `ρ {y₀} > 0`. "Otherwise" is the negation of their disjunction.
* The corollary does not say that `ρ` is not a point mass. If it is one, `F` has one law, no arm is
  sub-optimal, and the first case holds. -/
theorem Incognita.Statements.P019.ends_exp_family {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {ρ : Measure ℝ} [NeZero ρ] (hreg : IsOpen (integrableExpSet id ρ)) {Θ : Set ℝ} (hΘ : IsOpen Θ)
    (hΘ' : Θ.OrdConnected) (hΘ₀ : Θ.Nonempty) (hsub : Θ ⊆ integrableExpSet id ρ) :
    ((BddBelow Θ ∨ ∃ y₀, IsLeast ρ.support y₀ ∧ 0 < ρ {y₀}) →
      IsLeast (exactFutureEnds α (ρ.expFamily id '' Θ)) 0) ∧
    (¬ (BddBelow Θ ∨ ∃ y₀, IsLeast ρ.support y₀ ∧ 0 < ρ {y₀}) →
      IsLeast (exactFutureEnds α (ρ.expFamily id '' Θ)) 2) := by
  sorry
