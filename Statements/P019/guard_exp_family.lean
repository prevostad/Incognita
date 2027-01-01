/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box
public import LMLExplore.Probability.Distributions.ExponentialFamily.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-! # P019, `prop:guards`(c): guards and fragility of the exponential families

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Proposition `prop:guards`(c)] Let `F = {P_θ : θ ∈ Θ}`, where `Θ` is an open interval
and `P_θ` has the density `e^{θ y - b(θ)}` with respect to a measure `ρ` that is not a point mass.
Then `F` has a guard. It has a strong guard if `inf Θ > -∞`, or if the support of `ρ` has a smallest
element and this element is an atom of `ρ`; it is fragile otherwise.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* The law `P_θ` is LMLExplore's `ρ.expFamily id θ`, for the log-partition function `b`. That these
  densities exist is `θ ∈ integrableExpSet id ρ`: the function `y ↦ e^{θ y}` is integrable for `ρ`.
* An open interval, bounded or not, is a non-empty open order-connected set `Θ`.
* "`ρ` is not a point mass" is: `ρ` is not concentrated on one point `c`. It contains `ρ ≠ 0`.
* The two conditions are `inf Θ > -∞`, that is `BddBelow Θ`, and: the support `ρ.support` has a
  least element `y₀`, with `ρ {y₀} > 0`. "Otherwise" is the negation of their disjunction. -/
theorem Incognita.Statements.P019.guard_exp_family {ρ : Measure ℝ}
    (hρ : ∀ c : ℝ, ¬ id =ᵐ[ρ] fun _ ↦ c) {Θ : Set ℝ} (hΘ : IsOpen Θ) (hΘ' : Θ.OrdConnected)
    (hΘ₀ : Θ.Nonempty) (hint : Θ ⊆ integrableExpSet id ρ) :
    (∃ Ψ : TwoSampleStatistic, IsGuard (ρ.expFamily id '' Θ) Ψ) ∧
      ((BddBelow Θ ∨ ∃ y₀, IsLeast ρ.support y₀ ∧ 0 < ρ {y₀}) →
        ∃ Ψ : TwoSampleStatistic, IsStrongGuard (ρ.expFamily id '' Θ) Ψ) ∧
      (¬ (BddBelow Θ ∨ ∃ y₀, IsLeast ρ.support y₀ ∧ 0 < ρ {y₀}) →
        IsFragile (ρ.expFamily id '' Θ)) := by
  sorry
