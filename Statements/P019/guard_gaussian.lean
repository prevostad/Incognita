/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `prop:guards`(b): the Gaussian laws have a guard and are fragile

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Proposition `prop:guards`(b)] The Gaussian laws of positive variance have a guard,
and form a fragile class.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`. The Gaussian laws of positive
variance are `gaussianLaws`. -/
theorem Incognita.Statements.P019.guard_gaussian :
    (∃ Ψ : TwoSampleStatistic, IsGuard gaussianLaws Ψ) ∧ IsFragile gaussianLaws := by
  sorry
