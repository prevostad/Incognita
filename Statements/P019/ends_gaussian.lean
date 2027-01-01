/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FutureEnds

/-! # P019, `cor:ends`(ii): two future ends are needed for the Gaussian laws

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Corollary `cor:ends`(ii)] Let `K ≥ 2`. Then `k⋆(F) = 2` for the class `F` of the
Gaussian laws of positive variance.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* `k⋆(F) = k` is `IsLeast (exactFutureEnds α F) k`: `exactFutureEnds α F` is the set of the `k` such
  that some learner of `𝓜_k` for the arms `α` satisfies the limit of the corollary. "Whatever `K`"
  is the quantifier on `α`.
* The Gaussian laws of positive variance are `gaussianLaws`. -/
theorem Incognita.Statements.P019.ends_gaussian {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) :
    IsLeast (exactFutureEnds α gaussianLaws) 2 := by
  sorry
