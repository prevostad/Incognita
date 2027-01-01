/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `prop:guards`(a): a strong guard for rewards in `[0, 1]`

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Proposition `prop:guards`(a), rewards in `[0, 1]`] The class of the laws on `[0, 1]`
with mean smaller than `1` has a strong guard.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`. The laws on `[0, 1]` are
`unitLaws`. The other class of (a) is in `Incognita.Statements.P019.guard_heavy_tails`. -/
theorem Incognita.Statements.P019.guard_bounded :
    ∃ Ψ : TwoSampleStatistic, IsStrongGuard {P ∈ unitLaws | P[id] < 1} Ψ := by
  sorry
