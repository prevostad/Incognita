/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `prop:regular`(iii): regular pairs of the Gaussian laws

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped NNReal

/-- [INC-P019, Proposition `prop:regular`(iii)] Let `F` be the set of all Gaussian laws of positive
variance, `P ∈ F` with mean `m` and variance `v`, and `u > m`. Then `(P, u)` is regular in `F` and
`𝒦(P, u) = (1/2) log(1 + (u - m)² / v)`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`. The law `P` is written `gaussianReal m v`, with its
variance `v > 0` in `ℝ≥0`; the paper's `p` and `σ²` are `m` and `v`. The value of `𝒦`, a
nonnegative real number, is embedded in `ℝ≥0∞`. -/
theorem Incognita.Statements.P019.regular_gaussian {m : ℝ} {v : ℝ≥0} (hv : 0 < v) {u : ℝ}
    (hu : m < u) :
    IsRegularPair gaussianLaws (gaussianReal m v) u ∧
      LMLExplore.Bandits.dInf gaussianLaws (gaussianReal m v) u =
        ENNReal.ofReal (1 / 2 * Real.log (1 + (u - m) ^ 2 / v)) := by
  sorry
