/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `prop:regular`(i): regular pairs of a convex class

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal

/-- [INC-P019, Proposition `prop:regular`(i)] Let `F` be a class, `P ∈ F` and `u > m(P)`. If `F` is
convex and `𝒦(P, u) < ∞`, then `(P, u)` is regular in `F`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`. Convexity is over the scalars `ℝ≥0∞`, which act on
measures; two scalars of sum `1` are at most `1`, so this is the convexity of the paper. -/
theorem Incognita.Statements.P019.regular_convex {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {P : Measure ℝ} (hP : P ∈ F) {u : ℝ} (hu : P[id] < u) (hconv : Convex ℝ≥0∞ F)
    (hfin : LMLExplore.Bandits.dInf F P u ≠ ∞) : IsRegularPair F P u := by
  sorry
