/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `thm:between`(ii): the price is `x²` for regular pairs

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal

/-- [INC-P019, Theorem `thm:between`(ii)] Let `F` be a class, `g` a grid with limit `x ∈ [1, ∞)` and
`P, Q ∈ F` with `m(P) < m(Q)`. If `(P, m(Q))` is regular in `F`, or if `F` is convex, then
`𝔠_g(P, Q) = x² 𝔠(P, Q)`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`; the constants are as in
`Incognita.Statements.P019.between_bounds`, and convexity is as in
`Incognita.Statements.P019.regular_convex`. -/
theorem Incognita.Statements.P019.between_regular {F : Set (Measure ℝ)} (hF : IsLawClass F)
    (g : Grid 2) {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (nhds x))
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] < Q[id])
    (h : IsRegularPair F P Q[id] ∨ Convex ℝ≥0∞ F) :
    gridConstant F g P Q = ENNReal.ofReal (x ^ 2) * sequentialConstant F P Q := by
  sorry
