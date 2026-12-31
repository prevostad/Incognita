/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `thm:between`(i): the price is between `x` and `x²`

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Theorem `thm:between`(i)] Let `F` be a class, `g` a grid with limit `x ∈ [1, ∞)` and
`P, Q ∈ F` with `m(P) < m(Q)`. Then `x 𝔠(P, Q) ≤ 𝔠_g(P, Q) ≤ x² 𝔠(P, Q)`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`. The grid is a grid for `K = 2` arms, as in the whole
Subsection `sec:between`. The constants `𝔠(P, Q)` and `𝔠_g(P, Q)` are `sequentialConstant F P Q`
and `gridConstant F g P Q`, in `ℝ≥0∞`: without a logarithmic box, both inequalities are between
infinite values. -/
theorem Incognita.Statements.P019.between_bounds {F : Set (Measure ℝ)} (hF : IsLawClass F)
    (g : Grid 2) {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (nhds x))
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] < Q[id]) :
    ENNReal.ofReal x * sequentialConstant F P Q ≤ gridConstant F g P Q ∧
      gridConstant F g P Q ≤ ENNReal.ofReal (x ^ 2) * sequentialConstant F P Q := by
  sorry
