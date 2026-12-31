/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `thm:between`(iii): a class of three laws where the price is `x`

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Theorem `thm:between`(iii)] Let `g` be a grid with limit `x ∈ [1, ∞)`,
`h ∈ (1/2, 1)` and `F = {δ_0, δ_{1/2}, Q_h}` with `Q_h = (1 - h) δ_0 + h δ_1`. Then
`𝔠(δ_0, δ_{1/2}) = 1 / log(1 / (1 - h))` and `𝔠_g(δ_0, δ_{1/2}) = x 𝔠(δ_0, δ_{1/2})`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`; the constants are as in
`Incognita.Statements.P019.between_bounds`. The weights of `Q_h` are embedded in `ℝ≥0∞`, which acts
on measures, and so is the value of `𝔠(δ_0, δ_{1/2})`, a positive real number. That `F` is a class
is not a hypothesis: it holds for this `F`. -/
theorem Incognita.Statements.P019.between_three_laws (g : Grid 2) {x : ℝ} (hx : 1 ≤ x)
    (hg : Tendsto g.ratio atTop (nhds x)) {h : ℝ} (hh : h ∈ Set.Ioo (1 / 2) 1)
    {F : Set (Measure ℝ)} (hF : F = {Measure.dirac 0, Measure.dirac (1 / 2),
      ENNReal.ofReal (1 - h) • Measure.dirac 0 + ENNReal.ofReal h • Measure.dirac 1}) :
    sequentialConstant F (Measure.dirac 0) (Measure.dirac (1 / 2)) =
        ENNReal.ofReal (1 / Real.log (1 / (1 - h))) ∧
      gridConstant F g (Measure.dirac 0) (Measure.dirac (1 / 2)) =
        ENNReal.ofReal x * sequentialConstant F (Measure.dirac 0) (Measure.dirac (1 / 2)) := by
  sorry
