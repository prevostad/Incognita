/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `prop:pair`: the best sequential constant of one pair

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Proposition `prop:pair`] Let `F` be a class and `P, Q ∈ F` with `m(P) < m(Q)`. Then
`𝔠(P, Q) ≥ 1 / 𝒦(P, m(Q))`. If there is a logarithmic box on `F`, this is an equality.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`. The constant `𝔠(P, Q)` is `sequentialConstant F P Q`,
in `ℝ≥0∞`. -/
theorem Incognita.Statements.P019.sequential_constant {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] < Q[id]) :
    (LMLExplore.Bandits.dInf F P Q[id])⁻¹ ≤ sequentialConstant F P Q ∧
      ((∃ box : Algorithm Unit (Fin 2) ℝ, IsLogarithmicBox F box) →
        sequentialConstant F P Q = (LMLExplore.Bandits.dInf F P Q[id])⁻¹) := by
  sorry
