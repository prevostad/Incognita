/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED

/-! # P004, `prop:key`: the deviation functional is finite under a finite variance

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Proposition `prop:key`, finiteness] Let `P ∈ 𝒮_2` and `μ < m(P)`. Then
`Γ(P, μ) < ∞`.

Differences of form with the paper:
* `𝒮_2` is `semiBoundedMomentLaws 2` (Definition `def:model`), `m(P)` is `∫ x, id x ∂P`, and `Γ` is
  `devFunctional` (Definition `def:dev`), in `ℝ≥0∞`.
* The explicit upper bound (`eq:gammabound`) that the proposition announces is the frozen statement
  `gamma_le_bound` (the same node, its other part). -/
theorem Incognita.Statements.P004.gamma_lt_top {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 2)
    {μ : ℝ} (hμ : μ < ∫ x, id x ∂P) :
    Incognita.StochasticBandits.devFunctional P μ < ⊤ := by
  sorry
