/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # P014, `thm:units`: the uninformed learner attains `X²`

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:units`, equality] Let `X ≥ 1`. The learner `TA₀^X ∈ 𝓜_0` is consistent
at the batch ends of every grid of `𝒢°_X`, and `ϱ°_{ν,a}(TA₀^X, X) = X²` for every `ν ∈ 𝒫` and every
sub-optimal arm `a` of `ν`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The class and the factor are written as in
`Incognita.Statements.P014.units_lower`. The learner is `ta0 e X`; `e` and `[Nonempty α]` are as in
`Incognita.Statements.P014.main_upper`. Its membership in `𝓜_0` is also in
`Incognita.Statements.P014.learners_infoModel`. -/
theorem Incognita.Statements.P014.units_attained {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) {X : ℝ} (hX : 1 ≤ X) :
    InfoModel (0 : ℕ∞) (ta0 e X) ∧
      (∀ g ∈ groupedGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (ta0 e X g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        groupPriceFactor (ta0 e X) ν a X = ENNReal.ofReal (X ^ 2) := by
  sorry
