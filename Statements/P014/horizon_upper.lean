/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses

/-! # P014, `thm:horizon`(ii): the price of a horizon is attained up to `ε`

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:horizon`(ii)] Let `X ≥ 1` and `Y ≥ 1`. For every `ε > 0` there is a
learner `Π` for imposed grids that sees up to the power `Y`, is consistent at the batch ends of
every grid of `𝒢°_X`, and has `ϱ°_{ν,a}(Π, X) ≤ max(1, X² / Y) + ε` for every `ν ∈ 𝒫` and every
sub-optimal arm `a` of `ν`. If `Y = 1` or `Y > X²`, this holds with `ε = 0`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The class, the factor and "sees up to the power `Y`"
are written as in `Incognita.Statements.P014.horizon_lower`. "Which depends on `K`, `X`, `Y` and `ε`
only": the learner is chosen after the arms, `X`, `Y` and `ε`, before `ν` and `a`. -/
theorem Incognita.Statements.P014.horizon_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    (∀ ε : ℝ, 0 < ε → ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, SeesUpToPower Y π ∧
      (∀ g ∈ groupedGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (π g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        groupPriceFactor π ν a X ≤ ENNReal.ofReal (max 1 (X ^ 2 / Y) + ε)) ∧
    (Y = 1 ∨ X ^ 2 < Y → ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, SeesUpToPower Y π ∧
      (∀ g ∈ groupedGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (π g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        groupPriceFactor π ν a X ≤ ENNReal.ofReal (max 1 (X ^ 2 / Y))) := by
  sorry
