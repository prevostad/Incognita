/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses

/-! # P014, `thm:adapt`(iii): a learner that plans for the ratio `X₀`

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:adapt`(iii)] For every `X₀ > 1` there is a learner `Π ∈ 𝓜_2`, consistent
at the batch ends of every grid of `⋃_{X' ≥ 1} 𝒢_{X'}`, such that `ϱ_{ν,c}(Π, X') ≤ X₀` for every
`X' ∈ [1, X₀)`, every `ν ∈ 𝒫` and every sub-optimal arm `c` of `ν`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The classes, the models and the factor are written
as in `Incognita.Statements.P014.price_lower`. "Which depends on `K` and `X₀` only": the learner is
chosen after the arms and `X₀`, before `X'`, `ν` and `c`. -/
theorem Incognita.Statements.P014.adapt_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X₀ : ℝ} (hX₀ : 1 < X₀) :
    ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, InfoModel (2 : ℕ∞) π ∧
      (∀ X' : ℝ, 1 ≤ X' → ∀ g ∈ gridClass (Fintype.card α) X',
        IsConsistentAtBatchEnds (π g) g (unitBandits α)) ∧
      ∀ X' : ℝ, 1 ≤ X' → X' < X₀ →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ c : α, 0 < gap ν c →
          priceFactor π ν c X' ≤ ENNReal.ofReal X₀ := by
  sorry
