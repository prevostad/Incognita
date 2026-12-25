/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # P014, `cor:three`(iii): with three known ends the factor is one

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Corollary `cor:three`(iii)] The learner `TA₃ ∈ 𝓜_3` is consistent at the batch ends
of every grid of `⋃_{X ≥ 1} 𝒢_X` and, for every `ν ∈ 𝒫` and every sub-optimal arm `a`, `ϱ_{ν,a}(TA₃,
X) = 1` for every `X ≥ 1`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The classes, the models and the factor are written
as in `Incognita.Statements.P014.price_lower`; `ta3 e`, `e` and `[Nonempty α]` are as in
`Incognita.Statements.P014.main_upper`. The consistency is the standing hypothesis of the corollary
on the learner. -/
theorem Incognita.Statements.P014.three_ends_sufficient {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) :
    InfoModel (3 : ℕ∞) (ta3 e) ∧
      (∀ X : ℝ, 1 ≤ X → ∀ g ∈ gridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (ta3 e g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        ∀ X : ℝ, 1 ≤ X → priceFactor (ta3 e) ν a X = 1 := by
  sorry
