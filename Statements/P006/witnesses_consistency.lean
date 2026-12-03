/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.ExampleLearners

/-! # P006, `prop:witnesses`(e): a witness and exclusions for consistency at the batch ends

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Proposition `prop:witnesses`(e)] Let `K ≥ 2`, and enumerate the arms as
`c_1, …, c_K`. For every arm `c` and every grid, `Const_c` is consistent at the batch ends on
`𝒫_c = {ν ∈ 𝒫 : m_c = m⋆}`. On every grid, neither `Const_c` nor `RR` is consistent at the batch
ends on `𝒫`.

Differences of form with the paper:
* The arms are a finite type `α` with the discrete σ-algebra (`Fintype α`,
  `MeasurableSingletonClass α`); `DecidableEq α` is needed to count, and `Nonempty α` (implied by
  `hK`) by the definition of `RR`. The enumeration is an equivalence `e : Fin K ≃ α`; the statement
  holds for every enumeration.
* A learner is an LML algorithm `Algorithm Unit α ℝ`, a grid a `Grid (Fintype.card α)`, `𝒫` is
  `unitBandits α`, and `𝒫_c` is `{ν | ν ∈ unitBandits α ∧ gap ν c = 0}` (`m_c = m⋆` is
  `Δ_c = 0`). `RR` is `roundRobinAlg e` and `Const_c` is LML's
  `Algorithm.const (Measure.dirac c)` [INC-P006, Definition `def:exlearners`].
* Consistency at the batch ends is `IsConsistentAtBatchEnds`, as in the frozen statements of
  `thm:main`.
* The integer `s ≥ max(2, K)` of the proposition is not used by this item and does not appear. -/
theorem Incognita.Statements.P006.witnesses_consistency {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) :
    (∀ (c : α) (g : Incognita.BatchedBandits.Grid (Fintype.card α)),
        Incognita.BatchedBandits.IsConsistentAtBatchEnds
          (Learning.Algorithm.const (MeasureTheory.Measure.dirac c)) g
          {ν | ν ∈ Incognita.BatchedBandits.unitBandits α ∧ Bandits.gap ν c = 0}) ∧
      (∀ (c : α) (g : Incognita.BatchedBandits.Grid (Fintype.card α)),
        ¬ Incognita.BatchedBandits.IsConsistentAtBatchEnds
          (Learning.Algorithm.const (MeasureTheory.Measure.dirac c)) g
          (Incognita.BatchedBandits.unitBandits α)) ∧
      ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        ¬ Incognita.BatchedBandits.IsConsistentAtBatchEnds
          (Incognita.BatchedBandits.roundRobinAlg e) g
          (Incognita.BatchedBandits.unitBandits α) := by
  sorry
