/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TwoAheadLearners

/-! # P014, `lem:member`: the information used by the learners

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:member`; Theorem `thm:main`(ii), membership; Theorem `thm:conv`,
membership] `TA₃ ∈ 𝓜_3` and, for every `X ≥ 1`, `TA₂^X ∈ 𝓜_2` and `TA₀^X ∈ 𝓜_0`. Moreover
`TA₀ ∈ 𝓜_0`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. A learner for imposed grids is the family of its
runs on the grids: `ta3 e`, `ta2 e X`, `ta0 e X` and `ta0Adaptive e`, functions of the grid. The
numbering `e` and `[Nonempty α]` are as in `Incognita.Statements.P014.main_upper`. `InfoModel k π`
contains that each `π g` is batched on `g`. -/
theorem Incognita.Statements.P014.learners_infoModel {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) :
    InfoModel (3 : ℕ∞) (ta3 e) ∧
      (∀ X : ℝ, 1 ≤ X → InfoModel (2 : ℕ∞) (ta2 e X) ∧ InfoModel (0 : ℕ∞) (ta0 e X)) ∧
      InfoModel (0 : ℕ∞) (ta0Adaptive e) := by
  sorry
