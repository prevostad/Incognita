/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HorizonLearner

/-! # P014, `lem:sees`: what the learner `Prepare_{Y,Z}` sees

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:sees`] Let `Y > 1`. There is `t₀`, which depends on `Y` only, such that
for `t ≥ t₀` the choice of the learner `Prepare_{Y,Z}` at the round `t` uses only the past actions,
the rewards up to the last end before `t`, and the ends in `[1, t^Y]`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* The learner is `prepareHorizon e Y Z g`, with `Z > 1` as in Definition `def:horizonlearner`; `e`
  and `[Nonempty α]` are as in `Incognita.Statements.P014.main_upper`.
* "Depends on `Y` only": `t₀` is chosen before the arms, their numbering, `Z` and the grids.
* The paper's round `t` is `n + 1`. "Uses only the past actions and the rewards up to the last end
  before `t`" is `IsBatched`, which says it at every round: it needs no `t₀`. "Uses only the ends in
  `[1, t^Y]`" is written as in `SeesUpToPower`: on two grids with the same ends in `[1, t^Y]`, the
  policies at the round `t` are the same. -/
theorem Incognita.Statements.P014.horizon_sees {Y : ℝ} (hY : 1 < Y) :
    ∃ t₀ : ℕ, ∀ (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
      [MeasurableSingletonClass α], 2 ≤ Fintype.card α →
      ∀ (e : Fin (Fintype.card α) ≃ α) (Z : ℝ), 1 < Z →
        (∀ g : Grid (Fintype.card α), IsBatched (prepareHorizon e Y Z g) g) ∧
        ∀ (g g' : Grid (Fintype.card α)) (n : ℕ), t₀ ≤ n + 1 →
          (∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ Y →
            (u ∈ Set.range g.t ↔ u ∈ Set.range g'.t)) →
          (prepareHorizon e Y Z g).policy n = (prepareHorizon e Y Z g').policy n := by
  sorry
