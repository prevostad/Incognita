/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.SourceClasses

/-! # P010, `thm:main`(a): the classes of consistent learners are nested

One frozen statement of the paper P010 (`papers/P010-deterministic-vs-adaptive-sources`); the
docstring of the theorem gives the statement in words and every difference of form with the
paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

/-- [INC-P010, Theorem `thm:main`(a)] For every `K ≥ 2` and every `L ∈ (0,1)^K`, the classes of
consistent learners are nested: `𝒞_L ⊂ 𝒞^game_L ⊂ 𝒞^det_L`.

Differences of form with the paper:
* arms are a finite type `α` (with decidable equality and measurable singletons) with
  `2 ≤ Fintype.card α` (the paper's `K ≥ 2`); `L : α → ℝ` with `L k ∈ (0, 1)` for every arm;
* `𝒞_L` is `{π | IsConsistent L π}` [INC-P003]; `𝒞^game_L` and `𝒞^det_L` are the learners that are
  `ℛ`-consistent (`IsConsistentAgainst L ℛ`) for `ℛ = priorGameStrategies` (at every horizon `T`,
  the counts of a prior bandit game `g T` over `T' T` rounds) and `ℛ = deterministicStrategies`
  (at every horizon `T`, the constant size rule `N' ≡ n T`);
* source strategies are indexed by every `T : ℕ`, the paper's by `T ≥ 1` (the rule at `T = 0` plays
  no role in the limits). -/
theorem Incognita.Statements.P010.classes_nested {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ}
    (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) :
    {π : TransferAlgorithm α | IsConsistent L π} ⊆
        {π | IsConsistentAgainst L priorGameStrategies π} ∧
      {π : TransferAlgorithm α | IsConsistentAgainst L priorGameStrategies π} ⊆
        {π | IsConsistentAgainst L deterministicStrategies π} := by
  sorry
