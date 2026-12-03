/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.ExampleLearners

/-! # P006, `prop:witnesses`(c): witnesses and an exclusion for batched learners

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Proposition `prop:witnesses`(c)] Let `K ≥ 2`, and enumerate the arms as
`c_1, …, c_K`. `RR` and `Const_c` are batched on every grid. For every grid `g`, `FL^g` is batched
on `g`, and `FL^g` does not ignore the rewards at the round `t_1 + 1`. `React` is batched on no
grid.

Differences of form with the paper:
* The arms are a finite type `α` with the discrete σ-algebra (`Fintype α`,
  `MeasurableSingletonClass α`); `DecidableEq α` is needed by the counts of `FL^g`, and
  `Nonempty α` (implied by `hK`) by the definitions of `RR` and `FL^g`. The enumeration is an
  equivalence `e : Fin K ≃ α`, `c_i = e (i - 1)`; the statement holds for every enumeration.
* A learner is an LML algorithm `Algorithm Unit α ℝ`, a grid a `Grid (Fintype.card α)`. `RR`,
  `FL^g`, `React` are `roundRobinAlg e`, `frozenLeaderAlg e g`, `reactAlg c_1 c_2`, and `Const_c`
  is LML's `Algorithm.const (Measure.dirac c)` [INC-P006, Definition `def:exlearners`].
* Rounds from `0`: the paper's round `t_1 + 1` is the round `t 1`, and "`π_t` ignores the rewards"
  is `SeesRewardsUpTo alg (t - 1) 0`.
* The integer `s ≥ max(2, K)` of the proposition is not used by this item and does not appear. -/
theorem Incognita.Statements.P006.witnesses_batched {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) :
    (∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Incognita.BatchedBandits.IsBatched (Incognita.BatchedBandits.roundRobinAlg e) g) ∧
      (∀ (c : α) (g : Incognita.BatchedBandits.Grid (Fintype.card α)),
        Incognita.BatchedBandits.IsBatched
          (Learning.Algorithm.const (MeasureTheory.Measure.dirac c) :
            Learning.Algorithm Unit α ℝ) g) ∧
      (∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Incognita.BatchedBandits.IsBatched (Incognita.BatchedBandits.frozenLeaderAlg e g) g ∧
          ¬ Incognita.BatchedBandits.SeesRewardsUpTo
            (Incognita.BatchedBandits.frozenLeaderAlg e g) (g.t 1) 0) ∧
      ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        ¬ Incognita.BatchedBandits.IsBatched
          (Incognita.BatchedBandits.reactAlg (e ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hK⟩)
            (e ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hK⟩)) g := by
  sorry
