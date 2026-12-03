/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LeanMachineLearning.SequentialLearning.IonescuTulceaSpace
public import LeanMachineLearning.SequentialLearning.FiniteActions

/-! # P006, `lem:counts`(i): the counts are between `0` and `t`, nondecreasing, of sum `t`

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Lemma `lem:counts`(i)] For every learner, every instance and every `t ≥ 0`:
`0 ≤ N_c(t) ≤ t`, `t ↦ N_c(t)` is nondecreasing, and `∑_c N_c(t) = t`.

Differences of form with the paper:
* The arms are a finite type `α` (`Fintype α`, never `Fin K`); `DecidableEq α` is needed to count.
* `N_c(t)` is LML's `pullCount IT.action c t`, the number of rounds `s ∈ {0, …, t - 1}` with
  `A_s = c` (the paper's rounds `1, …, t`: no shift), a natural number, so `0 ≤ N_c(t)` is
  automatic and not written.
* The counts are random variables on the canonical space `ℕ → Round Unit α ℝ` of every
  interaction (`trajMeasure alg (Environment.bandit ν)` is a measure on it), and the three claims
  hold at every point `ω` of it. So the learner and the instance, which only change the measure,
  do not appear; the statement holds for all of them, and also without the paper's convention
  `K ≥ 2`. -/
theorem Incognita.Statements.P006.pullCount_bounds {α : Type*} [Fintype α] [DecidableEq α]
    (ω : ℕ → Learning.Round Unit α ℝ) (t : ℕ) (c : α) :
    Learning.pullCount Learning.IT.action c t ω ≤ t ∧
      Monotone (fun s ↦ Learning.pullCount Learning.IT.action c s ω) ∧
      ∑ a, Learning.pullCount Learning.IT.action a t ω = t := by
  sorry
