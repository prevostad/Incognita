/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.LearnerClasses

/-! # P007, `lem:gms-classes`(iii): the switching learner is not monotonic

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:gms-classes`(iii)] For two arms `b ≠ c`, the learner `π^sw`, which pulls
`b` at round `0` and then, at every round `t ≥ 1`, `b` if `X_0 ≤ 1/2` and `c` if `X_0 > 1/2`, is
not monotonic on the class `ℬ^α` of Bernoulli instances.

Differences of form with the paper:
* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `π^sw` is `switchAlgorithm b c` (a deterministic LML algorithm); monotonicity is `IsMonotonic`
  (Definition `def:monotonic`, with `ν' ≼ ν` as two hypotheses); `ℬ^α` is
  `productClass (fun _ ↦ Set.range fun p : unitInterval ↦ bernoulliMeasure 1 0 p)`. -/
theorem Incognita.Statements.P007.not_isMonotonic_switch {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {b c : α} (hbc : b ≠ c) :
    ¬ Incognita.StochasticBandits.IsMonotonic (Incognita.StochasticBandits.switchAlgorithm b c)
      (Incognita.StochasticBandits.productClass fun _ : α ↦
        Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) := by
  sorry
