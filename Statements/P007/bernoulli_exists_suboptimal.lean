/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai

/-! # P007, `lem:constant`, the example: `ℬ^α` contains an instance in which `b` is suboptimal

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:constant`, the example "for example `ℬ^α`"] For every arm `b`, the class
`ℬ^α` of Bernoulli instances contains an instance in which `b` is suboptimal.

Differences of form with the paper:
* The paper's parenthesis says that `ℬ^α` is a class to which the exclusions of `Cons^b` apply.
  This statement gives the instance that they ask for, with all their hypotheses on it: a Markov
  kernel, whose laws have finite means (Definition `def:instance`, `ν_a ∈ 𝒫_1`), in which `b` is
  suboptimal, that is `0 < gap ν b` (LML's `gap`).
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`; for a single arm the statement is false) and
  `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `ℬ^α` is `productClass (fun _ ↦ Set.range fun p : unitInterval ↦ bernoulliMeasure 1 0 p)`
  (Definitions `def:models` and `def:product`). -/
theorem Incognita.Statements.P007.bernoulli_exists_suboptimal {α : Type*} [Finite α]
    [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α] (b : α) :
    ∃ ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
        Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p,
      ProbabilityTheory.IsMarkovKernel ν ∧ (∀ a, MeasureTheory.Integrable id (ν a)) ∧
        0 < Bandits.gap ν b := by
  sorry
