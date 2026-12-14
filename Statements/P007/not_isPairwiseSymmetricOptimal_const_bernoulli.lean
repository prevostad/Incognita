/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.LearnerClasses

/-! # P007, `lem:gms-classes`(ii), the example: always pulling `b` on Bernoulli instances

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:gms-classes`(ii), the example "for example `ℬ^α`"] The learner `Cons^b`
that always pulls `b` is not pairwise symmetric for optimal arms on the class `ℬ^α` of Bernoulli
instances (which contains the instance in which every arm has the law `Ber(1/2)`).

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `ℬ^α` is `productClass (fun _ ↦ Set.range fun p : unitInterval ↦ bernoulliMeasure 1 0 p)`
  (Definitions `def:models` and `def:product`); `Cons^b` is LML's
  `Algorithm.const (Measure.dirac b)`; the class is `IsPairwiseSymmetricOptimal`
  (Definition `def:pairwise`).
* The paper's parenthesis says that `ℬ^α` contains an instance as in item (ii); this statement is
  its conclusion on `ℬ^α`, which together with item (ii)
  (`Incognita.Statements.P007.not_isPairwiseSymmetricOptimal_const`) it gives. -/
theorem Incognita.Statements.P007.not_isPairwiseSymmetricOptimal_const_bernoulli {α : Type*}
    [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (b : α) :
    ¬ Incognita.StochasticBandits.IsPairwiseSymmetricOptimal
      (Learning.Algorithm.const (MeasureTheory.Measure.dirac b))
      (Incognita.StochasticBandits.productClass fun _ : α ↦
        Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) := by
  sorry
