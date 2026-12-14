/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.LearnerClasses

/-! # P007, `lem:tails`(ii), the example: always pulling `b` on Bernoulli instances

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:tails`(ii), the example "for example `ℬ^α`"] For an unbounded
`f : {2, 3, …} → (0, ∞)`, the learner `Cons^b` that always pulls `b` has neither `f`-upper tailed
counts nor `f`-upper tailed pseudo-regret on the class `ℬ^α` of Bernoulli instances (which
contains an instance with a unique optimal arm in which `b` is suboptimal).

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `f` is `ℕ → ℝ`, positive on `n ≥ 2` (`hf`); "unbounded" is `¬ BddAbove (f '' Set.Ici 2)`.
* `ℬ^α` is `productClass (fun _ ↦ Set.range fun p : unitInterval ↦ bernoulliMeasure 1 0 p)`;
  `Cons^b` is LML's `Algorithm.const (Measure.dirac b)`; the classes are `HasUpperTailedPullCount`
  and `HasUpperTailedRegret` (Definition `def:tails`).
* The paper's parenthesis says that `ℬ^α` contains an instance as in item (ii); this statement is
  its conclusion on `ℬ^α`, which together with item (ii)
  (`Incognita.Statements.P007.not_hasUpperTailed_const`) it gives. -/
theorem Incognita.Statements.P007.not_hasUpperTailed_const_bernoulli {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : ℕ → ℝ} (hf : ∀ n, 2 ≤ n → 0 < f n) (hfu : ¬ BddAbove (f '' Set.Ici 2)) (b : α) :
    ¬ Incognita.StochasticBandits.HasUpperTailedPullCount f
        (Learning.Algorithm.const (MeasureTheory.Measure.dirac b))
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) ∧
      ¬ Incognita.StochasticBandits.HasUpperTailedRegret f
        (Learning.Algorithm.const (MeasureTheory.Measure.dirac b))
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) := by
  sorry
