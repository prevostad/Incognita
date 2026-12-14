/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses

/-! # P007, `lem:tails`(ii): always pulling `b` has no upper-tailed counts or pseudo-regret

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:tails`(ii)] Let `f : {2, 3, …} → (0, ∞)` be unbounded and `E` a class
that contains an instance `ν` with a unique optimal arm in which `b` is suboptimal. Then the
learner `Cons^b` that always pulls `b` has neither `f`-upper tailed counts nor `f`-upper tailed
pseudo-regret on `E`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `f` is `ℕ → ℝ`, positive on `n ≥ 2` (`hf`); "unbounded" is `¬ BddAbove (f '' Set.Ici 2)`, the
  paper's `f` being defined on `{2, 3, …}`.
* `Cons^b` is LML's `Algorithm.const (Measure.dirac b)`; the classes are `HasUpperTailedPullCount`
  and `HasUpperTailedRegret` (Definition `def:tails`).
* The instance `ν` is a Markov kernel whose laws have finite means (`hν1`: Definition
  `def:instance`, `ν_a ∈ 𝒫_1`); "a unique optimal arm" is `∃! a, gap ν a = 0` and "`b` is
  suboptimal" is `0 < gap ν b` (LML's `gap`).
* The example "(for example `ℬ^α`)" is the frozen statement
  `Incognita.Statements.P007.not_hasUpperTailed_const_bernoulli`. The learner `π` of the lemma's
  preamble is not used by item (ii) and does not appear. -/
theorem Incognita.Statements.P007.not_hasUpperTailed_const {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : ℕ → ℝ} (hf : ∀ n, 2 ≤ n → 0 < f n) (hfu : ¬ BddAbove (f '' Set.Ici 2))
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {ν : ProbabilityTheory.Kernel α ℝ}
    [ProbabilityTheory.IsMarkovKernel ν] (hνE : ν ∈ E)
    (hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) (huniq : ∃! a, Bandits.gap ν a = 0) {b : α}
    (hb : 0 < Bandits.gap ν b) :
    ¬ Incognita.StochasticBandits.HasUpperTailedPullCount f
        (Learning.Algorithm.const (MeasureTheory.Measure.dirac b)) E ∧
      ¬ Incognita.StochasticBandits.HasUpperTailedRegret f
        (Learning.Algorithm.const (MeasureTheory.Measure.dirac b)) E := by
  sorry
