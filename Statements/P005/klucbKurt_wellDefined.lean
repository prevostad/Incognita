/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KLUCBKurt

/-! # P005, `lem:index`(i), second claim: the index is Borel and `KL-UCB-Kurt` is well defined

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:index`(i), the index and the algorithm] Let `κ > 1`. The index `U_a(t)` is
a Borel function of the rewards observed up to round `t`, so `KL-UCB-Kurt` is a well-defined
algorithm.

Differences of form with the paper:
* The arms are a finite type `α` with at least two elements (`K ≥ 2`, `def:bandit`), with a
  measurable structure in which singletons are measurable (the discrete σ-algebra of a finite
  set); a learner is an LML `Algorithm Unit α ℝ` (decision 6 of `blueprint.md`).
* The index after the history `h` of the rounds `0, …, n - 1` (the paper's `t = n`) is
  `klucbKurtIndex κ n h a`, in `EReal` (decision 8 of `blueprint.md`); "a Borel function of the
  observed rewards" is its measurability in the history `h ∈ (Unit × α × ℝ)ⁿ` (the arms pulled
  and the rewards; the paper's "the number `N_a(t)` and the past choices are measurable functions
  of the history"), for every `n` and every arm `a`. For a history in which `a` has not been
  pulled, the index is `⊤` (a convention, the paper's index being defined for `t ≥ K`).
* "`KL-UCB-Kurt` is a well-defined algorithm" is: some LML learner `alg` satisfies
  `IsKLUCBKurt κ alg` (decision 7 of `blueprint.md`: the order of the first pulls and the tie
  rule are measurable choices of the policy).
* The first claim of the item is the frozen statement
  `Incognita.Statements.P005.kinf_empirical_usc`. -/
theorem Incognita.Statements.P005.klucbKurt_wellDefined {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ) :
    (∀ (n : ℕ) (a : α), Measurable (fun h : Learning.Hist Unit α ℝ n ↦
        Incognita.StochasticBandits.klucbKurtIndex κ n h a)) ∧
      ∃ alg : Learning.Algorithm Unit α ℝ, Incognita.StochasticBandits.IsKLUCBKurt κ alg := by
  sorry
