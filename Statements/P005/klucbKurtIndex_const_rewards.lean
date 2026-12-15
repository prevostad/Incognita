/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KLUCBKurt
public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:index`(iii): the index of an arm whose rewards are all equal

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:index`(iii)] Let `κ > 1`. If the `N_a(t)` rewards of arm `a` are all
equal, then `U_a(t) = +∞` when `N_a(t) 𝒦_∞(κ) ≤ g(t, N_a(t))`, and `U_a(t) = -∞` otherwise.

Differences of form with the paper:
* The arms are any type `α` (the statement uses neither `K ≥ 2` nor a learner). The history
  `h` of the rounds `0, …, n - 1` is any LML history; the paper's `t` is `n`, its `N_a(t)` is
  `pullCount' n h a`, its `g` is `klucbKurtThreshold`, its `U_a(t)` is `klucbKurtIndex κ n h a`
  (in `EReal`, `+∞ = ⊤` and `-∞ = ⊥`), and `𝒦_∞(κ)` is `kurtKinfInfty κ` (decisions 6, 8 and 9 of
  `blueprint.md`).
* The paper's index is defined when the arm has been pulled (`N_a(t) ≥ 1`, at the rounds
  `t ≥ K`): this is the hypothesis `pullCount' n h a ≠ 0`. "The rewards of `a` are all equal" is:
  any two rounds `s, s'` of `h` at which `a` was pulled have the same reward. "Otherwise" is
  `g(t, N_a(t)) < N_a(t) 𝒦_∞(κ)`. -/
theorem Incognita.Statements.P005.klucbKurtIndex_const_rewards {α : Type*} [DecidableEq α]
    {κ : ℝ} (hκ : 1 < κ) {n : ℕ} (h : Learning.Hist Unit α ℝ n) (a : α)
    (ha : Learning.pullCount' n h a ≠ 0)
    (hconst : ∀ s s' : Fin n, (h s).action = a → (h s').action = a →
      (h s).feedback = (h s').feedback) :
    ((Learning.pullCount' n h a : ℝ) * Incognita.StochasticBandits.kurtKinfInfty κ ≤
        Incognita.StochasticBandits.klucbKurtThreshold n (Learning.pullCount' n h a) →
      Incognita.StochasticBandits.klucbKurtIndex κ n h a = ⊤) ∧
      (Incognita.StochasticBandits.klucbKurtThreshold n (Learning.pullCount' n h a) <
          (Learning.pullCount' n h a : ℝ) * Incognita.StochasticBandits.kurtKinfInfty κ →
        Incognita.StochasticBandits.klucbKurtIndex κ n h a = ⊥) := by
  sorry
