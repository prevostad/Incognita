/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # P001, `lem:g-compact`(iii): the limit policies form a convex compact set

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-compact`(iii)] The set `𝒲` of limit policies is convex and compact.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`. A limit policy is `LimitGame.IsLimitPolicy α Q`
  (Definition `def:limit`).
* Convexity: for limit policies `Q, Q'` and `λ ∈ [0, 1]`, the measure `λ Q + (1 - λ) Q'` (with the
  weights in `ℝ≥0∞`) is a limit policy.
* Compactness is for the weak topology (the paper's topology of `𝒫(Ω)`, Section
  `sec:app-g-setting`): the set of the `Q : ProbabilityMeasure (Omega α)` that are limit
  policies is compact. -/
theorem Incognita.Statements.P001.limitPolicies_convex_compact
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    (∀ Q Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q' →
      ∀ l ∈ Set.Icc (0 : ℝ) 1, Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
        (ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q')) ∧
    IsCompact {Q : MeasureTheory.ProbabilityMeasure
        (Incognita.StochasticBandits.LimitGame.Omega α) |
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _)} := by
  sorry
