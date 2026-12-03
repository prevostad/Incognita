/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame

/-! # P001, `lem:g-min`(iii): the minima are attained

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-min`(iii)] For a nonempty `H ⊆ ℝ^K` and a Borel probability `Π` on
`ℝ^K`, the infima `V_K(H) = inf_Q sup_{h ∈ H} r(Q, h)` (in particular `V_K = V_K(ℝ^K)`) and
`B_K(Π) = inf_Q ∫ r(Q, h) Π(dh)` are attained by limit policies.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* A limit policy is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`); `r(Q, h)` is
  `LimitGame.risk α Q h`, `V_K(H)` is `LimitGame.valueOn α H`, `V_K` is `LimitGame.value α` and
  `B_K(Π)` is `LimitGame.bayesValue α Π` (Definitions `def:risk`, `def:batched`), in `[0, ∞]`.
* The case `V_K` is stated apart (third conjunct), with `LimitGame.value α`, which is
  `valueOn α univ` by definition. -/
theorem Incognita.Statements.P001.values_attained
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {H : Set (α → ℝ)} (hH : H.Nonempty)
    (prior : MeasureTheory.Measure (α → ℝ)) [MeasureTheory.IsProbabilityMeasure prior] :
    (∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ⨆ h ∈ H, Incognita.StochasticBandits.LimitGame.risk α Q h =
          Incognita.StochasticBandits.LimitGame.valueOn α H) ∧
    (∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α Q h ∂prior =
          Incognita.StochasticBandits.LimitGame.bayesValue α prior) ∧
    ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ⨆ h, Incognita.StochasticBandits.LimitGame.risk α Q h =
          Incognita.StochasticBandits.LimitGame.value α := by
  sorry
