/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame

/-! # P001, `prop:four`(a): the minimax theorem

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Proposition `prop:four`(a)] For every `K ≥ 2`, `V_K` is the supremum of the Bayes
values `B_K(Π)` over the finitely supported priors `Π` on `ℝ^K`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, any enumeration) and
  `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* `V_K` is `LimitGame.value α` and `B_K(Π) = inf_{Q ∈ 𝒲} ∫ r(Q, h) Π(dh)` is
  `LimitGame.bayesValue α Π` (Definition `def:risk`), both in `[0, ∞]`; the identity holds in
  `[0, ∞]`, as the paper notes after its proof.
* A finitely supported prior is a probability measure `prior` on `α → ℝ` that gives mass `0` to
  the complement of a finite set (a prior is a probability, as in the proof, where `𝒫_f` is the
  set of the finitely supported probabilities). -/
theorem Incognita.Statements.P001.four_minimax
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.value α =
      ⨆ (prior : MeasureTheory.Measure (α → ℝ))
        (_ : MeasureTheory.IsProbabilityMeasure prior)
        (_ : ∃ s : Finset (α → ℝ), prior (↑s)ᶜ = 0),
        Incognita.StochasticBandits.LimitGame.bayesValue α prior := by
  sorry
