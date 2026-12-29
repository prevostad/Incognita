/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TieWindows
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # P017, `lem:excursions`: the structure of the excursions -/

@[expose] public section

/-- [INC-P017, Lemma `lem:excursions`] Under Assumption `ass:good`, almost surely: (i) the set `𝒪`
is open and has Lebesgue measure `1`; (ii) on each excursion the leader is constant, and the clocks
and the rewards of the other arms are constant; (iii) if an excursion ends at `β < 1`, then `st(β)`
is a tie, and the leader of the excursion belongs to `L(st(β))`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* Assumption `ass:good` is `LimitGame.IsGoodPolicy α Q`, and `ρ` is any measure given by Lemma
  `lem:prior`, `LimitGame.IsLeastFavourableLimit α ρ` (the paper fixes one after that lemma). No
  policy satisfies `ass:good`, by Theorem `thm:strict`; the lemma is a step of its proof by
  contradiction and is frozen as printed, without a satisfiability witness.
* `𝒪` is `LimitGame.oneLeaderTimes ρ ω` (Definition `def:excursion`). The excursion that contains
  `u ∈ 𝒪` is the connected component of `u` in `𝒪`, its leader is the only element of `L(st(u))`,
  and it ends at `LimitGame.excursionEnd ρ ω u`, the supremum of this component.
  `𝒪` is a subset of `[0, 1]` that contains neither `0` nor `1`, so it is open in `[0, 1]` when it
  is open in `(0, 1)`.
* In (iii), "`st(β)` is a tie" says that `st(β)` is a state with at least two leaders. -/
theorem Incognita.Statements.P017.excursions
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ) :
    ∀ᵐ ω ∂Q,
      (IsOpen (Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω) ∧
        MeasureTheory.volume (Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω) = 1) ∧
      ∀ u ∈ Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω, ∃ j,
        (∀ v ∈ connectedComponentIn
            (Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω) u,
          Incognita.StochasticBandits.LimitGame.leaders ρ
            (Incognita.StochasticBandits.LimitGame.pathState v ω) = {j}) ∧
        (∀ k, k ≠ j →
          ∀ v ∈ connectedComponentIn
              (Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω) u,
          ∀ v' ∈ connectedComponentIn
              (Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω) u,
            ω.2 v k = ω.2 v' k ∧ ω.1 v k = ω.1 v' k) ∧
        (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u < 1 →
          Incognita.StochasticBandits.LimitGame.pathState
              (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω ∈
            Incognita.StochasticBandits.LimitGame.stateSpace α ∧
          (Incognita.StochasticBandits.LimitGame.leaders ρ
            (Incognita.StochasticBandits.LimitGame.pathState
            (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω)).Nontrivial ∧
          j ∈ Incognita.StochasticBandits.LimitGame.leaders ρ
            (Incognita.StochasticBandits.LimitGame.pathState
            (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω)) := by
  sorry
