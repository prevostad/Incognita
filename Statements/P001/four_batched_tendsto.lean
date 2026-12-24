/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStrong

/-! # P001, `prop:four`(b): the value is the limit of the batched values of the boxes

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Proposition `prop:four`(b), the limit] For every `K ≥ 2`:
`V_K = lim_{M → ∞} V^♭([-M, M]^K)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`;
  `ℝ^K` is `α → ℝ`.
* The strong model is any `(Ω, P, U, Y)` with `IsStrongModel α P U Y` (Definition `def:g-pol`), as
  in `four_batched`; `V^♭(H)` is `LimitGame.batchedValueOn α P U Y H` and `V_K` is
  `LimitGame.value α`, both in `[0, ∞]`.
* The limit is for `M → ∞` in `ℝ`, in the topology of `[0, ∞]`; `V_K` is finite (Theorem
  `thm:bounds`), so it is a limit of real numbers. For `M < 0` the box is empty and its value is
  `0`.
* The other claims of (b) are frozen separately: `V^♭(H) = V_K(H)` for every compact `H`
  (`four_batched`, which also gives `V_K` as a supremum over `M > 0`) and `V_K = V_K^loc`
  (`four_local`). -/
theorem Incognita.Statements.P001.four_batched_tendsto
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y) :
    Filter.Tendsto
      (fun M : ℝ ↦ Incognita.StochasticBandits.LimitGame.batchedValueOn α P U Y
        (Set.univ.pi fun _ ↦ Set.Icc (-M) M))
      Filter.atTop (nhds (Incognita.StochasticBandits.LimitGame.value α)) := by
  sorry
