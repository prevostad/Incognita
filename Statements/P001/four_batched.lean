/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStrong

/-! # P001, `prop:four`(b): the batched value equals the value of the limit game

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Proposition `prop:four`(b), batched value `V^♭`] For every `K ≥ 2`:
`V^♭(H) = V_K(H)` for every compact `H ⊆ ℝ^K`, and `V_K = lim_{M → ∞} V^♭([-M, M]^K)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`;
  `ℝ^K` is `α → ℝ`.
* The strong model is any `(Ω, P, U, Y)` with `IsStrongModel α P U Y` (Definition `def:g-pol`;
  Mathlib has no Wiener measure); `V^♭(H)` is `LimitGame.batchedValueOn α P U Y H`, `V_K(H)` is
  `LimitGame.valueOn α H`, and `V_K` is `LimitGame.value α`, all in `[0, ∞]`.
* Since `V^♭([-M, M]^K)` is nondecreasing in `M`, its limit `lim_{M → ∞}` in `[0, ∞]` is written
  as `⨆ (M : ℝ) (_ : 0 < M), batchedValueOn α P U Y ([-M, M]^α)`, matching `LimitGame.localValue`
  in `four_local`.
* The equality `V_K = V_K^loc` of `prop:four`(b) is frozen separately in `four_local`. -/
theorem Incognita.Statements.P001.four_batched
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y) :
    (∀ H : Set (α → ℝ), IsCompact H →
      Incognita.StochasticBandits.LimitGame.batchedValueOn α P U Y H =
        Incognita.StochasticBandits.LimitGame.valueOn α H) ∧
    Incognita.StochasticBandits.LimitGame.value α =
      ⨆ (M : ℝ) (_ : 0 < M),
        Incognita.StochasticBandits.LimitGame.batchedValueOn α P U Y
          (Set.univ.pi fun _ ↦ Set.Icc (-M) M) := by
  sorry
