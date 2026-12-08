/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStrong

/-! # P001, `lem:g-bridge`: reading the whole path does not help

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-bridge`] For every discrete policy `π` with grid `(t_i)_{i ≤ m}`
there is a batched policy `π^♭` on the same grid such that, for every `h ∈ ℝ^K`, the allocation
`τ` has the same law under `ℙ_h` for `π^♭` as for `π`. In particular `r(π^♭, h) = r(π, h)` for
every `h`.

Differences of form with the paper:

* The strong model is any `(Ω, P, U, Y)` with `IsStrongModel α P U Y`: `U` uniform on `[0, 1]`,
  independent standard Brownian motions `Y_k ∈ C([0, ∞), ℝ)` independent of `U` (Mathlib has no
  Wiener measure). The law of `(U, Y)` is `ℙ_0`, that of `(U, drift α h Y)` is `ℙ_h`, and every
  quantity below depends only on these laws. `α` is finite with `[Nontrivial α]` (`K ≥ 2`).
* A discrete policy is a `DiscretePolicy α` (the rule of cell `i` reads `U` and `X` stopped at
  `t_i`: the paper's policies); `π.run u y`, `π.law P U Y`, `π.risk P U Y h` are `(X, τ)`, `Q^π`
  and `r(π, h)` (in `[0, ∞]`).
* "The allocation has the same law under `ℙ_h`" is the equality of the images of `P` by
  `ω ↦ τ` for both policies run on the drifted paths `drift α h Y` (laws on
  `C([0, 1], ℝ^α)`). -/
theorem Incognita.Statements.P001.bridge_batched
    {α : Type*} [Fintype α] [Nontrivial α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) :
    ∃ πb : Incognita.StochasticBandits.LimitGame.DiscretePolicy α, πb.IsBatched ∧ πb.grid = π.grid ∧
      ∀ h : α → ℝ,
        P.map (fun ω ↦ πb.alloc (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) =
          P.map (fun ω ↦ π.alloc (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) ∧
        πb.risk P U Y h = π.risk P U Y h := by
  sorry
