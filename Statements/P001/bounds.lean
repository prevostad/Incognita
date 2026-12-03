/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import Incognita.StochasticBandits.MinimaxConstants

/-! # P001, `thm:bounds`: bounds on the value

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Theorem `thm:bounds`, the two-sided bound] For every `K ≥ 2`,
`κ λ_K √(K - 1) ≤ V_K ≤ 2 √2 √K`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, any enumeration) and
  `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* `V_K` is `LimitGame.value α` (Definition `def:risk`), in `[0, ∞]`, and the bounds are real
  numbers embedded by `ENNReal.ofReal`; `K` is `Fintype.card α`.
* `κ` and `λ_K` are `kappa` and `lambdaK K` (Definition `def:kappa`: `κ = 2a⋆ / (1 + a⋆²)` with
  `a⋆ = √(2u⋆)`, `u⋆` the positive root of `e^u = 1 + 2u`, and `λ_K = exp(-K h(1/K) / (K - 1))`
  with `h` the binary entropy in nats).
* The non-asymptotic Gaussian bound of the same theorem is the frozen statement
  `bounds_gaussian`. -/
theorem Incognita.Statements.P001.bounds
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    ENNReal.ofReal (Incognita.StochasticBandits.kappa *
        Incognita.StochasticBandits.lambdaK (Fintype.card α) *
        Real.sqrt ((Fintype.card α : ℝ) - 1)) ≤ Incognita.StochasticBandits.LimitGame.value α ∧
      Incognita.StochasticBandits.LimitGame.value α ≤
        ENNReal.ofReal (2 * Real.sqrt 2 * Real.sqrt (Fintype.card α)) := by
  sorry
