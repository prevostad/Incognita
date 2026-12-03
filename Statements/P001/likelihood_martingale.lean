/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame

/-! # P001, `lem:g-like`(a): the likelihood process is a martingale of mean one

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-like`(a)] For a limit policy `Q` and `h ∈ ℝ^K`, the process
`ℓ_h(t) = exp(⟨h, X(t)⟩ - ½ ∑_k h_k² τ_k(t))`, `t ∈ [0, 1]`, is a continuous `Q`-martingale, and
`E_Q[ℓ_h] = 1`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* A limit policy is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`); `ℓ_h = ℓ_h(1)` is
  `LimitGame.likelihood α h` (Definition `def:risk`).
* The martingale is a Mathlib `Martingale` for the coordinate filtration `LimitGame.filtration α`
  (Definition `def:alloc`); the paper's proof works in the augmented filtration, which gives the
  same martingales by its Lemma `lem:g-UA`. The paths of `ℓ_h(·)` are continuous since `X` and
  `τ` are (`Omega α` is a space of continuous paths), so continuity is not a separate claim. -/
theorem Incognita.Statements.P001.likelihood_martingale
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q) (h : α → ℝ) :
    MeasureTheory.Martingale
        (fun t ω ↦ Real.exp (∑ k, h k * ω.1 t k - (∑ k, h k ^ 2 * ω.2 t k) / 2))
        (Incognita.StochasticBandits.LimitGame.filtration α) Q ∧
      ∫ ω, Incognita.StochasticBandits.LimitGame.likelihood α h ω ∂Q = 1 := by
  sorry
