/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame

/-! # P001, `lem:g-like`(b): the moments of the likelihood

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-like`(b)] For a limit policy `Q`, `h ∈ ℝ^K` and `p ≥ 1`,
`E_Q[ℓ_h^p] ≤ e^{p(p-1)|h|²/2}`; in particular `E_Q[ℓ_h²] ≤ e^{|h|²}` (the case `p = 2`).

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`; `ℝ^K` is `α → ℝ`, and `|h|² = ∑_k h_k²`.
* A limit policy is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`); `ℓ_h` is
  `LimitGame.likelihood α h` (Definition `def:risk`), positive, and `ℓ_h^p` is the real power
  `Real.rpow` (`p` is real).
* The expectation is a Bochner integral; the statement also asserts that `ℓ_h^p` is integrable,
  which the paper's finite bound on the expectation of a nonnegative variable contains. -/
theorem Incognita.Statements.P001.likelihood_moment
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q) (h : α → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    MeasureTheory.Integrable
        (fun ω ↦ Incognita.StochasticBandits.LimitGame.likelihood α h ω ^ p) Q ∧
      ∫ ω, Incognita.StochasticBandits.LimitGame.likelihood α h ω ^ p ∂Q ≤
        Real.exp (p * (p - 1) * (∑ k, h k ^ 2) / 2) := by
  sorry
