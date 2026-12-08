/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.ScreenCore

/-! # P001, `lem:u-cost`: the cost of the screening, whatever the gaps

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:u-cost`] Setting of Appendix `sec:app-u-screen`: `ν ∈ 𝒞(a,b,σ̄,σ_p)^K`
with means `μ_k`, `Δ_k := max_i μ_i - μ_k`, `N ≥ 1`, Stage 1 of Screen-Core run on the reward
table, `D_k := max_{1 ≤ n ≤ N} (|μ̂_k(n) - μ_k| - ρ_n)_+`, `D := ∑_k D_k`. Assume `A ≥ 8` and fix
any realization of the reward table. Let `n_k` be the number of pulls of arm `k` in Stage 1.
Then, for every `k ∈ [K]`, `Δ_k n_k ≤ (b - a) + 16 σ_p √(A N) + 8 N D`.

Differences of form with the paper:

* The arms are a finite type `α` with `[Nontrivial α]` (`K ≥ 2`); `[DecidableEq α]` only makes
  the count `n_k` computable as a cardinality.
* `𝒞(a, b, σ̄, σ_p)` is `subGaussClass a b σbar σp` (Definition `def:class`) with its conventions
  `a < b`, `0 < σ̄ ≤ σ_p`; the means are given by their defining equations `μ k = ∫ y dν_k`.
* The realization of the table is any `x : α → ℕ → ℝ`, `x k i` the `(i+1)`-th reward of arm `k`;
  `n_k` is `ScreenCore.pulls σp A N x k` (the number of cycles `n ∈ [N]` with `k ∈ S_{n-1}`),
  `D_k` is `ScreenCore.excess σp A N (μ k) (x k)`, `max_i μ_i` is the real `⨆ i, μ i`.
* `N = ⌊δT/K⌋` is any natural number `N ≥ 1` (the lemma uses no other property of `N`, `δ`, `T`).
  `A ≥ 8` replaces the setting's `A > 0`. -/
theorem Incognita.Statements.P001.screen_cost
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (a b σbar σp : ℝ) (hab : a < b) (hσbar : 0 < σbar) (hσp : σbar ≤ σp)
    (ν : α → MeasureTheory.Measure ℝ)
    (hν : ∀ k, ν k ∈ Incognita.StochasticBandits.subGaussClass a b σbar σp)
    (μ : α → ℝ) (hμ : ∀ k, μ k = ∫ y, y ∂(ν k)) (A : ℝ) (hA : 8 ≤ A) (N : ℕ) (hN : 1 ≤ N)
    (x : α → ℕ → ℝ) (k : α) :
    ((⨆ i, μ i) - μ k) * Incognita.StochasticBandits.ScreenCore.pulls σp A N x k ≤
      (b - a) + 16 * σp * √(A * N) +
        8 * N * ∑ j, Incognita.StochasticBandits.ScreenCore.excess σp A N (μ j) (x j) := by
  sorry
