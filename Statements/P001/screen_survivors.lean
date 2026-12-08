/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.ScreenCore

/-! # P001, `lem:u-survive`: the survivors of the screening

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:u-survive`] Setting of Appendix `sec:app-u-screen`: `ν ∈ 𝒞(a,b,σ̄,σ_p)^K`
with means `μ_k`, `N ≥ 1`, `A > 0`, Stage 1 of Screen-Core run on the reward table, with active
sets `S_0 = [K] ⊇ S_1 ⊇ ⋯ ⊇ S_N = S`, radii `ρ_n`, empirical means `μ̂_k(n)`,
`D_k := max_{1 ≤ n ≤ N} (|μ̂_k(n) - μ_k| - ρ_n)_+`, `D := ∑_k D_k`, `μ⋆ := max_k μ_k`,
`Δ_k := μ⋆ - μ_k`. Fix any realization of the reward table. For `n ∈ [N]` let `i_n` be the smallest
index in `argmax_{i ∈ S_{n-1}} μ̂_i(n)`. Then:
(i) `i_n ∈ S_n`, and every `k ∈ S_{n-1} ∖ S_n` satisfies `μ_{i_n} > μ_k - D_k - D_{i_n}`;
(ii) for every `n ∈ {0, …, N}`, `max_{i ∈ S_n} μ_i ≥ μ⋆ - 2D`; in particular `μ⋆ - μ⋆_S ≤ 2D`;
(iii) for every `n ∈ [N]` and every `k ∈ S_n`, `Δ_k ≤ 4ρ_n + 4D`;
(iv) for all `i, j ∈ S`, `μ_i - μ_j ≤ 4ρ_N + 2D`; and `|μ̂_ref - μ_{i_0}| ≤ ρ_N + D`, where `i_0`
is the smallest index in `argmax_{i ∈ S} μ̂_i(N)` and `μ̂_ref = μ̂_{i_0}(N)`.

Differences of form with the paper:

* The arms are a finite type `α` with `[Nontrivial α]` (`K ≥ 2`) and a linear order
  `[LinearOrder α]`, the order of the indices of `[K]` that "the smallest index" refers to.
* `𝒞(a, b, σ̄, σ_p)` is `subGaussClass a b σbar σp` (Definition `def:class`) with its conventions
  `a < b`, `0 < σ̄ ≤ σ_p`; the means are given by their defining equations `μ k = ∫ y dν_k`.
* The realization of the table is any `x : α → ℕ → ℝ`, `x k i` the `(i+1)`-th reward of arm `k`;
  `μ̂_k(n)` is `(∑_{i < n} x k i) / n`, `ρ_n` is `ScreenCore.radius σp A N n`, `S_n` is
  `ScreenCore.active σp A N x n`, `D_k` is `ScreenCore.excess σp A N (μ k) (x k)`, `μ⋆` is the
  real `⨆ k, μ k` (a maximum over the finite `α`).
* `N = ⌊δT/K⌋` is any natural number `N ≥ 1` (the lemma uses no other property of `N`, `δ`, `T`).
* The cycle `n ∈ [N]` of (i) is written `n + 1` with `n < N`; `i_n` and `i_0` are given by their
  defining properties (in the set, a maximizer, the smallest maximizer).
* "`max_{i ∈ S_n} μ_i ≥ μ⋆ - 2D`" is "some `i ∈ S_n` has `μ_i ≥ μ⋆ - 2D`" (the sets are finite);
  its case `n = N` is the "in particular", `μ⋆_S = max_{i ∈ S} μ_i`. -/
theorem Incognita.Statements.P001.screen_survivors
    {α : Type*} [Fintype α] [Nontrivial α] [LinearOrder α]
    (a b σbar σp : ℝ) (hab : a < b) (hσbar : 0 < σbar) (hσp : σbar ≤ σp)
    (ν : α → MeasureTheory.Measure ℝ)
    (hν : ∀ k, ν k ∈ Incognita.StochasticBandits.subGaussClass a b σbar σp)
    (μ : α → ℝ) (hμ : ∀ k, μ k = ∫ y, y ∂(ν k)) (A : ℝ) (hA : 0 < A) (N : ℕ) (hN : 1 ≤ N)
    (x : α → ℕ → ℝ) :
    -- (i)
    (∀ n < N, ∀ i, i ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x n →
      (∀ j ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x n,
        (∑ l ∈ Finset.range (n + 1), x j l) / (n + 1 : ℕ) ≤
          (∑ l ∈ Finset.range (n + 1), x i l) / (n + 1 : ℕ)) →
      (∀ j ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x n,
        (∑ l ∈ Finset.range (n + 1), x j l) / (n + 1 : ℕ) =
          (∑ l ∈ Finset.range (n + 1), x i l) / (n + 1 : ℕ) → i ≤ j) →
      i ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x (n + 1) ∧
      ∀ k ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x n,
        k ∉ Incognita.StochasticBandits.ScreenCore.active σp A N x (n + 1) →
        μ k - Incognita.StochasticBandits.ScreenCore.excess σp A N (μ k) (x k) -
          Incognita.StochasticBandits.ScreenCore.excess σp A N (μ i) (x i) < μ i) ∧
    -- (ii)
    (∀ n ≤ N, ∃ i ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x n,
      (⨆ k, μ k) - 2 * ∑ k, Incognita.StochasticBandits.ScreenCore.excess σp A N (μ k) (x k) ≤
        μ i) ∧
    -- (iii)
    (∀ n, 1 ≤ n → n ≤ N → ∀ k ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x n,
      (⨆ j, μ j) - μ k ≤ 4 * Incognita.StochasticBandits.ScreenCore.radius σp A N n +
        4 * ∑ j, Incognita.StochasticBandits.ScreenCore.excess σp A N (μ j) (x j)) ∧
    -- (iv)
    (∀ i ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x N,
      ∀ j ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x N,
        μ i - μ j ≤ 4 * Incognita.StochasticBandits.ScreenCore.radius σp A N N +
          2 * ∑ k, Incognita.StochasticBandits.ScreenCore.excess σp A N (μ k) (x k)) ∧
    (∀ i₀ ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x N,
      (∀ j ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x N,
        (∑ l ∈ Finset.range N, x j l) / N ≤ (∑ l ∈ Finset.range N, x i₀ l) / N) →
      (∀ j ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x N,
        (∑ l ∈ Finset.range N, x j l) / N = (∑ l ∈ Finset.range N, x i₀ l) / N → i₀ ≤ j) →
      |(∑ l ∈ Finset.range N, x i₀ l) / N - μ i₀| ≤
        Incognita.StochasticBandits.ScreenCore.radius σp A N N +
          ∑ k, Incognita.StochasticBandits.ScreenCore.excess σp A N (μ k) (x k)) := by
  sorry
