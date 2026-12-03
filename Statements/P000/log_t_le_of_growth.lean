/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid

/-! # P000, `lem:growth`: growth of the grid

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:growth`] Let `k₀ ≥ 1` and `β₀ ≥ 0` with `x_j ≤ 1 + β₀` for every
`j > k₀`, let `S` be a finite set of batches, `n ≥ k₀`, and `W' ≥ ∑_{k₀ < j ≤ n, j ∉ S} B_j`
(`B_j = t_j - t_(j-1)`). If `h'` batches of `(k₀, n]` belong to `S`, then
`log t_n ≤ (1 + β₀)^h' (log (t_(k₀) + W') + h' log 2)`.

Differences of form with the paper:
* The grid is `g : Incognita.BatchedBandits.Grid K` [INC-P006] (batch ends `0 = t 0 < t 1 < ⋯`,
  `t 1 ≥ max(2, K)`), for any number of arms `K`; `x_j` is `g.ratio j`, `B_j` is
  `(g.t j : ℝ) - g.t (j - 1)`.
* `S` is a `Finset ℕ`; `W'` is a real number; the batches `j ∈ (k₀, n]` are `Finset.Ioc k₀ n`.
* The number `h'` of batches of `(k₀, n]` in `S` is a natural number given with the hypothesis
  `hh' : ((Finset.Ioc k₀ n).filter (· ∈ S)).card = h'`, the paper's "if `h'` batches of
  `(k₀, n]` belong to `S`".
* The lemma sits in the appendix "Upper bound when `x = 1`", whose standing assumption is
  `x_ℓ → 1`; the lemma has its own hypothesis on the ratios (`x_j ≤ 1 + β₀` for `j > k₀`) and does
  not use `x_ℓ → 1`, so it is stated on every grid, which contains the paper's case. -/
theorem Incognita.Statements.P000.log_t_le_of_growth {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) {k₀ n : ℕ} (hk₀ : 1 ≤ k₀) (hkn : k₀ ≤ n)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (hx : ∀ j : ℕ, k₀ < j → g.ratio j ≤ 1 + β₀) (S : Finset ℕ)
    {W' : ℝ} (hW' : ∑ j ∈ (Finset.Ioc k₀ n).filter (· ∉ S), ((g.t j : ℝ) - g.t (j - 1)) ≤ W')
    {h' : ℕ} (hh' : ((Finset.Ioc k₀ n).filter (· ∈ S)).card = h') :
    Real.log (g.t n) ≤ (1 + β₀) ^ h' * (Real.log (g.t k₀ + W') + h' * Real.log 2) := by
  sorry
