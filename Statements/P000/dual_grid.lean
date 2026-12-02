/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf

/-! # P000, `lem:grid`: a grid for the dual formula

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:grid`] Let `y_1, …, y_n ∈ [0, 1]` with empirical distribution `Ĝ`,
`r ∈ [0, 1)`, `F(λ) = ∑_{i ≤ n} log (1 - λ (y_i - r))`, and (Definition `def:empkinf`)
`τ_n = 1 - 1/(2n)`, `λ^(k) = τ_n^k / (1 - r)`, `k_n = ⌈2n log (n/(1-r))⌉ + 1`. Let `n ≥ 1` and
`z ≥ 2`. If `n 𝒦_inf(Ĝ, r) ≥ z`, then `F(λ^(k)) ≥ z - 2` for some `k ∈ {1, …, k_n}`. Moreover
`λ^(k) ∈ [0, 1/(1-r))` for `k ≥ 1`, and `k_n ≤ (4 + 2κ(r)) n²`.

Differences of form with the paper:
* The reals are `y : ℕ → ℝ`, indexed from `0`: `y_1, …, y_n` are `y 0, …, y (n - 1)`.
  `Ĝ` is written `(n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (y i)`, the uniform average
  of the Dirac masses at `y 0, …, y (n - 1)`.
* `𝒦_inf(Ĝ, r)` is `LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws Ĝ r` (the primal
  formula, as in the other frozen statements of P000; equal to the paper's dual definition for a
  law on `[0, 1]` and `r ∈ [0, 1)`, Lemma `lem:primal`), an `ℝ≥0∞`; `n 𝒦_inf(Ĝ, r) ≥ z` is
  `ENNReal.ofReal z ≤ n * 𝒦_inf(Ĝ, r)`, equivalent because `𝒦_inf(Ĝ, r)` is finite.
* `λ^(k)` is written out, `k_n` is `⌈2 n log (n/(1-r))⌉₊ + 1` (`Nat.ceil`, equal to the integer
  ceiling since `n / (1 - r) ≥ 1`), and `κ(r) = log (1/(1-r))`. -/
theorem Incognita.Statements.P000.dual_grid {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 2 ≤ z) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {y : ℕ → ℝ} (hy : ∀ i < n, y i ∈ Set.Icc (0 : ℝ) 1) :
    (ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
        ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (y i)) r →
      ∃ k ∈ Finset.Icc 1 (⌈2 * n * Real.log (n / (1 - r))⌉₊ + 1),
        z - 2 ≤ ∑ i ∈ Finset.range n,
          Real.log (1 - (1 - 1 / (2 * n)) ^ k / (1 - r) * (y i - r))) ∧
      (∀ k : ℕ, 1 ≤ k → (1 - 1 / (2 * (n : ℝ))) ^ k / (1 - r) ∈ Set.Ico (0 : ℝ) (1 / (1 - r))) ∧
      ((⌈2 * n * Real.log (n / (1 - r))⌉₊ + 1 : ℕ) : ℝ) ≤
        (4 + 2 * Real.log (1 / (1 - r))) * n ^ 2 := by
  sorry
