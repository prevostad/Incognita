/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Models

/-! # P007, `lem:kinf-gauss`: `𝒦_inf` on Gaussian laws with unknown mean and variance

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kinf-gauss`] For every `μ₀ ∈ ℝ`, `v > 0` and `μ ≥ μ₀`,
`𝒦_inf(𝒩(μ₀, v), μ; 𝓖) = (1 / 2) log (1 + (μ - μ₀)² / v)`.

Differences of form with the paper:
* `𝒩(μ₀, v)` is Mathlib's `gaussianReal μ₀ v` with variance `v : NNReal`, `0 < v`; `𝓖` is
  `Incognita.StochasticBandits.gaussianLaws` (Definition `def:models`).
* `𝒦_inf` is LMLExplore's `dInf` in `ℝ≥0∞`; the nonnegative real value on the right-hand side is
  embedded via `ENNReal.ofReal`. -/
theorem Incognita.Statements.P007.kinf_gaussian {μ₀ : ℝ} {v : NNReal} (hv : 0 < v) {μ : ℝ}
    (hμ : μ₀ ≤ μ) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.gaussianLaws
        (ProbabilityTheory.gaussianReal μ₀ v) μ =
      ENNReal.ofReal (1 / 2 * Real.log (1 + (μ - μ₀) ^ 2 / (v : ℝ))) := by
  sorry
