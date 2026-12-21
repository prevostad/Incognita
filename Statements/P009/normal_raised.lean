/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # P009, `lem:normal-raised`: the normal term with the raise

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:normal-raised`] For every `ϑ ∈ (0, 1]`, `ℓ > 0` and `Δ > 0`,
`(Δ² / 2) ∑_{s ≥ 1} Φ̄(√s Δ - B(ℓ, s)) ≤ ℓ + 5.2`, where `B(ℓ, s) = √(2ℓ + 2ϑ log₊(ℓ / s))`.

Differences of form with the paper (`blueprint.md`, decisions 20 and 21):
* `Φ̄(x)` is `cdf (gaussianReal 0 1) (-x)`; `log₊` is Mathlib's `Real.posLog`; `B(ℓ, s)` is
  written out as `√(2 (ℓ + ϑ log₊(ℓ / s)))`, the same number.
* The sum over `s ≥ 1` is the `tsum` over `s + 1`, `s ∈ ℕ`, and the summability of the series is
  stated (a `tsum` of a series that is not summable is `0`). -/
theorem Incognita.Statements.P009.normal_raised {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) {ℓ : ℝ}
    (hℓ : 0 < ℓ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Summable (fun s : ℕ ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * Real.posLog (ℓ / ((s : ℝ) + 1))))))) ∧
      Δ ^ 2 / 2 * ∑' s : ℕ, ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * Real.posLog (ℓ / ((s : ℝ) + 1)))))) ≤
        ℓ + 5.2 := by
  sorry
