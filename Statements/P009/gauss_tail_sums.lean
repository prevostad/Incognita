/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # P009, `lem:2b-gauss`(b): sums of Gaussian tails along `√k`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:2b-gauss`(b)] Let `b > 0`. For every `ξ > 0`,
`∑_{k ≥ 1} e^{-ξ √k} ≤ e^{-ξ} (1 + 2 (1 + ξ) / ξ²)`; hence, for every `x > 0` and `T ≥ 1`,
`T x² ∑_{k ≥ 1} Φ̄(b + x √k) ≤ (2 T φ(b) / b³) χ(b x)`, where `χ(ξ) = (ξ²/2 + ξ + 1) e^{-ξ}`
(`s:2b-F`).

Differences of form with the paper (`blueprint.md`, decision 21):
* `Φ̄(x)` is `cdf (gaussianReal 0 1) (-x)`, `φ` is `gaussianPDFReal 0 1`, and `χ` is written out.
* The sums over `k ≥ 1` are real series over `k + 1`, `k ∈ ℕ`, stated with their summability (a
  `tsum` of a series that is not summable is `0`). The first claim is also `lem:2a-sums`(a),
  frozen as `Incognita.Statements.P009.sum_exp_neg_sqrt`.
* The horizon `T` is a natural number, as everywhere in the paper. -/
theorem Incognita.Statements.P009.gauss_tail_sums {b : ℝ} (hb : 0 < b) :
    (∀ ξ : ℝ, 0 < ξ →
      Summable (fun k : ℕ ↦ Real.exp (-(ξ * √((k : ℝ) + 1)))) ∧
        ∑' k : ℕ, Real.exp (-(ξ * √((k : ℝ) + 1))) ≤
          Real.exp (-ξ) * (1 + 2 * (1 + ξ) / ξ ^ 2)) ∧
    ∀ x : ℝ, 0 < x → ∀ T : ℕ, 1 ≤ T →
      Summable (fun k : ℕ ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (-(b + x * √((k : ℝ) + 1)))) ∧
        T * x ^ 2 * ∑' k : ℕ, ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
            (-(b + x * √((k : ℝ) + 1))) ≤
          2 * T * ProbabilityTheory.gaussianPDFReal 0 1 b / b ^ 3 *
            (((b * x) ^ 2 / 2 + b * x + 1) * Real.exp (-(b * x))) := by
  sorry
