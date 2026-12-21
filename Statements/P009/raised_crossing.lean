/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P009, `lem:raised-crossing`: crossing of a raised boundary

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:raised-crossing`] Let `(S_n)` be a random walk with `𝒩(0, 1)` steps,
`ϑ ∈ (0, 1]`, `ℓ > 0` and `γ > 0`. Let `b = √(2ℓ)`, `y = b² γ`, `υ = b² / (b² + 1)`, and
`M_ϑ(ℓ, y) = min {ℓ / (ϑ + 1) + 2, 4 ℓ^{1-ϑ} / y² + 2^{ϑ+2} Γ(2ϑ + 2) ℓ / y^{2ϑ+2}}`. Then
`q(γ; ℓ) = P(∃ n ≥ 1 : S_n ≤ -γ n - B(ℓ, n) √n)`, with `B(ℓ, n) = √(2ℓ + 2ϑ log₊(ℓ / n))`, is at
most `φ(b)/b [M_ϑ(ℓ, y) + (ℓ + 1) e^{-y/√2}
+ 2 √e √(1 + b⁻²) (1 + 2 (b² + 1) log(1 + 1/(υ y))) e^{-υ y}]`.

Differences of form with the paper (`blueprint.md`, decision 21):
* The steps are `ξ : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, measurable, independent
  (`iIndepFun`) of law `𝒩(0, 1)`, and `S_n = ∑_{i < n} ξ i`, `n ≥ 1`. The measurability of the
  steps is the paper's convention that random variables are measurable.
* `φ` is `gaussianPDFReal 0 1`, `Γ` is `Real.Gamma`, `log₊` is `Real.posLog`, `√e` is
  `√(exp 1)`; `B(ℓ, n)` is written out as `√(2 (ℓ + ϑ log₊(ℓ / n)))`.
* The probability is the measure `ℙ` of the event, in `ℝ≥0∞`, compared with `ENNReal.ofReal`. -/
theorem Incognita.Statements.P009.raised_crossing {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) {ℓ : ℝ}
    (hℓ : 0 < ℓ) {γ : ℝ} (hγ : 0 < γ) :
    let b := √(2 * ℓ)
    let y := b ^ 2 * γ
    let υ := b ^ 2 / (b ^ 2 + 1)
    let M := min (ℓ / (ϑ + 1) + 2)
      (4 * ℓ ^ (1 - ϑ) / y ^ 2 + 2 ^ (ϑ + 2) * Real.Gamma (2 * ϑ + 2) * ℓ / y ^ (2 * ϑ + 2))
    ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ ∑ i ∈ Finset.range n, ξ i ω ≤
        -γ * n - √(2 * (ℓ + ϑ * Real.posLog (ℓ / n))) * √(n : ℝ)} ≤
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 b / b *
        (M + (ℓ + 1) * Real.exp (-(y / √2)) +
          2 * √(Real.exp 1) * √(1 + 1 / b ^ 2) *
            (1 + 2 * (b ^ 2 + 1) * Real.log (1 + 1 / (υ * y))) * Real.exp (-(υ * y)))) := by
  sorry
