/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

/-! # P009, `lem:2a-gauss-mixture`: the Gaussian mixture martingale

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:2a-gauss-mixture`] Let `(B_n)_{n ≥ 0}` be a random walk with `𝒩(0, 1)`
steps, `B_0 = 0`, and `ϱ > 0`. Let `M_n = √(ϱ / (n + ϱ)) exp(B_n² / (2 (n + ϱ)))`. Then
`(M_n)_{n ≥ 0}` is a positive martingale with `M_0 = 1`, and `P(∃ n ≥ 0 : M_n ≥ e^y) ≤ e^{-y}` for
every `y ≥ 0`.

Differences of form with the paper:
* The steps are `ξ : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, measurable, independent
  (`iIndepFun`) with the law `𝒩(0, 1)` (`HasLaw`, Mathlib's `gaussianReal 0 1`), and
  `B_n = ∑_{i < n} ξ i`; the measurability of the steps is the paper's convention that random
  variables are measurable, and makes the natural filtration of the walk defined.
* "Martingale" is Mathlib's `Martingale` for the natural filtration of `(B_n)`
  (`Filtration.natural`, `𝓕_n = σ(B_0, …, B_n)`), which the paper leaves implicit; its
  conditional expectations being those of `ℙ`, it also forces the integrability of every `M_n`.
* The probability is the measure `ℙ` of the event, in `ℝ≥0∞`. -/
theorem Incognita.Statements.P009.gauss_mixture_martingale {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    let M : ℕ → Ω → ℝ := fun n ω ↦
      √(ϱ / (n + ϱ)) * Real.exp ((∑ i ∈ Finset.range n, ξ i ω) ^ 2 / (2 * (n + ϱ)))
    (∀ n ω, 0 < M n ω) ∧ (∀ ω, M 0 ω = 1) ∧
      MeasureTheory.Martingale M
        (MeasureTheory.Filtration.natural (fun n ω ↦ ∑ i ∈ Finset.range n, ξ i ω)
          fun n ↦ (Finset.measurable_sum (Finset.range n) fun i _ ↦ hξm i).stronglyMeasurable)
        ℙ ∧
      ∀ y : ℝ, 0 ≤ y → ℙ {ω | ∃ n, Real.exp y ≤ M n ω} ≤ ENNReal.ofReal (Real.exp (-y)) := by
  sorry
