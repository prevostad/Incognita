/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P009, `lem:ma3-blocks`: blocks of a Gaussian index

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:ma3-blocks`] Let `X_1, X_2, …` be i.i.d. of law `𝒩(θ₀, 1)`, `μ̂_n` their
empirical means, `x > 0`, `G : [1, ∞) → [0, ∞)` non-increasing, and `1 ≤ m ≤ M`. Then
`P(∃ n ∈ [m, M] ∩ ℕ : μ̂_n + √(2 G(n) / n) < θ₀ - x) ≤ exp (-(m / M) G(M) - m x² / 2)`.

Differences of form with the paper (`blueprint.md`, decision 21):
* The samples are `X : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, independent (`iIndepFun`) of
  law `gaussianReal θ₀ 1`, `X_i` being `X (i - 1)`, and `μ̂_n = (∑_{i < n} X i) / n`.
* `G` is a function `ℝ → ℝ`, nonnegative and non-increasing on `[1, ∞)` (its values elsewhere do
  not enter); `m` and `M` are real numbers.
* The probability is the measure `ℙ` of the event, in `ℝ≥0∞`, compared with `ENNReal.ofReal`. -/
theorem Incognita.Statements.P009.gaussian_index_blocks {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {θ₀ : ℝ}
    {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gaussianReal θ₀ 1) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {x : ℝ} (hx : 0 < x) {G : ℝ → ℝ}
    (hG0 : ∀ t, 1 ≤ t → 0 ≤ G t) (hG : AntitoneOn G (Set.Ici 1)) {m M : ℝ} (hm : 1 ≤ m)
    (hmM : m ≤ M) :
    ℙ {ω | ∃ n : ℕ, m ≤ n ∧ (n : ℝ) ≤ M ∧
        (∑ i ∈ Finset.range n, X i ω) / n + √(2 * G n / n) < θ₀ - x} ≤
      ENNReal.ofReal (Real.exp (-(m / M * G M) - m * x ^ 2 / 2)) := by
  sorry
