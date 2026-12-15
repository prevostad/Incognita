/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P005, `cor:confseq`: a scale-free confidence sequence for the mean

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Corollary `cor:confseq`] Let `κ > 1`, `P ∈ 𝓗_κ`, `X_1, X_2, …` independent with law
`P`, `P̂_n = (1/n) ∑_{i ≤ n} δ_{X_i}`, `P̂⁻_n` the empirical law of `-X_1, …, -X_n`, `x ≥ 0` and
`b_n := x + 1 + 2 log (n + 1)`. Let `U⁺_n := sup {μ : n 𝒦(P̂_n, μ) ≤ b_n}` and
`U⁻_n := sup {μ : n 𝒦(P̂⁻_n, μ) ≤ b_n}`. Then `ℙ(∀ n ≥ 1 : -U⁻_n ≤ m(P) ≤ U⁺_n) ≥ 1 - 2 e^{-x}`.

Differences of form with the paper:
* `𝓗_κ` is `kurtosisLaws κ`, `m(P)` is `∫ y, id y ∂P`, `𝒦(P, μ)` is LMLExplore's
  `dInf (kurtosisLaws κ) P μ`, in `ℝ≥0∞`; `n 𝒦` is the product in `ℝ≥0∞`, compared with
  `ofReal b_n` (`b_n ≥ 1`).
* The sample is `X : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, each `X n` of law `P` (`HasLaw`)
  and the family independent (`iIndepFun`); the paper's `X_1, …, X_n` are `X 0, …, X (n - 1)`;
  `P̂_n` is `(n : ℝ≥0∞)⁻¹ • ∑_{l < n} δ_{X l ω}` and `P̂⁻_n` is the same with `-X l ω`.
* `U^±_n` are suprema in `EReal` of the images of the sets of reals (`sup ∅ = -∞`, as the index
  `klucbKurtIndex`), written out; the inequalities are in `EReal`.
* The probability is the measure `ℙ` of the event, in `ℝ≥0∞`; `1 - 2 e^{-x}` is
  `1 - ofReal (2 e^{-x})`, truncated at `0` where the paper's bound is negative. -/
theorem Incognita.Statements.P005.confidence_sequence {κ : ℝ} (hκ : 1 < κ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.kurtosisLaws κ)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ) (x : ℝ) (hx : 0 ≤ x) :
    1 - ENNReal.ofReal (2 * Real.exp (-x)) ≤
      ℙ {ω | ∀ n : ℕ, 1 ≤ n →
        -sSup ((fun μ : ℝ ↦ (μ : EReal)) '' {μ : ℝ | (n : ENNReal) *
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
              ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (-X l ω)) μ ≤
            ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1))}) ≤
          ((∫ y, id y ∂P : ℝ) : EReal) ∧
        ((∫ y, id y ∂P : ℝ) : EReal) ≤
          sSup ((fun μ : ℝ ↦ (μ : EReal)) '' {μ : ℝ | (n : ENNReal) *
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
              ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω)) μ ≤
            ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1))})} := by
  sorry
