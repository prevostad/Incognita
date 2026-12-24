/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P005, `thm:deviation`, last sentence: the events are measurable

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`), which resolves the
statement correction SC1; its docstring gives the statement in words and every difference of form
with the paper. -/

@[expose] public section

/-- [INC-P005, Theorem `thm:deviation`, last sentence: "the events are measurable"] Let `κ > 1`,
`P ∈ 𝓗_κ`, let `X_1, X_2, …` be independent random variables with law `P`, and
`P̂_n = (1/n) ∑_{i ≤ n} δ_{X_i}`. The events of the theorem are measurable:
* the first event of (i), `{∃ n ≥ 1 : n 𝒦(P̂_n, m(P)) ≥ x + 1 + 2 log (n + 1)}`, for every `x ≥ 0`;
* the second event of (i), `{n 𝒦(P̂_n, m(P)) ≥ x}`, for every `n ≥ 1` and `x ∈ ℝ`;
* the event of (ii), `{𝒦(P̂_n, μ - δ) ≤ 𝒦(P, μ) - ε}`, for every `μ ∈ ℝ`, `ε > 0`, `δ > 0` and
  `n ≥ 1`.

Differences of form with the paper:
* The three events are, character for character, those of the frozen statements
  `Incognita.Statements.P005.kinf_upper_deviation` and
  `Incognita.Statements.P005.kinf_lower_deviation`, with the conventions explained there: `𝓗_κ` is
  `kurtosisLaws κ`, `𝒦(P, μ)` is LMLExplore's `dInf (kurtosisLaws κ) P μ` in `ℝ≥0∞`, `P̂_n` is
  `(n : ℝ≥0∞)⁻¹ • ∑_{l < n} δ_{X l ω}`, `n 𝒦 ≥ b` is `ofReal b ≤ n 𝒦`, and
  `𝒦(P̂_n, μ - δ) ≤ 𝒦(P, μ) - ε` is `𝒦(P̂_n, μ - δ) + ofReal ε ≤ 𝒦(P, μ)`.
* The hypothesis `∀ n, Measurable (X n)` is added to those of these two statements: the paper's
  `X_n` are random variables, hence measurable functions on `Ω`, whereas `HasLaw` gives only their
  almost everywhere measurability, which does not make the events measurable.
* In (ii) the paper's `δ` is the one that the theorem provides for `P`, `μ`, `ε`, `κ`; the claim is
  stated for every `δ > 0`, hence for that one, whichever it is. -/
theorem Incognita.Statements.P005.deviation_measurableSet {κ : ℝ} (hκ : 1 < κ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.kurtosisLaws κ)
    {X : ℕ → Ω → ℝ} (hXm : ∀ n, Measurable (X n))
    (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ) (hind : ProbabilityTheory.iIndepFun X ℙ) :
    (∀ x : ℝ, 0 ≤ x →
      MeasurableSet {ω | ∃ n : ℕ, 1 ≤ n ∧
        ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1)) ≤
          (n : ENNReal) * LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
            (∫ y, id y ∂P)}) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
        MeasurableSet {ω | ENNReal.ofReal x ≤
          (n : ENNReal) * LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
            (∫ y, id y ∂P)}) ∧
      ∀ μ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 1 ≤ n →
        MeasurableSet {ω | LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
            (μ - δ) + ENNReal.ofReal ε ≤
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ} := by
  sorry
