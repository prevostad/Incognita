/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P005, `thm:deviation`(i): anytime upper deviation of the empirical `𝒦` at the mean

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Theorem `thm:deviation`(i)] Let `κ > 1`, `P ∈ 𝓗_κ`, let `X_1, X_2, …` be independent
with law `P`, and `P̂_n = (1/n) ∑_{i ≤ n} δ_{X_i}`. For every `x ≥ 0`,
`ℙ(∃ n ≥ 1 : n 𝒦(P̂_n, m(P)) ≥ x + 1 + 2 log (n + 1)) ≤ e^{-x}`, and consequently
`ℙ(n 𝒦(P̂_n, m(P)) ≥ x) ≤ e (n + 1)² e^{-x}` for every `n ≥ 1` and `x ∈ ℝ`.

Differences of form with the paper:
* `𝓗_κ` is `kurtosisLaws κ`, `m(P)` is `∫ y, id y ∂P`, `𝒦(P, μ)` is LMLExplore's
  `dInf (kurtosisLaws κ) P μ`, in `ℝ≥0∞`.
* The sample is `X : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, each `X n` of law `P` (`HasLaw`)
  and the family independent (`iIndepFun`); the paper's `X_1, …, X_n` are `X 0, …, X (n - 1)`, and
  `P̂_n` is `(n : ℝ≥0∞)⁻¹ • ∑_{l < n} δ_{X l ω}` (decision 13 of `blueprint.md`).
* `n 𝒦` is the product in `ℝ≥0∞` (`n · ∞ = ∞` for `n ≥ 1`); `n 𝒦 ≥ b` is `ofReal b ≤ n 𝒦`,
  the same event for `b ≥ 0` and the whole space for `b < 0`, as in the paper. Probabilities are
  the measure `ℙ` of the events, in `ℝ≥0∞`, and the bounds enter through `ENNReal.ofReal`. -/
theorem Incognita.Statements.P005.kinf_upper_deviation {κ : ℝ} (hκ : 1 < κ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.kurtosisLaws κ)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ) :
    (∀ x : ℝ, 0 ≤ x →
      ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧
        ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1)) ≤
          (n : ENNReal) * LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
            (∫ y, id y ∂P)} ≤
        ENNReal.ofReal (Real.exp (-x))) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
        ℙ {ω | ENNReal.ofReal x ≤
          (n : ENNReal) * LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
            (∫ y, id y ∂P)} ≤
          ENNReal.ofReal (Real.exp 1 * ((n : ℝ) + 1) ^ 2 * Real.exp (-x)) := by
  sorry
