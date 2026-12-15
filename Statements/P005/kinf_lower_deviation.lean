/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P005, `thm:deviation`(ii): lower deviation of the empirical `𝒦`

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Theorem `thm:deviation`(ii)] Let `κ > 1` and `P ∈ 𝓗_κ`. For every `μ ∈ ℝ` and every
`ε > 0` there are `δ > 0`, `J ∈ ℕ` and `η > 0`, depending only on `P`, `μ`, `ε` and `κ`, such
that, for `X_1, X_2, …` independent with law `P` and `P̂_n = (1/n) ∑_{i ≤ n} δ_{X_i}`, for every
`n ≥ 1`, `ℙ(𝒦(P̂_n, μ - δ) ≤ 𝒦(P, μ) - ε) ≤ 2 J e^{-2 n η²}`.

Differences of form with the paper:
* `𝓗_κ` is `kurtosisLaws κ`, `𝒦(P, μ)` is LMLExplore's `dInf (kurtosisLaws κ) P μ`, in `ℝ≥0∞`.
* "Depending only on `P`, `μ`, `ε`, `κ`": `δ`, `J`, `η` are chosen before the probability space
  and the sample, which are universally quantified after them: a type `Ω : Type u` (the statement
  is universe-polymorphic in `u`), a probability measure `ℙ` on it and `X : ℕ → Ω → ℝ`, each
  `X n` of law `P` (`HasLaw`), the family independent (`iIndepFun`). The paper's
  `X_1, …, X_n` are `X 0, …, X (n - 1)`, and `P̂_n` is `(n : ℝ≥0∞)⁻¹ • ∑_{l < n} δ_{X l ω}`.
* The event `𝒦(P̂_n, μ - δ) ≤ 𝒦(P, μ) - ε` is `𝒦(P̂_n, μ - δ) + ofReal ε ≤ 𝒦(P, μ)` in `ℝ≥0∞`
  (decision 2 of `blueprint.md`; `𝒦(P, μ) ≤ 𝒦_∞(κ)` is finite, and the event is empty when
  `𝒦(P, μ) < ε`, as in the paper). Its probability is the measure `ℙ` of the event, in `ℝ≥0∞`, and
  the bound enters through `ENNReal.ofReal`. -/
theorem Incognita.Statements.P005.kinf_lower_deviation.{u} {κ : ℝ} (hκ : 1 < κ)
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.kurtosisLaws κ)
    (μ ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure ℙ] (X : ℕ → Ω → ℝ),
        (∀ n, ProbabilityTheory.HasLaw (X n) P ℙ) → ProbabilityTheory.iIndepFun X ℙ →
        ∀ n : ℕ, 1 ≤ n →
          ℙ {ω | LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
              ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
              (μ - δ) + ENNReal.ofReal ε ≤
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ} ≤
          ENNReal.ofReal (2 * J * Real.exp (-(2 * n * η ^ 2))) := by
  sorry
