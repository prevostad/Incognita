/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-! # P001, `lem:u-var`: the variance estimates of Screen-Core

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:u-var`] Let `N ≥ 1`, `ν ∈ 𝒞(a, b, σ̄, σ_p)` with variance `σ²`,
`X_1, …, X_N` i.i.d. of law `ν`, `X̄` their mean, `σ̂² := (1/N) ∑_i (X_i - X̄)²`, and `η ∈ (0, 1]`.
Then `P(|σ̂² - σ²| > η σ̄²) ≤ p_var(N, η) := 64 σ_p⁴ / (N η² σ̄⁴) + 2 / (N η)`.

Differences of form with the paper:

* `𝒞(a, b, σ̄, σ_p)` is `subGaussClass a b σbar σp` (Definition `def:class`), with its conventions
  `a < b` and `0 < σ̄ ≤ σ_p` as hypotheses.
* The sample is `X : Fin N → Ω → ℝ` on a probability space `(Ω, P)` (0-based), "i.i.d. of law `ν`"
  is `iIndepFun X P` with `HasLaw (X i) ν P` for every `i`; `σ²` is the variance `variance id ν`
  of `ν` (finite: at most `σ̄²` on the class).
* The probability is in `[0, ∞]`, the bound its `ENNReal.ofReal`. -/
theorem Incognita.Statements.P001.variance_estimate
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (a b σbar σp : ℝ) (hab : a < b) (hσbar : 0 < σbar)
    (hσp : σbar ≤ σp) (ν : MeasureTheory.Measure ℝ)
    (hν : ν ∈ Incognita.StochasticBandits.subGaussClass a b σbar σp)
    (N : ℕ) (hN : 1 ≤ N) (X : Fin N → Ω → ℝ) (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) ν P) (η : ℝ) (hη : η ∈ Set.Ioc 0 1) :
    P {ω | η * σbar ^ 2 <
        |(1 / N : ℝ) * ∑ i, (X i ω - (1 / N : ℝ) * ∑ j, X j ω) ^ 2 -
          ProbabilityTheory.variance id ν|} ≤
      ENNReal.ofReal (64 * σp ^ 4 / (N * η ^ 2 * σbar ^ 4) + 2 / (N * η)) := by
  sorry
