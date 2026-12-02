/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P000, `lem:hoeffding`: Hoeffding's inequality

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:hoeffding`(a), (b)] Let `Z_1, Z_2, …` be i.i.d. in `[0, 1]` with mean
`μ_Z` and `S_n = Z_1 + ⋯ + Z_n`. (a) For `n ≥ 1` and `y ≥ 0`, `P(S_n ≥ n μ_Z + y)` and
`P(S_n ≤ n μ_Z - y)` are at most `e^(-2y²/n)`. (b) For `ρ > 0` and `u > 0`,
`P(∃ n ≥ u, |S_n / n - μ_Z| > ρ) ≤ 2 e^(-2ρ²u) / (1 - e^(-2ρ²))` (`n` ranges over the integers).

Differences of form with the paper:
* The variables are `Z : ℕ → Ω → ℝ` on a probability space `(Ω, P)`, indexed from `0`:
  `Z_1, …, Z_n` are `Z 0, …, Z (n - 1)` and `S_n = ∑ i ∈ Finset.range n, Z i ω`. "I.i.d. in
  `[0, 1]`" is `iIndepFun Z P` and `HasLaw (Z i) ν P` for every `i`, with one law
  `ν ∈ Incognita.BatchedBandits.unitLaws` (a probability measure on `ℝ` giving full mass to
  `[0, 1]`); `μ_Z = ∫ x, x ∂ν`.
* Probabilities are `P {ω | …} : ℝ≥0∞` and the bounds are `ENNReal.ofReal` of the paper's. -/
theorem Incognita.Statements.P000.hoeffding {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ν : MeasureTheory.Measure ℝ} (hν : ν ∈ Incognita.BatchedBandits.unitLaws)
    {Z : ℕ → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Z P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (Z i) ν P) :
    (∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, 0 ≤ y →
        P {ω | n * (∫ x, x ∂ν) + y ≤ ∑ i ∈ Finset.range n, Z i ω} ≤
          ENNReal.ofReal (Real.exp (-(2 * y ^ 2 / n))) ∧
        P {ω | ∑ i ∈ Finset.range n, Z i ω ≤ n * (∫ x, x ∂ν) - y} ≤
          ENNReal.ofReal (Real.exp (-(2 * y ^ 2 / n)))) ∧
      ∀ ρ u : ℝ, 0 < ρ → 0 < u →
        P {ω | ∃ n : ℕ, u ≤ n ∧
            ρ < |(∑ i ∈ Finset.range n, Z i ω) / n - ∫ x, x ∂ν|} ≤
          ENNReal.ofReal (2 * Real.exp (-(2 * ρ ^ 2 * u)) / (1 - Real.exp (-(2 * ρ ^ 2)))) := by
  sorry
