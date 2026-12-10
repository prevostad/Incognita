/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED

/-! # P004, `cor:pareto`(a): the regret of IMED on `(P_{q,ϖ}, δ_0)` for `1 < q < 2`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Corollary `cor:pareto`(a), the regret] Let `1 < q < 2` and
`0 < ϖ < (q - 1)/(2q - 1)`, and consider IMED, with any tie rule, on the instance
`(ν_1, ν_2) = (P_{q,ϖ}, δ_0)`, with `m = m(P_{q,ϖ})`. Then
`R_T ≥ m ϖ 2^q e^(-q) T^(2-q) / 64` for every large `T`.

Differences of form with the paper:
* The arm set `{1, 2}` is a type `α` with two distinct arms `a₁ ≠ a₂` and no other, with
  `[Finite α] [DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* The instance is a kernel `ν` with `ν a₁ = paretoLowerLaw q ϖ` (the law `P_{q,ϖ}`) and
  `ν a₂ = Measure.dirac 0`; `[IsMarkovKernel ν]` follows from these. `m` is
  `∫ x, id x ∂(ν a₁)`.
* IMED with any tie rule is `IsIMED alg`, run by `trajMeasure alg (Environment.bandit ν)`; `R_T`
  is the expectation of LML's `regret ν IT.action T` (rounds `0, …, T - 1`). Powers are real
  powers, `e^(-q)` is `Real.exp (-q)`.
* "For every large `T`" is `∀ᶠ T in atTop`, for each learner (the corollary does not say whether
  the threshold depends on the tie rule; Theorem `thm:counter`(i), `counter_power`, gives one that
  does not). The consequence "IMED is not consistent on `𝒮_{1+p}`" is `imed_not_isConsistent`. -/
theorem Incognita.Statements.P004.pareto_regret_power {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a₁ a₂ : α} (h12 : a₁ ≠ a₂)
    (hα : ∀ a, a = a₁ ∨ a = a₂) {q ϖ : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hϖ0 : 0 < ϖ)
    (hϖ1 : ϖ < (q - 1) / (2 * q - 1))
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (h1 : ν a₁ = Incognita.StochasticBandits.paretoLowerLaw q ϖ)
    (h2 : ν a₂ = MeasureTheory.Measure.dirac 0)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ∀ᶠ T : ℕ in Filter.atTop,
      (∫ x, id x ∂(ν a₁)) * ϖ * 2 ^ q * Real.exp (-q) * (T : ℝ) ^ (2 - q) / 64 ≤
        ∫ ω, Bandits.regret ν Learning.IT.action T ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  sorry
