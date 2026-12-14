/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED

/-! # P004, `lem:explore`: a point mass is explored logarithmically often

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:explore`] In the setting of Theorem `thm:counter` (the arms `{1, 2}`,
`ν_2 = δ_0`, `ν_1 = P ∈ 𝒮`, IMED with any tie rule), with any `P ∈ 𝒮` such that
`m(P) ∈ (0, 1)` and no assumption on its tail, almost surely
`liminf_{T → ∞} N_2(T) / log T ≥ 1 / log (1 / (1 - m(P)))`.

Differences of form with the paper:
* The arms, the instance and the learner are as in `counter_power` ([INC-P004, Theorem
  `thm:counter`(i)]): a type `α` with two distinct arms `a₁ ≠ a₂` and no other, `a₁` the paper's
  arm `1`; `ν a₁ ∈ semiBoundedLaws`, `ν a₂ = Measure.dirac 0`, `[IsMarkovKernel ν]`; `m(P)` is
  `∫ x, id x ∂(ν a₁)`; every LML learner `alg` with `IsIMED alg`, run by
  `trajMeasure alg (Environment.bandit ν)`, and `N_2(T)` is `pullCount IT.action a₂ T`
  (rounds `0, …, T - 1`).
* The `liminf` is in eventual form, inside the almost sure event: for almost every trajectory,
  for every real `c < 1 / log (1 / (1 - m(P)))`, eventually `c log T ≤ N_2(T)` (the roadmap's
  convention; the `liminf` may be `+∞`). -/
theorem Incognita.Statements.P004.imed_explore {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a₁ a₂ : α} (h12 : a₁ ≠ a₂)
    (hα : ∀ a, a = a₁ ∨ a = a₂)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (h1 : ν a₁ ∈ Incognita.StochasticBandits.semiBoundedLaws)
    (hm0 : 0 < ∫ x, id x ∂(ν a₁)) (hm1 : ∫ x, id x ∂(ν a₁) < 1)
    (h2 : ν a₂ = MeasureTheory.Measure.dirac 0)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ∀ᵐ ω ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)),
      ∀ c : ℝ, c < 1 / Real.log (1 / (1 - ∫ x, id x ∂(ν a₁))) →
        ∀ᶠ T : ℕ in Filter.atTop,
          c * Real.log T ≤ (Learning.pullCount Learning.IT.action a₂ T ω : ℝ) := by
  sorry
