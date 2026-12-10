/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED

/-! # P004, `thm:counter`(ii): with a lower tail of order `y^(-2)`, IMED misses the lower-bound
constant

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Theorem `thm:counter`(ii)] Let the arms be `{1, 2}`, `ν_2 = δ_0` and `ν_1 = P ∈ 𝒮`
with `m(P) ∈ (0, 1)`; for `X ∼ P` let `Y = -X`. If there are `0 < κ ≤ κ'` and `y₀ > 0` with
`κ y^(-2) ≤ P(Y ≥ y) ≤ κ' y^(-2)` for every `y ≥ y₀`, then `𝒦_inf(δ_0, m(P)) = log (1/(1 - m(P)))`
and IMED, with any tie rule, satisfies
`liminf_{T → ∞} E N_2(T) / log T ≥ 1 / log (1/(1 - m(P))) + κ / (4e)`.

Differences of form with the paper:
* The arm set `{1, 2}` is a type `α` with two distinct arms `a₁ ≠ a₂` and no other, with
  `[Finite α] [DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`; `a₁` is
  the paper's arm `1`, `a₂` its arm `2`.
* The instance is a kernel `ν : Kernel α ℝ` with `ν a₁ ∈ semiBoundedLaws` and
  `ν a₂ = Measure.dirac 0`; `[IsMarkovKernel ν]` follows from these. `m(P)` is
  `∫ x, id x ∂(ν a₁)`; `P(Y ≥ y)` is `(ν a₁).real (Set.Iic (-y))`; `y^(-2)` is the real power.
* `𝒦_inf(δ_0, μ)` is `dInf semiBoundedLaws (Measure.dirac 0) μ` in `ℝ≥0∞`; the identity of the
  "where" clause is written `= ENNReal.ofReal (log (1/(1 - m(P))))`, a nonnegative real.
* IMED with any tie rule is `IsIMED alg`, run by `trajMeasure alg (Environment.bandit ν)`;
  `N_2(T)` is `pullCount IT.action a₂ T` (rounds `0, …, T - 1`). `e` is `Real.exp 1`.
* The `liminf` is written in eventual form (the roadmap's convention): for every real `c` below
  the constant, eventually `c log T ≤ E N_2(T)`. -/
theorem Incognita.Statements.P004.counter_square {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a₁ a₂ : α} (h12 : a₁ ≠ a₂)
    (hα : ∀ a, a = a₁ ∨ a = a₂)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (h1 : ν a₁ ∈ Incognita.StochasticBandits.semiBoundedLaws)
    (hm0 : 0 < ∫ x, id x ∂(ν a₁)) (hm1 : ∫ x, id x ∂(ν a₁) < 1)
    (h2 : ν a₂ = MeasureTheory.Measure.dirac 0)
    {κ κ' y₀ : ℝ} (hκ : 0 < κ) (hκκ' : κ ≤ κ') (hy₀ : 0 < y₀)
    (htail : ∀ y, y₀ ≤ y → κ * y ^ (-2 : ℝ) ≤ (ν a₁).real (Set.Iic (-y)) ∧
      (ν a₁).real (Set.Iic (-y)) ≤ κ' * y ^ (-2 : ℝ)) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
        (MeasureTheory.Measure.dirac 0) (∫ x, id x ∂(ν a₁)) =
      ENNReal.ofReal (Real.log (1 / (1 - ∫ x, id x ∂(ν a₁)))) ∧
    ∀ alg : Learning.Algorithm Unit α ℝ, Incognita.StochasticBandits.IsIMED alg →
      ∀ c : ℝ, c < 1 / Real.log (1 / (1 - ∫ x, id x ∂(ν a₁))) + κ / (4 * Real.exp 1) →
        ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
          ∫ ω, (Learning.pullCount Learning.IT.action a₂ T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  sorry
