/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED

/-! # P004, `thm:counter`(i): with a lower tail `κ y^(-q)`, `1 < q < 2`, IMED pulls a point mass
at least of order `T^(2-q)` times

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Theorem `thm:counter`(i)] Let the arms be `{1, 2}`, `ν_2 = δ_0` and `ν_1 = P ∈ 𝒮`
with `m(P) ∈ (0, 1)`; for `X ∼ P` let `Y = -X`. If there are `q ∈ (1, 2)`, `κ > 0` and `y₀ > 0`
with `P(Y ≥ y) ≥ κ y^(-q)` for every `y ≥ y₀`, then there is `T₀`, depending on `P`, such that
IMED, with any tie rule, satisfies `E N_2(T) ≥ κ 2^q / (64 e^q) T^(2-q)` for every `T ≥ T₀`.

Differences of form with the paper:
* The arm set `{1, 2}` is a type `α` with two distinct arms `a₁ ≠ a₂` and no other
  (`∀ a, a = a₁ ∨ a = a₂`), with `[Finite α] [DecidableEq α]` and
  `[MeasurableSpace α] [MeasurableSingletonClass α]`; `a₁` is the paper's arm `1`, `a₂` its arm
  `2`.
* The instance is a kernel `ν : Kernel α ℝ` with `ν a₁ ∈ semiBoundedLaws` (`P ∈ 𝒮`) and
  `ν a₂ = Measure.dirac 0`; `[IsMarkovKernel ν]` follows from these and is needed to form the run.
  `m(P)` is `∫ x, id x ∂(ν a₁)`.
* `P(Y ≥ y) = P(X ≤ -y)` is `(ν a₁).real (Set.Iic (-y))`; `y^(-q)`, `2^q` and `T^(2-q)` are real
  powers (`Real.rpow`), `e^q` is `Real.exp q`.
* "IMED with any tie rule" is every LML learner `alg` with `IsIMED alg` (Definition `def:imed`),
  run by `trajMeasure alg (Environment.bandit ν)`; `N_2(T)` is `pullCount IT.action a₂ T`
  (Definition `def:run`, rounds `0, …, T - 1`).
* "`T₀` depending on `P`" is read as: `T₀` does not depend on the tie rule (the proof gives a
  `T₀` depending on `κ`, `q`, `y₀` and the tail of `P`), so `∃ T₀` comes before the learner. -/
theorem Incognita.Statements.P004.counter_power {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a₁ a₂ : α} (h12 : a₁ ≠ a₂)
    (hα : ∀ a, a = a₁ ∨ a = a₂)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (h1 : ν a₁ ∈ Incognita.StochasticBandits.semiBoundedLaws)
    (hm0 : 0 < ∫ x, id x ∂(ν a₁)) (hm1 : ∫ x, id x ∂(ν a₁) < 1)
    (h2 : ν a₂ = MeasureTheory.Measure.dirac 0)
    {q κ y₀ : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hκ : 0 < κ) (hy₀ : 0 < y₀)
    (htail : ∀ y, y₀ ≤ y → κ * y ^ (-q) ≤ (ν a₁).real (Set.Iic (-y))) :
    ∃ T₀ : ℕ, ∀ alg : Learning.Algorithm Unit α ℝ, Incognita.StochasticBandits.IsIMED alg →
      ∀ T : ℕ, T₀ ≤ T →
        κ * 2 ^ q / (64 * Real.exp q) * (T : ℝ) ^ (2 - q) ≤
          ∫ ω, (Learning.pullCount Learning.IT.action a₂ T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  sorry
