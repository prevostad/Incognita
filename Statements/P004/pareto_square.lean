/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED

/-! # P004, `cor:pareto`(b): IMED misses the lower-bound constant on `(P_{2,ϖ}, δ_0)`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Corollary `cor:pareto`(b)] Let `q = 2` and `0 < ϖ < (q - 1)/(2q - 1) = 1/3`, and
consider IMED, with any tie rule, on the instance `(ν_1, ν_2) = (P_{2,ϖ}, δ_0)`, with
`m = m(P_{2,ϖ})`. Then `liminf_T R_T / log T ≥ m (1 / log (1/(1 - m)) + ϖ/(4e))`. Moreover, for
every `𝒞 ⊆ 𝒮` that contains `P_{2,ϖ}` and every law supported by `{0, 1}`,
`𝒦_inf(δ_0, m; 𝒞) = log (1/(1 - m))`, and IMED satisfies
`liminf_T E N_2(T) / log T ≥ 1 / 𝒦_inf(δ_0, m; 𝒞) + ϖ/(4e)`.

Differences of form with the paper:
* The arm set `{1, 2}` is a type `α` with two distinct arms `a₁ ≠ a₂` and no other, with
  `[Finite α] [DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* The instance is a kernel `ν` with `ν a₁ = paretoLowerLaw 2 ϖ` and `ν a₂ = Measure.dirac 0`;
  `[IsMarkovKernel ν]` follows from these. `m` is `∫ x, id x ∂(ν a₁)`; the range of `ϖ` is
  written `ϖ < 1/3`.
* IMED with any tie rule is `IsIMED alg`, run by `trajMeasure alg (Environment.bandit ν)`;
  `N_2(T)` is `pullCount IT.action a₂ T` and `R_T` the expectation of LML's
  `regret ν IT.action T` (rounds `0, …, T - 1`); `e` is `Real.exp 1`.
* "A law supported by `{0, 1}`" is a probability measure `Q` on `ℝ` with `Q {0, 1}ᶜ = 0`;
  `𝒞 ⊆ 𝒮` is `𝒞 ⊆ semiBoundedLaws`. `𝒦_inf(δ_0, m; 𝒞)` is `dInf 𝒞 (Measure.dirac 0) m` in
  `ℝ≥0∞`; its value is written `ENNReal.ofReal (log (1/(1 - m)))`, and in the `liminf` it enters
  through `ENNReal.toReal`, which is that value.
* The `liminf` are written in eventual form (the roadmap's convention): for every real `c` below
  the constant, eventually `c log T ≤ E R_T` (respectively `≤ E N_2(T)`).
* The last sentence of (b) (the comparison with the constant of Theorem `cite:GMS19-thm1`, a cited
  result) is the inequality on `E N_2(T)` once `𝒦_inf(δ_0, m; 𝒞)` is known; the example
  `𝒞 = ⋂_{r<2} 𝒮_r` is `pareto_example_class`. -/
theorem Incognita.Statements.P004.pareto_square {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a₁ a₂ : α} (h12 : a₁ ≠ a₂)
    (hα : ∀ a, a = a₁ ∨ a = a₂) {ϖ : ℝ} (hϖ0 : 0 < ϖ) (hϖ1 : ϖ < 1 / 3)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (h1 : ν a₁ = Incognita.StochasticBandits.paretoLowerLaw 2 ϖ)
    (h2 : ν a₂ = MeasureTheory.Measure.dirac 0)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    (∀ c : ℝ, c < (∫ x, id x ∂(ν a₁)) *
        (1 / Real.log (1 / (1 - ∫ x, id x ∂(ν a₁))) + ϖ / (4 * Real.exp 1)) →
      ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
        ∫ ω, Bandits.regret ν Learning.IT.action T ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) ∧
    ∀ C : Set (MeasureTheory.Measure ℝ), C ⊆ Incognita.StochasticBandits.semiBoundedLaws →
      Incognita.StochasticBandits.paretoLowerLaw 2 ϖ ∈ C →
      (∀ Q : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure Q →
        Q ({0, 1} : Set ℝ)ᶜ = 0 → Q ∈ C) →
      LMLExplore.Bandits.dInf C (MeasureTheory.Measure.dirac 0) (∫ x, id x ∂(ν a₁)) =
          ENNReal.ofReal (Real.log (1 / (1 - ∫ x, id x ∂(ν a₁)))) ∧
        ∀ c : ℝ, c < 1 / (LMLExplore.Bandits.dInf C (MeasureTheory.Measure.dirac 0)
            (∫ x, id x ∂(ν a₁))).toReal + ϖ / (4 * Real.exp 1) →
          ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
            ∫ ω, (Learning.pullCount Learning.IT.action a₂ T ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  sorry
