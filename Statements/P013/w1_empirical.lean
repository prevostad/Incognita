/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitRounding
public import Mathlib.Probability.Independence.Basic

/-! # P013, lem:w1-emp: empirical laws in the Wasserstein distance

[INC-P013, Lemma (lem:w1-emp)]. (a) For every arm `k` and all integers `M, s, n ≥ 1`, the empirical
law of the rounded observations `r_M(X_{k,i}, W_{k,i})`, `i ≤ s`, is within `1/M` in `W₁` of that of
the raw observations `X_{k,i}`, `i ≤ s`; the same for the `n` first source values `X'_{k,i}` and
their uniforms `W'_{k,i}`. (b) For every law `P` on `[0, 1]`, `n ≥ 1` and `ϱ ∈ (0, 1]`, the
empirical law `P̂_n` of `n` i.i.d. draws from `P` satisfies
`P(W₁(P̂_n, P) ≥ ϱ) ≤ (8/ϱ) e^{-n ϱ²/2}`, hence `∑_{n ≥ 1} P(W₁(P̂_n, P) ≥ ϱ) ≤ 16/ϱ³`.

Form: the empirical law of `x 0, …, x (n - 1)` is `n⁻¹ ∑_{i < n} δ_{x i}`, as in
`Incognita.Statements.P004.kinf_empirical_dual`. (a) is a statement on numbers `x i, w i ∈ [0, 1]`:
it holds at every outcome, for the observations and for the source values of every arm, so the two
claims of the paper are the same statement. In (b) the draws `X i` are random variables on a
probability space, independent, each with law `P`. The sum over `n ≥ 1` is a sum in `[0, ∞]` over
`n ∈ ℕ` of the terms at `n + 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:w1-emp`(a); Lemma `lem:w1-emp`(b)] Rounding a sample moves its empirical
law by at most `1/M` in `W₁`, and the empirical law of an i.i.d. sample concentrates around its law
in `W₁`. -/
theorem w1_empirical :
    (∀ (x w : ℕ → ℝ), (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ M n : ℕ, 1 ≤ M → 1 ≤ n →
        unitIpm unitW1Class
          ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (roundPoint M (x i) (w i)))
          ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (x i)) ≤ 1 / (M : ℝ)) ∧
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
      {P : ProbabilityMeasure ℝ}, P ∈ unitIntervalLaws →
      ∀ {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → (∀ i, μ.map (X i) = P) → iIndepFun X μ →
      ∀ ϱ ∈ Set.Ioc (0 : ℝ) 1,
        (∀ n : ℕ, 1 ≤ n →
          μ {ω | ϱ ≤ unitIpm unitW1Class
              ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X i ω)) P} ≤
            ENNReal.ofReal (8 / ϱ * Real.exp (-(n * ϱ ^ 2 / 2)))) ∧
        ∑' n : ℕ, μ {ω | ϱ ≤ unitIpm unitW1Class
            (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (X i ω)) P} ≤
          ENNReal.ofReal (16 / ϱ ^ 3) := by
  sorry

end Incognita.Statements.P013
