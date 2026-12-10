/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P004, `lem:pa-assumptions`(a): upper deviations at the mean, uniformly in time

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:pa-assumptions`(a)] Let `P ∈ ℳ_1`, let `X_1, X_2, …` be i.i.d. of law `P`,
and `P̂_n = P̂[X_{1:n}]`. For every `x ∈ ℝ`,
`ℙ(∃ n ≥ 1 : n 𝒦_inf(P̂_n, m(P)) - log (n + 1) ≥ x) ≤ e^{-x}`.

Differences of form with the paper:
* `ℳ_1 = 𝒮_1 \ {δ_1}` is `semiBoundedMomentLaws 1 \ {Measure.dirac 1}` (Definition `def:model`).
* The i.i.d. sequence is `X : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, each `X n` of law `P`
  (`HasLaw`) and the family independent (`iIndepFun`); the paper's `X_1, …, X_n` are
  `X 0, …, X (n - 1)`, and `P̂_n` is `(n : ℝ≥0∞)⁻¹ • ∑_{l < n} Measure.dirac (X l ω)`.
* `𝒦_inf` is LMLExplore's `dInf semiBoundedLaws` in `ℝ≥0∞`, and `m(P)` is `∫ x, id x ∂P`. The
  quantity `n 𝒦_inf(P̂_n, m(P)) - log (n + 1)` is computed in `EReal` (`n · ∞ = ∞` for `n ≥ 1`).
  The probability is the measure `ℙ` of the event, in `ℝ≥0∞`, and `e^{-x}` is
  `ENNReal.ofReal (exp (-x))`. -/
theorem Incognita.Statements.P004.kinf_time_uniform {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 1 \
      {MeasureTheory.Measure.dirac 1})
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ) (x : ℝ) :
    ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ (x : EReal) ≤
        ((n : ℝ) : EReal) * ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
          ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
          (∫ y, id y ∂P) : ENNReal) : EReal) - ((Real.log (n + 1) : ℝ) : EReal)} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  sorry
