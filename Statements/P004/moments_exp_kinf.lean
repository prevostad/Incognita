/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P004, `lem:moments`(a): exponential moments of the empirical divergence

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:moments`(a)] Let `P ∈ 𝒮` and `μ < m(P)`; let `P̂_s` be the empirical law
of `X_1, …, X_s`, i.i.d. of law `P`, and `φ(γ) = E_P[((1 - X)/(1 - μ))^γ] ∈ [0, ∞]` for `γ ≥ 1`.
For every `s ≥ 1` and `γ ≥ 1`, `E exp(γ s 𝒦_inf(P̂_s, μ)) ≤ e^γ (2s + 1) max {1, φ(γ)}^s`. In
particular `E exp(s 𝒦_inf(P̂_s, μ)) ≤ e (2s + 1)`.

Differences of form with the paper:
* `𝒮` is `semiBoundedLaws`, `m(P)` is `∫ x, id x ∂P`, and `𝒦_inf` is LMLExplore's
  `dInf semiBoundedLaws`, in `ℝ≥0∞`.
* The i.i.d. sequence is `X : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, each `X n` of law `P`
  (`HasLaw`) and the family independent (`iIndepFun`); the paper's `X_1, …, X_s` are
  `X 0, …, X (s - 1)`, and `P̂_s` is `(s : ℝ≥0∞)⁻¹ • ∑_{l < s} Measure.dirac (X l ω)`.
* `exp(γ s 𝒦_inf)` is Mathlib's `EReal.exp` of the product computed in `EReal`, so that
  `exp(+∞) = +∞`; the expectations are lower integrals in `ℝ≥0∞`.
* `φ(γ)` is the lower integral of `ENNReal.ofReal ((1 - x)/(1 - μ)) ^ γ` (equal to the paper's,
  the base being nonnegative `P`-almost surely), and `max {1, φ(γ)}^s` is computed in `ℝ≥0∞`;
  `e^γ (2s + 1)` enters through `ENNReal.ofReal`. -/
theorem Incognita.Statements.P004.moments_exp_kinf {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws)
    {μ : ℝ} (hμ : μ < ∫ x, id x ∂P)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ) :
    ∀ s : ℕ, 1 ≤ s →
      (∀ γ : ℝ, 1 ≤ γ →
        ∫⁻ ω, EReal.exp (((γ * s : ℝ) : EReal) *
            ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
              ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (X l ω)) μ :
                ENNReal) : EReal)) ∂ℙ ≤
          ENNReal.ofReal (Real.exp γ * (2 * s + 1)) *
            max 1 (∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P) ^ s) ∧
      ∫⁻ ω, EReal.exp (((s : ℝ) : EReal) *
          ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
            ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (X l ω)) μ :
              ENNReal) : EReal)) ∂ℙ ≤
        ENNReal.ofReal (Real.exp 1 * (2 * s + 1)) := by
  sorry
