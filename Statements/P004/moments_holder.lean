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

/-! # P004, `lem:moments`(b): an exponent `γ > 1` with `φ(γ) ≤ 1`, and the Hölder bound

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:moments`(b)] Let `P ∈ 𝒮` and `μ < m(P)`; let `P̂_s` be the empirical law
of `X_1, …, X_s`, i.i.d. of law `P`, and `φ(γ) = E_P[((1 - X)/(1 - μ))^γ] ∈ [0, ∞]`. If
`E_P |X|^{γ₀} < ∞` for some `γ₀ > 1`, there is `γ ∈ (1, γ₀]` with `φ(γ) ≤ 1`. For such `γ`, every
`s ≥ 1` and every event `E`,
`E[s exp(s 𝒦_inf(P̂_s, μ)) 1_E] ≤ e s (2s + 1)^{1/γ} ℙ(E)^{1 - 1/γ}`.

Differences of form with the paper:
* `P`, `μ`, the i.i.d. sequence `X`, `P̂_s`, `φ` and `exp(s 𝒦_inf)` are as in `moments_exp_kinf`
  ([INC-P004, Lemma `lem:moments`(a)]): `X : ℕ → Ω → ℝ` with `HasLaw` and `iIndepFun`, indexed
  from `0`; `φ(γ)` the lower integral of `ENNReal.ofReal ((1 - x)/(1 - μ)) ^ γ`; `EReal.exp` of
  the product in `EReal`.
* `E_P |X|^{γ₀} < ∞` is `Integrable (fun x ↦ |x| ^ γ₀) P`, as in `semiBoundedMomentLaws`.
* "For such `γ`" is every `γ ∈ (1, γ₀]` with `φ(γ) ≤ 1`. An event is a measurable set `E`; the
  expectation is the lower integral over `E` in `ℝ≥0∞`, `ℙ(E)^{1 - 1/γ}` is computed in `ℝ≥0∞`,
  and `e s (2s + 1)^{1/γ}` enters through `ENNReal.ofReal`. -/
theorem Incognita.Statements.P004.moments_holder {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws)
    {μ : ℝ} (hμ : μ < ∫ x, id x ∂P)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ)
    {γ₀ : ℝ} (hγ₀ : 1 < γ₀) (hmom : MeasureTheory.Integrable (fun x ↦ |x| ^ γ₀) P) :
    (∃ γ : ℝ, 1 < γ ∧ γ ≤ γ₀ ∧ ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P ≤ 1) ∧
    ∀ γ : ℝ, 1 < γ → γ ≤ γ₀ → ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P ≤ 1 →
      ∀ s : ℕ, 1 ≤ s → ∀ E : Set Ω, MeasurableSet E →
        ∫⁻ ω in E, (s : ENNReal) * EReal.exp (((s : ℝ) : EReal) *
            ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
              ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (X l ω)) μ :
                ENNReal) : EReal)) ∂ℙ ≤
          ENNReal.ofReal (Real.exp 1 * s * (2 * s + 1) ^ (1 / γ)) * ℙ E ^ (1 - 1 / γ) := by
  sorry
