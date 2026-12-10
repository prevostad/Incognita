/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P004, `lem:subopt`: deviations of a suboptimal arm need no moment

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:subopt`] Let `P ∈ 𝒮` with `m(P) < μ < 1`, `s ≥ 1`, and let `P̂_s` be the
empirical law of `X_1, …, X_s`, i.i.d. of law `P`. Then, for every `u ∈ ℝ`,
`ℙ(𝒦_inf(P̂_s, μ) ≤ u) ≤ e^{-s Λ̃(P, μ, u)}`. Moreover `Λ̃(P, μ, u) > 0` for every
`u < 𝒦_inf(P, μ)`.

Differences of form with the paper:
* The i.i.d. sequence is `X : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, each `X n` of law `P`
  (`HasLaw`) and the family independent (`iIndepFun`); the paper's `X_1, …, X_s` are
  `X 0, …, X (s - 1)`, and `P̂_s` is `(s : ℝ≥0∞)⁻¹ • ∑_{l < s} Measure.dirac (X l ω)`.
* `𝒮` is `semiBoundedLaws`, `m(P)` is `∫ x, id x ∂P`, `𝒦_inf` is LMLExplore's
  `dInf semiBoundedLaws` in `ℝ≥0∞`, and `Λ̃` is `chernoffRate` (Definition `def:rate`).
* The event `{𝒦_inf(P̂_s, μ) ≤ u}` compares a value of `[0, ∞]` with a real number: it is written in
  `EReal`, where both embed, so that it is empty for `u < 0`, as in the paper. Its probability is
  the measure `ℙ` of that set, in `ℝ≥0∞` (the outer measure if the set were not measurable), and
  the bound is `ENNReal.ofReal (exp (-(s Λ̃(P, μ, u))))`.
* `𝒦_inf(P, μ)` is finite under these hypotheses (`lem:optimizer`(a)) and enters the second claim
  through `ENNReal.toReal`. -/
theorem Incognita.Statements.P004.subopt_chernoff {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ)
    {μ : ℝ} (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) {s : ℕ} (hs : 1 ≤ s) :
    (∀ u : ℝ, ℙ {ω | ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
          ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (X l ω)) μ :
            ENNReal) : EReal) ≤ (u : EReal)} ≤
        ENNReal.ofReal (Real.exp (-(s * Incognita.StochasticBandits.chernoffRate P μ u)))) ∧
      ∀ u : ℝ,
        u < (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ).toReal →
          0 < Incognita.StochasticBandits.chernoffRate P μ u := by
  sorry
