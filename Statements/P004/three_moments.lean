/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P004, `lem:three-moments`: a summed bound needs three moments

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:three-moments`] Let `P ∈ 𝒮`, `μ < m(P)`, and let `X = (X_1, X_2, …)` be
i.i.d. of law `P` with `E[(X_1⁻)³] = ∞`. Then
`∑_{s ≥ 1} E w_s(X; μ) ≥ ∑_{s ≥ 1} s ℙ(X̄_s ≤ μ) = ∞`.

Differences of form with the paper:
* `𝒮` is `semiBoundedLaws`, `m(P)` is `∫ x, id x ∂P`, and `w_s` is `devWeight μ s` (Definition
  `def:dev`, in `ℝ≥0∞`).
* The i.i.d. sequence is `X : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, each `X n` of law `P`
  (`HasLaw`) and the family independent (`iIndepFun`); the paper's `X_1, X_2, …` are
  `X 0, X 1, …`, so `w_s(X; μ)` is `devWeight μ s (fun l ↦ X l ω)` and
  `X̄_s = (∑_{l < s} X l) / s`. The sums over `s ≥ 1` are sums over `s + 1`, `s : ℕ`, in `ℝ≥0∞`.
* `E[(X_1⁻)³] = ∞` is about the law `P` of `X_1`: the lower integral of
  `ENNReal.ofReal (max (-x) 0) ^ 3` against `P` is `∞`. `E w_s` is a lower integral, and
  `ℙ(X̄_s ≤ μ)` the measure `ℙ` of the event, in `ℝ≥0∞`. -/
theorem Incognita.Statements.P004.three_moments {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws)
    {μ : ℝ} (hμ : μ < ∫ x, id x ∂P)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ)
    (h3 : ∫⁻ x, ENNReal.ofReal (max (-x) 0) ^ 3 ∂P = ⊤) :
    ∑' s : ℕ, ((s + 1 : ℕ) : ENNReal) *
        ℙ {ω | (∑ l ∈ Finset.range (s + 1), X l ω) / ((s + 1 : ℕ) : ℝ) ≤ μ} ≤
      ∑' s : ℕ, ∫⁻ ω, Incognita.StochasticBandits.devWeight μ (s + 1) (fun l ↦ X l ω) ∂ℙ ∧
    ∑' s : ℕ, ((s + 1 : ℕ) : ENNReal) *
        ℙ {ω | (∑ l ∈ Finset.range (s + 1), X l ω) / ((s + 1 : ℕ) : ℝ) ≤ μ} = ⊤ := by
  sorry
