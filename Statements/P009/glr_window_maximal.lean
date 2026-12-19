/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:maximal`: the windowed maximal inequality

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:maximal`] Let `w₋ ≤ λ ≤ w₊` be points of `Θ`, `X_1, X_2, …` i.i.d. of
law `P_λ`, `S_n = X_1 + ⋯ + X_n`, `x̄_n = S_n / n`, and
`𝒢_n(λ) = max_{λ' ∈ [w₋, w₊]} n Λ_{x̄_n}(λ'; λ)`, with `Λ_x(λ'; λ) = (λ' - λ) x - ψ(λ') + ψ(λ)`
(`eq:1a-f`), the generalized likelihood ratio restricted to the window `[w₋, w₊]`. For `N ≥ 1` and
`y > 0`, `P_λ(∃ n ∈ [N, 2N) : 𝒢_n(λ) ≥ y) ≤ 2 e^{-y/2}`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1, 17 and 22):
* The samples are `X : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, independent (`iIndepFun`) of
  law `P_λ = 𝔪.expFamily id λ`; `S_n = ∑_{i < n} X i`. The randomization `U` of the paper's
  setting does not enter the event, which depends on the samples only.
* `λ`, `w₋` and `w₊` are written `l`, `wm` and `wp`; `𝒢_n` is the indexed supremum over the
  subtype `[w₋, w₊]` of `n Λ_{x̄_n}(t; λ)` (the paper's maximum, attained: `ψ` is continuous on
  `Θ`); the paper's second expression of `𝒢_n`, a log-likelihood ratio by (`eq:1a-lr`), is the
  same function.
* The probability is the measure `ℙ` of the event, in `ℝ≥0∞`, compared with `ENNReal.ofReal`. -/
theorem Incognita.Statements.P009.glr_window_maximal (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {wm wp l : ℝ} (hwm : wm ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    (hwp : wp ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪)) (hlm : wm ≤ l)
    (hlp : l ≤ wp)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 0 < y) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let G : ℕ → Ω → ℝ := fun n ω ↦ ⨆ t : Set.Icc wm wp,
      n * ((t - l) * ((∑ i ∈ Finset.range n, X i ω) / n) - ψ t + ψ l)
    ℙ {ω | ∃ n : ℕ, N ≤ n ∧ n < 2 * N ∧ y ≤ G n ω} ≤
      ENNReal.ofReal (2 * Real.exp (-(y / 2))) := by
  sorry
