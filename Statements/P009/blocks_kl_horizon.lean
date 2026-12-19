/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:blocks-kl`(ii): the optimal index falls below its parameter before `T`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:blocks-kl`(ii)] Let `𝒜 = [a₁, a₂]` be compact, `λ ∈ 𝒜`, `X_1, X_2, …`
i.i.d. of law `P_λ` and `ℓ > 0`. For `T ≥ 3`,
`P_λ(∃ n ≤ T : U^ℓ_n < λ) ≤ p̄_T = min {1, e ((ℓ + 1) log T + 1) e^{-ℓ}}`.

Differences of form with the paper (conventions of `blueprint.md`, decision 1, and those of
`mills_identity` for the samples and `U^ℓ_n = glrIndex 𝔪 a₁ a₂ ℓ n (S_n / n)`):
* The counts are `1 ≤ n ≤ T` (the index of `n` samples is defined for `n ≥ 1`).
* The probability is the measure `ℙ` of the event, in `ℝ≥0∞`. -/
theorem Incognita.Statements.P009.blocks_kl_horizon (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {l : ℝ} (hl : l ∈ Set.Icc a₁ a₂) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {T : ℕ} (hT : 3 ≤ T) :
    ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧
        Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n
          ((∑ i ∈ Finset.range n, X i ω) / n) < l} ≤
      ENNReal.ofReal (min 1 (Real.exp 1 * ((ℓ + 1) * Real.log T + 1) * Real.exp (-ℓ))) := by
  sorry
