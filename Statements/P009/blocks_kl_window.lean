/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:blocks-kl`(i): a maximal inequality on a window of counts

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:blocks-kl`(i)] Let `𝒜 = [a₁, a₂]` be compact, `λ ∈ 𝒜`, `X_1, X_2, …`
i.i.d. of law `P_λ`, `ℓ > 0`, `R(x; λ) = max_{t ∈ [a₁, λ]} [(t - λ) x - ψ(t) + ψ(λ)]` and
`x̄_n = S_n / n`. For `η > 0` and `N ≥ 1`,
`P_λ(∃ n ∈ [N, (1 + η) N) : n R(x̄_n; λ) > ℓ) ≤ e^{-ℓ/(1+η)}`.

Differences of form with the paper (conventions of `blueprint.md`, decision 1, and those of
`mills_identity` for the samples):
* `N` is a real number (the proof of (ii) uses `N = (1 + η)^i`) and `n` a natural number with
  `N ≤ n < (1 + η) N`; `R` is the indexed supremum over the subtype `[a₁, λ]`.
* The probability is the measure `ℙ` of the event, in `ℝ≥0∞`. -/
theorem Incognita.Statements.P009.blocks_kl_window (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {l : ℝ} (hl : l ∈ Set.Icc a₁ a₂) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {η : ℝ} (hη : 0 < η) {N : ℝ} (hN : 1 ≤ N) :
    ℙ {ω | ∃ n : ℕ, N ≤ n ∧ (n : ℝ) < (1 + η) * N ∧
        ℓ < n * ⨆ t : Set.Icc a₁ l, ((t - l) * ((∑ i ∈ Finset.range n, X i ω) / n) -
          ProbabilityTheory.cgf id 𝔪 t + ProbabilityTheory.cgf id 𝔪 l)} ≤
      ENNReal.ofReal (Real.exp (-(ℓ / (1 + η)))) := by
  sorry
