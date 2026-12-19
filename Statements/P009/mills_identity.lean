/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:mills`(a): the exact failure probability of the restricted index

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:mills`(a)] Let `𝒜 = [a₁, a₂]` be compact, `a₁ < w < θ ≤ a₂`, `ℓ > 0`,
`n ≥ 1`, `X_1, X_2, …` i.i.d. of law `P_θ`, `S_n = X_1 + ⋯ + X_n`, and `λ*`, `z` as in
`lem:glr-index`(iii) (`λ*` a maximiser of `s_n(t) = (ψ(w) - ψ(t) - ℓ/n) / (w - t)` on `[a₁, w)`,
`z = s_n(λ*)`). Let `γ = θ - λ*`, `D_n = n I(w, θ) + n (θ - w) (ψ'(w) - z) ≥ 0` and
`Q_n = E_{λ*}[e^{-γ (n z - S_n)} 1{S_n < n z}]`. Then `P_θ(U^ℓ_n < w) = e^{-ℓ} e^{-D_n} Q_n`, and on
`{S_n < n z}` the log-likelihood ratio of `λ*` against `θ` on the first `n` samples exceeds
`ℓ + D_n`.

Differences of form with the paper (conventions of `blueprint.md`, decision 1):
* `𝔪` is σ-finite, non-zero and not supported on a single point; `ψ = cgf id 𝔪`, `ψ'` is
  `deriv (cgf id 𝔪)`, `P_θ = 𝔪.expFamily id θ`; "`𝒜` is compact" is `a₁ < a₂` and `[a₁, a₂] ⊆ Θ`;
  `I(w, θ)` is Mathlib's `klDiv` of the two laws, in `ℝ` by `ENNReal.toReal`.
* The samples are `X : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, independent (`iIndepFun`) with
  the law `P_θ` (`HasLaw`); `X_i` is `X (i - 1)`, `S_n = ∑_{i < n} X i`, and `U^ℓ_n` is
  `glrIndex 𝔪 a₁ a₂ ℓ n (S_n / n)`. `P_θ(U^ℓ_n < w)` is `ℙ.real` of the event.
* `E_{λ*}` is the expectation over a second i.i.d. sequence `Y` of law `P_{λ*}` on `(Ω', ℙ')`:
  `Q_n` depends only on the law of the sample.
* The log-likelihood ratio `log (dP_{λ*}/dP_θ)|_{𝓕_n}` is written out,
  `(λ* - θ) S_n - n (ψ(λ*) - ψ(θ))` (the paper's (`eq:1a-lr`)). -/
theorem Incognita.Statements.P009.mills_identity (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {w θ ℓ : ℝ} (hw : a₁ < w) (hwθ : w < θ) (hθ : θ ≤ a₂) (hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : lam ∈ Set.Ico a₁ w)
    (hmax : ∀ t ∈ Set.Ico a₁ w,
      (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 t - ℓ / n) / (w - t) ≤
        (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 lam - ℓ / n) / (w - lam))
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id θ) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ)
    {Ω' : Type*} [MeasurableSpace Ω'] {ℙ' : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsProbabilityMeasure ℙ'] {Y : ℕ → Ω' → ℝ}
    (hY : ∀ i, ProbabilityTheory.HasLaw (Y i) (𝔪.expFamily id lam) ℙ')
    (hYind : ProbabilityTheory.iIndepFun Y ℙ') :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let z := (ψ w - ψ lam - ℓ / n) / (w - lam)
    let γ := θ - lam
    let D := n * (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal +
      n * (θ - w) * (deriv ψ w - z)
    let Q := ∫ ω', (if ∑ i ∈ Finset.range n, Y i ω' < n * z then
      Real.exp (-(γ * (n * z - ∑ i ∈ Finset.range n, Y i ω'))) else 0) ∂ℙ'
    0 ≤ D ∧
      ℙ.real {ω | Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n
          ((∑ i ∈ Finset.range n, X i ω) / n) < w} = Real.exp (-ℓ) * Real.exp (-D) * Q ∧
      ∀ ω, ∑ i ∈ Finset.range n, X i ω < n * z →
        ℓ + D < (lam - θ) * ∑ i ∈ Finset.range n, X i ω - n * (ψ lam - ψ θ) := by
  sorry
