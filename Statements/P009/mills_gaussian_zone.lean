/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:mills`(c): a failure in the Gaussian zone

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:mills`(c)] In the setting of `lem:mills` (`𝒜 = [a₁, a₂]` compact,
`a₁ < w < θ ≤ a₂`, `ℓ > 0`, `n ≥ 1`, `λ*`, `z` as in `lem:glr-index`(iii), `γ = θ - λ*`,
`D_n = n I(w, θ) + n (θ - w) (ψ'(w) - z)`, `Q_n = E_{λ*}[e^{-γ (n z - S_n)} 1{S_n < n z}]`, `C_J` as
in (b)), in the Gaussian zone (`I(a₁, w) > ℓ/n`): `Q_n ≤ C_J √(v₊ / (2ℓ))` and
`D_n ≥ n I(w, θ) + (θ - w) v₋ √(2 ℓ n / v₊)`, where `v₋ = min_𝒜 ψ''` and `v₊ = max_𝒜 ψ''`.

Differences of form with the paper: those of `mills_identity` and `mills_bound` (`v₊` is the
`sSup` of the image of `[a₁, a₂]` by `ψ'' = iteratedDeriv 2 (cgf id 𝔪)`); "the Gaussian zone" is
the hypothesis `ℓ/n < I(a₁, w)` (`lem:glr-index`(iii)). -/
theorem Incognita.Statements.P009.mills_gaussian_zone (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {w θ ℓ : ℝ} (hw : a₁ < w) (hwθ : w < θ) (hθ : θ ≤ a₂) (hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : lam ∈ Set.Ico a₁ w)
    (hmax : ∀ t ∈ Set.Ico a₁ w,
      (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 t - ℓ / n) / (w - t) ≤
        (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 lam - ℓ / n) / (w - lam))
    (hzone : ℓ / n < (InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal)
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
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let ρbar := sSup ((fun t ↦ ∫ x, |x - deriv ψ t| ^ 3 ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂)
    let CJ := Real.exp 1 / (Real.exp 1 - 1) *
      (1 / √(2 * Real.pi * vmin) + 2 * 0.4748 * ρbar * (a₂ - a₁) / vmin ^ (3 / 2 : ℝ))
    Q ≤ CJ * √(vmax / (2 * ℓ)) ∧
      n * (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal +
        (θ - w) * vmin * √(2 * ℓ * n / vmax) ≤ D := by
  sorry
