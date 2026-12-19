/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:sum-failures`: the sum of the failure probabilities of the restricted index

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:sum-failures`] Let `𝒜 = [a₁, a₂]` be compact and
`A_F = C_J [v₊^{5/2} / (2 √2 v₋²) + 4 √2 v₊ / (e² √v₋)]`, with `v₋ = min_𝒜 ψ''`,
`v₊ = max_𝒜 ψ''` and `C_J` the constant of `lem:mills`(b). For all `a₁ ≤ w < θ ≤ a₂` and `ℓ > 0`,
with `X_1, X_2, …` i.i.d. of law `P_θ`, `I(w, θ) ∑_{n ≥ 1} P_θ(U^ℓ_n < w) ≤ A_F e^{-ℓ} ℓ^{-3/2}`.

Differences of form with the paper (conventions of `blueprint.md`, decision 1, and those of
`mills_identity` and `mills_bound` for the samples, `U^ℓ_n` and the constants):
* The sum over `n ≥ 1` is the sum over `n + 1`, `n ∈ ℕ`, of the probabilities `ℙ` of the events
  (in `ℝ≥0∞`, so that the series needs no summability), multiplied by `ENNReal.ofReal I(w, θ)`, and
  compared with `ENNReal.ofReal (A_F e^{-ℓ} ℓ^{-3/2})`; `ℓ^{-3/2}` is a real power. -/
theorem Incognita.Statements.P009.sum_failures (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {w θ ℓ : ℝ} (hw : a₁ ≤ w) (hwθ : w < θ) (hθ : θ ≤ a₂) (hℓ : 0 < ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id θ) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let ρbar := sSup ((fun t ↦ ∫ x, |x - deriv ψ t| ^ 3 ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂)
    let CJ := Real.exp 1 / (Real.exp 1 - 1) *
      (1 / √(2 * Real.pi * vmin) + 2 * 0.4748 * ρbar * (a₂ - a₁) / vmin ^ (3 / 2 : ℝ))
    let AF := CJ * (vmax ^ (5 / 2 : ℝ) / (2 * √2 * vmin ^ 2) +
      4 * √2 * vmax / (Real.exp 1 ^ 2 * √vmin))
    ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal *
        ∑' n : ℕ, ℙ {ω | Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ (n + 1)
          ((∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℕ)) < w} ≤
      ENNReal.ofReal (AF * Real.exp (-ℓ) * ℓ ^ (-(3 / 2) : ℝ)) := by
  sorry
