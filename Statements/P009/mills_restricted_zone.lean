/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:mills`(d): a failure in the restricted zone

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:mills`(d)] In the setting of `lem:mills` (`𝒜 = [a₁, a₂]` compact,
`a₁ < w < θ ≤ a₂`, `ℓ > 0`, `n ≥ 1`, `λ*`, `z` as in `lem:glr-index`(iii), `γ = θ - λ*`,
`D_n = n I(w, θ) + n (θ - w) (ψ'(w) - z)`), in the restricted zone (`I(a₁, w) ≤ ℓ/n`), with
`d = w - a₁`: `D_n ≥ (θ - w) ℓ / d` and `γ = (θ - w) + d`.

Differences of form with the paper: those of `mills_identity`; "the restricted zone" is the
hypothesis `I(a₁, w) ≤ ℓ/n` (`lem:glr-index`(iii)). The samples play no role in this part. -/
theorem Incognita.Statements.P009.mills_restricted_zone (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {w θ ℓ : ℝ} (hw : a₁ < w) (hwθ : w < θ) (hθ : θ ≤ a₂) (hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : lam ∈ Set.Ico a₁ w)
    (hmax : ∀ t ∈ Set.Ico a₁ w,
      (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 t - ℓ / n) / (w - t) ≤
        (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 lam - ℓ / n) / (w - lam))
    (hzone : (InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal ≤ ℓ / n) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let z := (ψ w - ψ lam - ℓ / n) / (w - lam)
    let D := n * (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal +
      n * (θ - w) * (deriv ψ w - z)
    (θ - w) * ℓ / (w - a₁) ≤ D ∧ θ - lam = (θ - w) + (w - a₁) := by
  sorry
