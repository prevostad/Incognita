/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:mills`(b): the Mills factor of a failure

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:mills`(b)] In the setting of `lem:mills` (`𝒜 = [a₁, a₂]` compact,
`a₁ < w < θ ≤ a₂`, `ℓ > 0`, `n ≥ 1`, `λ*`, `z` as in `lem:glr-index`(iii), `γ = θ - λ*`,
`Q_n = E_{λ*}[e^{-γ (n z - S_n)} 1{S_n < n z}]`), `Q_n ≤ min {1, C_J / (γ √n)}`, where
`C_J = e/(e - 1) (1/√(2π v₋) + 2 · 0.4748 ρ̄ |𝒜| / v₋^{3/2})`, `v₋ = min_𝒜 ψ''`,
`ρ̄ = max_{t ∈ 𝒜} E_t |X - ψ'(t)|³` and `|𝒜| = a₂ - a₁`.

Differences of form with the paper (conventions of `blueprint.md`, decision 1, and those of
`mills_identity`):
* `ψ''` is `iteratedDeriv 2 (cgf id 𝔪)` (the variance of `P_t`, LMLExplore's
  `variance_expFamily`); the minimum `v₋` and the maximum `ρ̄` over the compact `𝒜` are `sInf` and
  `sSup` of the images of `[a₁, a₂]` (attained: the functions are continuous on `Θ`);
  `E_t |X - ψ'(t)|³` is the integral of `|x - ψ'(t)|³` under `P_t = 𝔪.expFamily id t`.
* `E_{λ*}` is the expectation over an i.i.d. sequence `Y` of law `P_{λ*}` on `(Ω', ℙ')`, `S_n` its
  sum `∑_{i < n} Y i`. -/
theorem Incognita.Statements.P009.mills_bound (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {w θ ℓ : ℝ} (hw : a₁ < w) (hwθ : w < θ) (hθ : θ ≤ a₂) (hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : lam ∈ Set.Ico a₁ w)
    (hmax : ∀ t ∈ Set.Ico a₁ w,
      (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 t - ℓ / n) / (w - t) ≤
        (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 lam - ℓ / n) / (w - lam))
    {Ω' : Type*} [MeasurableSpace Ω'] {ℙ' : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsProbabilityMeasure ℙ'] {Y : ℕ → Ω' → ℝ}
    (hY : ∀ i, ProbabilityTheory.HasLaw (Y i) (𝔪.expFamily id lam) ℙ')
    (hYind : ProbabilityTheory.iIndepFun Y ℙ') :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let z := (ψ w - ψ lam - ℓ / n) / (w - lam)
    let γ := θ - lam
    let Q := ∫ ω', (if ∑ i ∈ Finset.range n, Y i ω' < n * z then
      Real.exp (-(γ * (n * z - ∑ i ∈ Finset.range n, Y i ω'))) else 0) ∂ℙ'
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let ρbar := sSup ((fun t ↦ ∫ x, |x - deriv ψ t| ^ 3 ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂)
    let CJ := Real.exp 1 / (Real.exp 1 - 1) *
      (1 / √(2 * Real.pi * vmin) + 2 * 0.4748 * ρbar * (a₂ - a₁) / vmin ^ (3 / 2 : ℝ))
    Q ≤ min 1 (CJ / (γ * √n)) := by
  sorry
