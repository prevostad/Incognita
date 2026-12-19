/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # P009, `lem:mixture`(ii): the localized mixture lemma

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:mixture`(ii)] (Localized form.) In the setting of the mixture lemma
(as in `mixture_lower`: `ℙ_λ`, the samples `X_1, X_2, …`, the randomization `U`, the stopping time
`τ` of `𝓕_n = σ(U, X_1, …, X_n)`), let `ϑ ∈ Θ`, `0 < u₀ < u₁`, `ε = 1`, `ℓ̄ > 0` and
`δ ∈ [0, u₀/ℓ̄]`, with `W = [ϑ - 2 u₁, ϑ + δ] ⊆ Θ`; let `0 < v₋ ≤ min_W ψ''`, `v₊ ≥ max_W ψ''`,
`r = v₊ / v₋`, `n* = 4 ℓ̄² / (v₋ u₀²)` (assumed `≥ 1`) and `J(n) = ⌊log₂ n⌋ + 1`. Assume (`eq:H`)
`I(ϑ - u, ϑ) E_{ϑ-u}[τ] ≤ ℓ̄` for every `u ∈ [u₀, u₁]`. If `ℓ̄ ≥ max {24r, 20}`,
`log (u₁/u₀) √ℓ̄ ≤ e^{ℓ̄/(8r)}` and `2 J(n*) ≤ e^{ℓ̄/(64r)}`, then
`P_{ϑ+δ}(τ ≤ n*) ≥ c'_E(r) e^{-1.1 ε_A - ε_B log ℓ̄} log (u₁/u₀) √ℓ̄ e^{-ℓ̄}`, with
`c'_E(r) = 0.0526 e^{-10.98 - 4.2r} / (r (1 + 2r)^{1.1})`, `ε_B = e^{-ℓ̄/(64r)}` and
`ε_A = 8r (ℓ̄/(16r) + 2) ε_B`.

Differences of form with the paper: those of `mixture_lower` (`blueprint.md`, decisions 1, 19, 20
and 23), with `ε = 1` substituted (`W = [ϑ - 2 u₁, ϑ + δ]`); `(1 + 2r)^{1.1}` is a real power. -/
theorem Incognita.Statements.P009.mixture_lower_localized (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {ϑ u₀ u₁ L δ : ℝ} (hϑ : ϑ ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    (hu₀ : 0 < u₀) (hu₀₁ : u₀ < u₁) (hL : 0 < L)
    (hδ : δ ∈ Set.Icc 0 (u₀ / L))
    (hW : Set.Icc (ϑ - 2 * u₁) (ϑ + δ) ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {vm vp : ℝ} (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ),
      vm ≤ iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ),
      iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t ≤ vp)
    (hnst : 1 ≤ 4 * L ^ 2 / (vm * u₀ ^ 2))
    {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] (ℙ : ℝ → MeasureTheory.Measure Ω)
    (hℙ : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ), MeasureTheory.IsProbabilityMeasure (ℙ t))
    {X : ℕ → Ω → ℝ} {U : Ω → 𝒰} (hXm : ∀ i, Measurable (X i)) (hUm : Measurable U)
    (hX : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ),
      ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id t) (ℙ t))
    (hXind : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ), ProbabilityTheory.iIndepFun X (ℙ t))
    (hU : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ),
      ProbabilityTheory.IndepFun U (fun ω i ↦ X i ω) (ℙ t))
    (hUlaw : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ), (ℙ t).map U = (ℙ ϑ).map U)
    {τ : Ω → ℕ∞}
    (hτ : ∀ n : ℕ, @MeasurableSet Ω
      (MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) inferInstance)
      {ω | τ ω ≤ n})
    (hH : ∀ u ∈ Set.Icc u₀ u₁,
      ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id (ϑ - u))
          (𝔪.expFamily id ϑ)).toReal * ∫⁻ ω, (τ ω : ENNReal) ∂(ℙ (ϑ - u)) ≤
        ENNReal.ofReal L) :
    let r := vp / vm
    let nst := 4 * L ^ 2 / (vm * u₀ ^ 2)
    let J : ℝ := ⌊Real.logb 2 nst⌋₊ + 1
    let εB := Real.exp (-(L / (64 * r)))
    let εA := 8 * r * (L / (16 * r) + 2) * εB
    let cE' := 0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ))
    max (24 * r) 20 ≤ L → Real.log (u₁ / u₀) * √L ≤ Real.exp (L / (8 * r)) →
      2 * J ≤ Real.exp (L / (64 * r)) →
      ENNReal.ofReal (cE' * Real.exp (-(1.1 * εA) - εB * Real.log L) * Real.log (u₁ / u₀) * √L *
          Real.exp (-L)) ≤
        ℙ (ϑ + δ) {ω | (τ ω : ENNReal) ≤ ENNReal.ofReal nst} := by
  sorry
