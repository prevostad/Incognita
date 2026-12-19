/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # P009, `lem:mixture`(i): the mixture lemma

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:mixture`(i)] In the setting of the mixture lemma (under `ℙ_λ` the
samples `X_1, X_2, …` are i.i.d. of law `P_λ`, `U` is an independent randomization whose law does
not depend on `λ`, `𝓕_n = σ(U, X_1, …, X_n)`, and `τ` is an `(𝓕_n)`-stopping time with values in
`ℕ ∪ {∞}`), let `ϑ ∈ Θ`, `0 < u₀ < u₁`, `ε ∈ (0, 1]`, `ℓ̄ > 0` and `δ ∈ [0, u₀/ℓ̄]`, with
`W = [ϑ - (1 + ε) u₁, ϑ + δ] ⊆ Θ`; let `0 < v₋ ≤ min_W ψ''`, `v₊ ≥ max_W ψ''`, `r = v₊ / v₋`,
`n* = 4 ℓ̄² / (v₋ u₀²)` (assumed `≥ 1`), `J(n) = ⌊log₂ n⌋ + 1` and `ϖ(n) = 16 e⁴ J(n)⁴`. Assume
(`eq:H`) `I(ϑ - u, ϑ) E_{ϑ-u}[τ] ≤ ℓ̄` for every `u ∈ [u₀, u₁]`. Let
`κ_ε = ε² / (r (1 + 2ε))` and `q_ε = min {1/(4r), κ_ε / (1 + κ_ε)}`. If `ℓ̄ ≥ 1/q_ε` and
`log (u₁/u₀) √ℓ̄ ≤ e^{q_ε ℓ̄ / 2}`, then
`P_{ϑ+δ}(τ ≤ n*) ≥ (c_E(r) / ϖ(n*)) log (u₁/u₀) √ℓ̄ e^{-ℓ̄}`, with `c_E(r) = κ₀ e^{-5r} / √r` and
`κ₀ = 3 e^{-3.5} / (4 · 2.4 · √(2π))`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1, 19, 20 and 23):
* The setting: a measurable space `Ω` with a measure `ℙ t` for each parameter `t ∈ W`, a
  probability measure; measurable samples `X : ℕ → Ω → ℝ` (`X_i` being `X (i - 1)`),
  independent (`iIndepFun`) of law `P_t = 𝔪.expFamily id t` under `ℙ t`; a measurable `U : Ω → 𝒰`
  independent of the sequence `X` under every `ℙ t`, with the same law under every `ℙ t`. The
  measures are given on the parameters of `W`, the only ones the lemma uses (`ϑ - u`, `ϑ`,
  `ϑ + δ`). `τ : Ω → ℕ∞` is a stopping time of `𝓕_n = σ(U, X_1, …, X_n)`: each `{τ ≤ n}` is
  measurable for the σ-algebra induced by `(U, X_1, …, X_n)` (Mathlib's `IsStoppingTime`, unfolded,
  for the filtration that the paper names).
* `λ`, `ℓ̄`, `v₋` and `v₊` are written `t`, `L`, `vm` and `vp`; `ψ''` is
  `iteratedDeriv 2 (cgf id 𝔪)`, and `v₋ ≤ min_W ψ''`, `v₊ ≥ max_W ψ''` are written pointwise on
  `W`; `I(ϑ - u, ϑ)` is the real `klDiv` of the two laws (`toReal`).
* (`eq:H`) is the inequality in `ℝ≥0∞`
  `ENNReal.ofReal I(ϑ - u, ϑ) · E_{ϑ-u}[τ] ≤ ENNReal.ofReal ℓ̄`, the expectation being the lower
  Lebesgue integral of `τ` (in `ℝ≥0∞`, `∞` for `τ = ∞`).
* `J(n*) = ⌊log₂ n*⌋ + 1` is the natural floor of `Real.logb 2 n* ≥ 0`, plus one; `{τ ≤ n*}` is
  `{(τ : ℝ≥0∞) ≤ ENNReal.ofReal n*}`; the probability is the measure `ℙ (ϑ + δ)` of the event,
  in `ℝ≥0∞`, compared with `ENNReal.ofReal` of the bound. -/
theorem Incognita.Statements.P009.mixture_lower (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {ϑ u₀ u₁ ε L δ : ℝ} (hϑ : ϑ ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    (hu₀ : 0 < u₀) (hu₀₁ : u₀ < u₁) (hε : ε ∈ Set.Ioc 0 1) (hL : 0 < L)
    (hδ : δ ∈ Set.Icc 0 (u₀ / L))
    (hW : Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ) ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {vm vp : ℝ} (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ),
      vm ≤ iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ),
      iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t ≤ vp)
    (hnst : 1 ≤ 4 * L ^ 2 / (vm * u₀ ^ 2))
    {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] (ℙ : ℝ → MeasureTheory.Measure Ω)
    (hℙ : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ), MeasureTheory.IsProbabilityMeasure (ℙ t))
    {X : ℕ → Ω → ℝ} {U : Ω → 𝒰} (hXm : ∀ i, Measurable (X i)) (hUm : Measurable U)
    (hX : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ),
      ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id t) (ℙ t))
    (hXind : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ), ProbabilityTheory.iIndepFun X (ℙ t))
    (hU : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ),
      ProbabilityTheory.IndepFun U (fun ω i ↦ X i ω) (ℙ t))
    (hUlaw : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ), (ℙ t).map U = (ℙ ϑ).map U)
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
    let ϖ := 16 * Real.exp 4 * J ^ 4
    let κε := ε ^ 2 / (r * (1 + 2 * ε))
    let qε := min (1 / (4 * r)) (κε / (1 + κε))
    let κ₀ := 3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi))
    let cE := κ₀ * Real.exp (-(5 * r)) / √r
    1 / qε ≤ L → Real.log (u₁ / u₀) * √L ≤ Real.exp (qε * L / 2) →
      ENNReal.ofReal (cE / ϖ * Real.log (u₁ / u₀) * √L * Real.exp (-L)) ≤
        ℙ (ϑ + δ) {ω | (τ ω : ENNReal) ≤ ENNReal.ofReal nst} := by
  sorry
