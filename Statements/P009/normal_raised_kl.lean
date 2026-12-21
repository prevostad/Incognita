/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Basic.Real.ENatENNReal

/-! # P009, `lem:normal-raised-kl`: the normal cost with the raise, restricted index

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open scoped ENNReal

/-- [INC-P009, Lemma `lem:normal-raised-kl`] Let `𝒜 = [a₁, a₂]` be compact, `ϑ ∈ (0, 1]`,
`θ_a < w` in `𝒜`, `I = I(θ_a, w)`, `ℓ ≥ 4 Ī` with `Ī = max_{θ, λ ∈ 𝒜} I(θ, λ)`, and let arm `a`,
of parameter `θ_a`, have the frozen index `I_a(n) = U^{Λ(ℓ, n)}_{a,n}` (the restricted index of
its first `n` samples at the raised level `Λ(ℓ, n) = ℓ + ϑ log₊(ℓ / n)`), and
`G_a(w) = #{n ≥ 1 : I_a(n) ≥ w}` (as in `lem:reduction`). Then
`I E G_a(w) ≤ ℓ + c_ζ + 6.82 r`, where `c_ζ = ϑ log₊(e Ī)`, `r = v₊ / v₋`, `v₋ = min_𝒜 ψ''` and
`v₊ = max_𝒜 ψ''`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1, 17, 19, 20, and
those of `normal_kl_returns`):
* `ϑ ∈ (0, 1]` is the standing range of the slope of the raise (Subsection `sec:pf-anytime-kl`,
  Algorithm `alg:klucbr`); `log₊` is `Real.posLog`.
* The samples of arm `a` are `X : ℕ → Ω → ℝ`, i.i.d. of law `P_{θ_a}` on `(Ω, ℙ)`, measurable
  (the paper's convention; its proof uses the natural filtration: the strong Markov property at
  the first crossing, Wald's identity, Lorden's bound given `𝓕_{n₀}`); the index of
  the first `n` samples is `glrIndex 𝔪 a₁ a₂ (ℓ + ϑ log₊(ℓ / n)) n (S_n / n)`, with
  `S_n = ∑_{i < n} X i`.
* `I(θ, λ)` is `(klDiv P_θ P_λ).toReal` (finite on `Θ`); `Ī` is the `sSup` of its image of
  `𝒜 × 𝒜` (attained: the divergence is continuous on `Θ²`); `v₋`, `v₊` as in `normal_kl_returns`.
* `G_a(w)` is the cardinal `Set.encard` in `ℕ∞` of the set of the counts, `E G_a(w)` its lower
  Lebesgue integral in `ℝ≥0∞`; the inequality is in `ℝ≥0∞`, so that it also asserts
  `E G_a(w) < ∞`, as the paper's real inequality does. -/
theorem Incognita.Statements.P009.normal_raised_kl (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1)
    {θa w : ℝ} (hθa : θa ∈ Set.Icc a₁ a₂) (hw : w ∈ Set.Icc a₁ a₂) (hθw : θa < w) {ℓ : ℝ}
    (hℓ : 4 * sSup ((fun p : ℝ × ℝ ↦
      (InformationTheory.klDiv (𝔪.expFamily id p.1) (𝔪.expFamily id p.2)).toReal) ''
        (Set.Icc a₁ a₂ ×ˢ Set.Icc a₁ a₂)) ≤ ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id θa) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let Ibar := sSup ((fun p : ℝ × ℝ ↦
      (InformationTheory.klDiv (𝔪.expFamily id p.1) (𝔪.expFamily id p.2)).toReal) ''
        (Set.Icc a₁ a₂ ×ˢ Set.Icc a₁ a₂))
    let cζ := ϑ * Real.posLog (Real.exp 1 * Ibar)
    let G : Ω → ℕ∞ := fun ω ↦ {n : ℕ | 1 ≤ n ∧
      w ≤ Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ (ℓ + ϑ * Real.posLog (ℓ / n)) n
        ((∑ i ∈ Finset.range n, X i ω) / n)}.encard
    ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal *
        ∫⁻ ω, (G ω : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal (ℓ + cζ + 6.82 * (vmax / vmin)) := by
  sorry
