/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Basic.Real.ENatENNReal

/-! # P009, `lem:normal-kl`(b): the counts at which a sub-optimal index stays above `w`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open scoped ENNReal

/-- [INC-P009, Lemma `lem:normal-kl`(b)] Let `𝒜 = [a₁, a₂]` be compact, `θ_a < w` in `𝒜`, `ℓ > 0`,
and let arm `a`, of parameter `θ_a`, have the frozen index `I_a(n) = U^ℓ_{a,n}` (the restricted
index of its first `n` samples), and `G_a(w) = #{n ≥ 1 : I_a(n) ≥ w}`. Then
`I(θ_a, w) E G_a(w) ≤ ℓ + 6 r`, where `r = v₊ / v₋`, `v₋ = min_𝒜 ψ''`, `v₊ = max_𝒜 ψ''`.

Differences of form with the paper (conventions of `blueprint.md`, decision 1, and those of
`normal_kl_passage`):
* `G_a(w)` is the cardinal `Set.encard` in `ℕ∞` of the set of the counts, `E G_a(w)` its lower
  Lebesgue integral in `ℝ≥0∞`; the inequality is in `ℝ≥0∞`, so that it also asserts
  `E G_a(w) < ∞`, as the paper's real inequality does. -/
theorem Incognita.Statements.P009.normal_kl_returns (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {θa w : ℝ} (hθa : θa ∈ Set.Icc a₁ a₂) (hw : w ∈ Set.Icc a₁ a₂) (hθw : θa < w)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id θa) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let G : Ω → ℕ∞ := fun ω ↦ {n : ℕ | 1 ≤ n ∧
      w ≤ Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n
        ((∑ i ∈ Finset.range n, X i ω) / n)}.encard
    ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal *
        ∫⁻ ω, (G ω : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal (ℓ + 6 * (vmax / vmin)) := by
  sorry
