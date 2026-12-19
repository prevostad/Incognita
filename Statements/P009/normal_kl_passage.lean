/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Basic.Real.ENatENNReal

/-! # P009, `lem:normal-kl`(a): the normal cost of a sub-optimal arm

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open scoped ENNReal

/-- [INC-P009, Lemma `lem:normal-kl`(a)] Let `𝒜 = [a₁, a₂]` be compact, `θ_a < w` in `𝒜`, `ℓ > 0`,
and let arm `a`, of parameter `θ_a`, have the frozen index `I_a(n) = U^ℓ_{a,n}` (the restricted
index of its first `n` samples), and `τ_a(w) = min {n ≥ 1 : I_a(n) < w}` (`min ∅ = ∞`). Then
`I(θ_a, w) (E τ_a(w) - 1) ≤ ℓ + 2 r`, where `r = v₊ / v₋`, `v₋ = min_𝒜 ψ''`, `v₊ = max_𝒜 ψ''`.

Differences of form with the paper (conventions of `blueprint.md`, decision 1, and those of
`mills_identity` and `mills_bound` for the samples, `U^ℓ_n` and `v₋`, `v₊`):
* The samples of arm `a` are `X : ℕ → Ω → ℝ`, i.i.d. of law `P_{θ_a}` under `ℙ`.
* `τ_a(w)` is valued in `ℕ∞` (the infimum in `ℕ∞` of the image of the set of the counts, `⊤` when
  it is empty) and `E τ_a(w)` is its lower Lebesgue integral in `ℝ≥0∞` (through `ℕ∞ → ℝ≥0∞`);
  the inequality is in `ℝ≥0∞`, with `ENNReal.ofReal` of both reals, so that it also asserts
  `E τ_a(w) < ∞` (`I(θ_a, w) > 0`), as the paper's real inequality does. -/
theorem Incognita.Statements.P009.normal_kl_passage (𝔪 : MeasureTheory.Measure ℝ)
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
    let τ : Ω → ℕ∞ := fun ω ↦ sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | 1 ≤ n ∧
      Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n
        ((∑ i ∈ Finset.range n, X i ω) / n) < w})
    ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal *
        (∫⁻ ω, (τ ω : ℝ≥0∞) ∂ℙ - 1) ≤
      ENNReal.ofReal (ℓ + 2 * (vmax / vmin)) := by
  sorry
