/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # P009, `lem:raised-crossing-kl`: crossing of a raised boundary, restricted index

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:raised-crossing-kl`] Let `𝒜 = [a₁, a₂]` be compact, `ϑ ∈ (0, 1]`,
`θ⋆ ∈ 𝒜`, `g > 0` with `w = θ⋆ - g > a₁`, `d = w - a₁`, `ℓ ≥ 1`, `X_1, X_2, …` i.i.d. of law
`P_{θ⋆}`, and `q = P(∃ n ≥ 1 : U^{Λ(ℓ, n)}_n < w)`, with `Λ(ℓ, n) = ℓ + ϑ log₊(ℓ / n)`. Let
`c_𝒜 = v₋ √(2 / v₊)`, `x = c_𝒜 g ℓ`, `y = ℓ g / d`, `C_a = (r² C_J / 4) √(v₊ / 2)`,
`C_c = v₊ |𝒜|² / 2`, `n_c = min {1, √r / (2 |𝒜| √v₋)}`,
`m_𝒜 = P(0 ≤ Z ≤ min {1, |𝒜| √(n_c v₋) / 2})` with `Z ∼ 𝒩(0, 1)`, and
`C_b = (r² / 4) (e √(3r) / m_𝒜) (2 (1 + 2r) / log 2 + 3.1 + 22.1 r) + r² / 2`. Then
`I(w, θ⋆) q ≤ e^{-ℓ} ℓ^{-3/2} [C_a (min {2x², 2 Γ(2ϑ + 2) x^{-2ϑ}} + 2 ℓ^{-ϑ} + 2x² e^{-x})
+ C_b x² (1 + log₊(1/x)) e^{-x} + C_c ℓ^{-1/2} y² e^{-y}]`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1, 17, 19, and those
of `mills_bound`):
* `ϑ ∈ (0, 1]` is the standing range of the slope of the raise (Subsection `sec:pf-anytime-kl`);
  `log₊` is `Real.posLog`, `Γ` is `Real.Gamma`, powers with real exponents are `Real.rpow`.
* The samples are `X : ℕ → Ω → ℝ`, i.i.d. of law `P_{θ⋆}` on `(Ω, ℙ)`, measurable (the paper's
  convention; its proof uses the mixture martingale of `lem:robbins` for the natural filtration);
  `U^{Λ}_n` is `glrIndex 𝔪 a₁ a₂ Λ n (S_n / n)`, `S_n = ∑_{i < n} X i`.
* `v₋`, `v₊`, `ρ̄`, `C_J` are written out as in `mills_bound` (decision 19), `r = v₊ / v₋`,
  `|𝒜| = a₂ - a₁`; `m_𝒜` is the measure `(gaussianReal 0 1).real` of the interval.
* `I(w, θ⋆)` is `(klDiv P_w P_{θ⋆}).toReal`; `q` is the measure `ℙ` of the event, in `ℝ≥0∞`, and
  the inequality is in `ℝ≥0∞` with `ENNReal.ofReal` of the two real factors. -/
theorem Incognita.Statements.P009.raised_crossing_kl (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1)
    {θs g : ℝ} (hθs : θs ∈ Set.Icc a₁ a₂) (hg : 0 < g) (hw : a₁ < θs - g) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id θs) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let w := θs - g
    let d := w - a₁
    let L := a₂ - a₁
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let r := vmax / vmin
    let ρbar := sSup ((fun t ↦ ∫ x, |x - deriv ψ t| ^ 3 ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂)
    let CJ := Real.exp 1 / (Real.exp 1 - 1) *
      (1 / √(2 * Real.pi * vmin) + 2 * 0.4748 * ρbar * L / vmin ^ (3 / 2 : ℝ))
    let cA := vmin * √(2 / vmax)
    let x := cA * g * ℓ
    let y := ℓ * g / d
    let Ca := r ^ 2 * CJ / 4 * √(vmax / 2)
    let Cc := vmax * L ^ 2 / 2
    let nc := min 1 (√r / (2 * L * √vmin))
    let mA := (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc 0 (min 1 (L * √(nc * vmin) / 2)))
    let Cb := r ^ 2 / 4 * (Real.exp 1 * √(3 * r) / mA) *
        (2 * (1 + 2 * r) / Real.log 2 + 3.1 + 22.1 * r) + r ^ 2 / 2
    ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θs)).toReal *
        ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧
          Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ (ℓ + ϑ * Real.posLog (ℓ / n)) n
            ((∑ i ∈ Finset.range n, X i ω) / n) < w} ≤
      ENNReal.ofReal (Real.exp (-ℓ) * ℓ ^ (-(3 / 2) : ℝ) *
        (Ca * (min (2 * x ^ 2) (2 * Real.Gamma (2 * ϑ + 2) * x ^ (-(2 * ϑ))) +
            2 * ℓ ^ (-ϑ) + 2 * x ^ 2 * Real.exp (-x)) +
          Cb * x ^ 2 * (1 + Real.posLog (1 / x)) * Real.exp (-x) +
          Cc * ℓ ^ (-(1 / 2) : ℝ) * y ^ 2 * Real.exp (-y))) := by
  sorry
