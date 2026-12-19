/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # P009, `cor:maximal`: the expected maximum of the windowed likelihood ratio

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Corollary `cor:maximal`] In the setting of `lem:maximal` (`w₋ ≤ λ ≤ w₊` points of
`Θ`, `X_1, X_2, …` i.i.d. of law `P_λ`, `𝒢_n(λ)` the generalized likelihood ratio on the window
`[w₋, w₊]`), for every real `n̄ ≥ 1`,
`E_λ[max_{0 ≤ n ≤ n̄} 𝒢_n(λ)] ≤ 2 log (2 J(n̄)) + 2`, with `J(n) = ⌊log₂ n⌋ + 1`, so that
`e^{2 (2 log (2 J(n̄)) + 2)} = ϖ(n̄) = 16 e⁴ J(n̄)⁴`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1, 17, 20 and 22, and
those of `glr_window_maximal` for the samples and `𝒢_n`):
* `λ`, `w₋`, `w₊` and `n̄` are written `l`, `wm`, `wp` and `nbar`; `n` ranges over the natural
  numbers with `n ≤ n̄`; the expectation is the lower Lebesgue
  integral of `ENNReal.ofReal` of the maximum (written as the supremum in `ℝ≥0∞` of the
  `ENNReal.ofReal 𝒢_n`, the same function since `ENNReal.ofReal` is monotone), compared with
  `ENNReal.ofReal` of the bound; it also asserts that the expectation is finite.
* `J(n̄) = ⌊log₂ n̄⌋ + 1` is the natural floor of `Real.logb 2 n̄ ≥ 0`, plus one, as a real number;
  the identity with `ϖ(n̄) = 16 e⁴ J(n̄)⁴` (`s:mix`) is the second conjunct. -/
theorem Incognita.Statements.P009.glr_window_expected_max (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {wm wp l : ℝ} (hwm : wm ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    (hwp : wp ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪)) (hlm : wm ≤ l)
    (hlp : l ≤ wp)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {nbar : ℝ} (hnbar : 1 ≤ nbar) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let G : ℕ → Ω → ℝ := fun n ω ↦ ⨆ t : Set.Icc wm wp,
      n * ((t - l) * ((∑ i ∈ Finset.range n, X i ω) / n) - ψ t + ψ l)
    let J : ℝ := ⌊Real.logb 2 nbar⌋₊ + 1
    ∫⁻ ω, ⨆ (n : ℕ) (_ : (n : ℝ) ≤ nbar), ENNReal.ofReal (G n ω) ∂ℙ ≤
        ENNReal.ofReal (2 * Real.log (2 * J) + 2) ∧
      Real.exp (2 * (2 * Real.log (2 * J) + 2)) = 16 * Real.exp 4 * J ^ 4 := by
  sorry
