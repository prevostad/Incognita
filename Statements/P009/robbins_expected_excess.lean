/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:robbins`(ii): the expected excess of the windowed likelihood ratio

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:robbins`(ii)] Let `W⁻ = [w₋, w₊] ⊆ Θ` be a compact interval of length
`|W⁻| > 0`, `0 < v₋ ≤ min_{W⁻} ψ''`, `v₊ ≥ max_{W⁻} ψ''`, `r = v₊ / v₋`, `λ ∈ W⁻`, `X_1, X_2, …`
i.i.d. of law `P_λ`, and `𝒢_n(λ)` the generalized likelihood ratio of `lem:maximal` on the window
`W⁻`. Let `n₀ > 0` with `n₀ ≥ 8 / (v₋ |W⁻|²)`. Then
`E_λ[sup_{n ≥ n₀} (𝒢_n(λ) - ½ log (n / n₀))₊] ≤ κ_E(r) = 6.16 + log (1 + 2r)`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1, 17, 19, 20 and 22,
and those of `glr_window_maximal` for the samples and `𝒢_n`):
* `λ`, `w₋`, `w₊`, `v₋` and `v₊` are written `l`, `wm`, `wp`, `vm` and `vp`. `ψ''` is
  `iteratedDeriv 2 (cgf id 𝔪)`; `v₋ ≤ min_{W⁻} ψ''` and `v₊ ≥ max_{W⁻} ψ''` are written
  pointwise on `[w₋, w₊]`.
* `n` ranges over the natural numbers with `n ≥ n₀`; the expectation is the lower Lebesgue
  integral of the supremum in `ℝ≥0∞` of the `ENNReal.ofReal (𝒢_n(λ) - ½ log (n / n₀))`
  (`ENNReal.ofReal` takes the positive part), compared with `ENNReal.ofReal κ_E(r)`; it also
  asserts that the expectation is finite. -/
theorem Incognita.Statements.P009.robbins_expected_excess (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {wm wp : ℝ} (hw : wm < wp)
    (hW : Set.Icc wm wp ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {vm vp : ℝ} (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Set.Icc wm wp, vm ≤ iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Set.Icc wm wp, iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t ≤ vp)
    {l : ℝ} (hl : l ∈ Set.Icc wm wp)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {n₀ : ℝ} (hn₀ : 0 < n₀)
    (hn₀W : 8 / (vm * (wp - wm) ^ 2) ≤ n₀) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let r := vp / vm
    let G : ℕ → Ω → ℝ := fun n ω ↦ ⨆ t : Set.Icc wm wp,
      n * ((t - l) * ((∑ i ∈ Finset.range n, X i ω) / n) - ψ t + ψ l)
    ∫⁻ ω, ⨆ (n : ℕ) (_ : n₀ ≤ n), ENNReal.ofReal (G n ω - 1 / 2 * Real.log (n / n₀)) ∂ℙ ≤
      ENNReal.ofReal (6.16 + Real.log (1 + 2 * r)) := by
  sorry
