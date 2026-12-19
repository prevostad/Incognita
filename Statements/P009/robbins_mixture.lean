/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Probability.Martingale.Basic

/-! # P009, `lem:robbins`(i): the windowed Robbins mixture martingale

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:robbins`(i)] Let `W⁻ = [w₋, w₊] ⊆ Θ` be a compact interval of length
`|W⁻| > 0`, `0 < v₋ ≤ min_{W⁻} ψ''`, `v₊ ≥ max_{W⁻} ψ''`, `r = v₊ / v₋`, `λ ∈ W⁻`, `X_1, X_2, …`
i.i.d. of law `P_λ`, and `𝒢_n(λ)` the generalized likelihood ratio of `lem:maximal` on the window
`W⁻`. Let `n₁ > 0`, `Z ∼ 𝒩(0, 1)`, `σ₁ = (n₁ v₋)^{-1/2}`,
`p₁ = P(0 ≤ Z ≤ |W⁻| √(n₁ v₋) / 2)`, `φ_{σ₁}` the density of `𝒩(0, σ₁²)`, and
`M_n = ∫_{W⁻} (dP_η / dP_λ)|_{𝓕_n} φ_{σ₁}(η - λ) dη`. Then `(M_n)` is a positive
`P_λ`-martingale with `E M_n ≤ 1`, and, for every `n ≥ 1`, on the event that the maximiser of
`Λ_{x̄_n}(·; λ)` over `W⁻` lies in `(w₋, w₊)`,
`M_n ≥ p₁ (1 + r n / n₁)^{-1/2} exp(𝒢_n(λ) (1 - n₁ / n))`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1, 17, 19 and 22, and
those of `glr_window_maximal` for the samples and `𝒢_n`):
* `λ`, `w₋`, `w₊`, `v₋` and `v₊` are written `l`, `wm`, `wp`, `vm` and `vp`. `ψ''` is
  `iteratedDeriv 2 (cgf id 𝔪)`; `v₋ ≤ min_{W⁻} ψ''` and `v₊ ≥ max_{W⁻} ψ''` are written
  pointwise on `[w₋, w₊]`.
* The samples are measurable (the paper's convention), so that the natural filtration of the walk
  is defined. The paper's `(M_n)_{n ≥ 1}` is the sequence `k ↦ M_{k+1}`, `k ∈ ℕ`, and "martingale"
  is Mathlib's `Martingale` for the natural filtration of `k ↦ S_{k+1}`
  (`Filtration.natural`, at `k` the σ-algebra `σ(S_1, …, S_{k+1}) = σ(X_1, …, X_{k+1})`, the
  paper's `𝓕_{k+1}` without `U`), with `S_n = ∑_{i < n} X i`. The randomization `U` of the paper's
  filtration is independent of the samples and does not enter `M_n`. Positivity and `E M_n ≤ 1`
  are stated for `n ≥ 1`.
* The likelihood ratio `(dP_η / dP_λ)|_{𝓕_n}` is written out by (`eq:1a-lr`) as
  `exp (n Λ_{x̄_n}(η; λ))`; the integral over `W⁻` is the interval integral, `φ_{σ₁}` is
  `gaussianPDFReal 0 σ₁²` and `p₁` is the `𝒩(0, 1)`-measure of `[0, |W⁻| √(n₁ v₋) / 2]`;
  `(1 + r n / n₁)^{-1/2}` is a real power.
* "The maximiser lies in `(w₋, w₊)`" is the existence of a maximiser of `Λ_{x̄_n}(·; λ)` over
  `[w₋, w₊]` in `(w₋, w₊)` (the maximiser is unique: `Λ_x(·; λ)` is strictly concave). -/
theorem Incognita.Statements.P009.robbins_mixture (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {wm wp : ℝ} (hw : wm < wp)
    (hW : Set.Icc wm wp ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {vm vp : ℝ} (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Set.Icc wm wp, vm ≤ iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Set.Icc wm wp, iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t ≤ vp)
    {l : ℝ} (hl : l ∈ Set.Icc wm wp)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {n₁ : ℝ} (hn₁ : 0 < n₁) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let r := vp / vm
    let Λ : ℝ → ℝ → ℝ := fun x t ↦ (t - l) * x - ψ t + ψ l
    let G : ℕ → Ω → ℝ := fun n ω ↦ ⨆ t : Set.Icc wm wp,
      n * Λ ((∑ i ∈ Finset.range n, X i ω) / n) t
    let σ₁ := (n₁ * vm) ^ (-(1 / 2) : ℝ)
    let p₁ := (ProbabilityTheory.gaussianReal 0 1).real
      (Set.Icc 0 ((wp - wm) * √(n₁ * vm) / 2))
    let M : ℕ → Ω → ℝ := fun n ω ↦ ∫ η in wm..wp,
      Real.exp (n * Λ ((∑ i ∈ Finset.range n, X i ω) / n) η) *
        ProbabilityTheory.gaussianPDFReal 0 (σ₁ ^ 2).toNNReal (η - l)
    (∀ n : ℕ, 1 ≤ n → ∀ ω, 0 < M n ω) ∧
      MeasureTheory.Martingale (fun k ↦ M (k + 1))
        (MeasureTheory.Filtration.natural (fun k ω ↦ ∑ i ∈ Finset.range (k + 1), X i ω)
          fun k ↦ (Finset.measurable_sum (Finset.range (k + 1)) fun i _ ↦ hXm i).stronglyMeasurable)
        ℙ ∧
      (∀ n : ℕ, 1 ≤ n → ∫ ω, M n ω ∂ℙ ≤ 1) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ ω,
        (∃ t ∈ Set.Ioo wm wp, ∀ t' ∈ Set.Icc wm wp,
          Λ ((∑ i ∈ Finset.range n, X i ω) / n) t' ≤ Λ ((∑ i ∈ Finset.range n, X i ω) / n) t) →
        p₁ * (1 + r * n / n₁) ^ (-(1 / 2) : ℝ) * Real.exp (G n ω * (1 - n₁ / n)) ≤ M n ω := by
  sorry
