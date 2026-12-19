/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P009, `lem:blocks`: crossings of a concave boundary, uniform in the gap

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:blocks`] Let `κ_M > 0`, `K ≥ 2`, `c_M ≥ 0`, `T ≥ 3` and `ℓ > c_M`. For
real `s > 0` let `Λ̃(s) = min {ℓ, c_M + log (1 + T / (κ_M K s))}`, `B(s) = √(2 s Λ̃(s))` and
`s_p = T / (κ_M K (e^{ℓ - c_M} - 1))`. Let `S'_s` be the sum of `s` i.i.d. variables of law
`𝒩(0, 1)`. Then, for every `x > 0`,
`T x² P(∃ s ∈ ℕ, s > s_p : S'_s ≤ -B(s) - x s) ≤ 62 κ_M K e^{-c_M}`.

Differences of form with the paper (`blueprint.md`, decision 21):
* `κ_M` and `c_M` are written `κ` and `c`; `K` and `T` are natural numbers (the number of arms
  and the horizon).
* The variables are `ξ : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, independent (`iIndepFun`) of
  law `𝒩(0, 1)`, and `S'_s = ∑_{i < s} ξ i`.
* The probability is the measure `ℙ` of the event, in `ℝ≥0∞`, multiplied by
  `ENNReal.ofReal (T x²)` and compared with `ENNReal.ofReal (62 κ_M K e^{-c_M})`. -/
theorem Incognita.Statements.P009.concave_boundary_crossing {κ c ℓ : ℝ} {K T : ℕ} (hκ : 0 < κ)
    (hK : 2 ≤ K) (hc : 0 ≤ c) (hT : 3 ≤ T) (hℓ : c < ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {x : ℝ} (hx : 0 < x) :
    let Λt : ℝ → ℝ := fun s ↦ min ℓ (c + Real.log (1 + T / (κ * K * s)))
    let B : ℝ → ℝ := fun s ↦ √(2 * s * Λt s)
    let sp : ℝ := T / (κ * K * (Real.exp (ℓ - c) - 1))
    ENNReal.ofReal (T * x ^ 2) *
        ℙ {ω | ∃ s : ℕ, sp < s ∧ ∑ i ∈ Finset.range s, ξ i ω ≤ -B s - x * s} ≤
      ENNReal.ofReal (62 * κ * K * Real.exp (-c)) := by
  sorry
