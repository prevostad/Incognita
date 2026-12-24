/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P009, `lem:crossing`(ii): crossing of the boundary `-b √n`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:crossing`(ii)] Let `(S_n)` be a random walk with `𝒩(0, 1)` steps, and
let `b > 0` and `m ≥ 1`. Then `P(∃ n ≤ m : S_n ≤ -b √n) ≤ p*(b, m)`, where
`p*(b, m) = inf_{η > 0} 2 (⌊log m / log (1 + η)⌋ + 1) Φ̄(b / √(1 + η))`.

Differences of form with the paper (`blueprint.md`, decision 21):
* The steps are `ξ : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, measurable, independent
  (`iIndepFun`) of law `𝒩(0, 1)`, and `S_n = ∑_{i < n} ξ i`; the times are the `n` with
  `1 ≤ n ≤ m`. The measurability of the steps is the paper's convention that random variables are
  measurable.
* `Φ̄(x)` is `cdf (gaussianReal 0 1) (-x)`; the floor of `log m / log (1 + η) ≥ 0` is the natural
  floor `⌊·⌋₊`; the infimum over `η > 0` is the indexed infimum over the subtype `Ioi 0` (its terms
  are nonnegative, so it is the paper's infimum).
* The probability is the measure `ℙ` of the event, in `ℝ≥0∞`, compared with `ENNReal.ofReal`. -/
theorem Incognita.Statements.P009.crossing_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 1 ≤ m) :
    ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ ∑ i ∈ Finset.range n, ξ i ω ≤ -b * √(n : ℝ)} ≤
      ENNReal.ofReal (⨅ η : Set.Ioi (0 : ℝ),
        2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))) := by
  sorry
