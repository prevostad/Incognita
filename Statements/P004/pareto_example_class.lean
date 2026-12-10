/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded

/-! # P004, `cor:pareto`(b), the example: the class `⋂_{r<2} 𝒮_r`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Corollary `cor:pareto`(b), the example class] For `0 < ϖ < 1/3`, the class
`𝒞 = ⋂_{r<2} 𝒮_r` is contained in `𝒮`, contains `P_{2,ϖ}`, and contains every law supported by
`{0, 1}`: it is an example of the classes of Corollary `cor:pareto`(b).

Differences of form with the paper:
* `𝒮_r` is `semiBoundedMomentLaws r`, defined by the paper for `r ≥ 1` (Definition `def:model`),
  so `⋂_{r<2} 𝒮_r` is the intersection over `r ∈ [1, 2)` (`Set.Ico 1 2`); `𝒮` is
  `semiBoundedLaws` and `P_{2,ϖ}` is `paretoLowerLaw 2 ϖ`.
* "A law supported by `{0, 1}`" is a probability measure `Q` on `ℝ` with `Q {0, 1}ᶜ = 0`.
* The range `0 < ϖ < 1/3` is that of the corollary for `q = 2`. -/
theorem Incognita.Statements.P004.pareto_example_class {ϖ : ℝ} (hϖ0 : 0 < ϖ) (hϖ1 : ϖ < 1 / 3) :
    (⋂ r ∈ Set.Ico (1 : ℝ) 2, Incognita.StochasticBandits.semiBoundedMomentLaws r) ⊆
        Incognita.StochasticBandits.semiBoundedLaws ∧
      Incognita.StochasticBandits.paretoLowerLaw 2 ϖ ∈
        (⋂ r ∈ Set.Ico (1 : ℝ) 2, Incognita.StochasticBandits.semiBoundedMomentLaws r) ∧
      ∀ Q : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure Q →
        Q ({0, 1} : Set ℝ)ᶜ = 0 →
        Q ∈ (⋂ r ∈ Set.Ico (1 : ℝ) 2, Incognita.StochasticBandits.semiBoundedMomentLaws r) := by
  sorry
