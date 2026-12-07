/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmTest
public import Mathlib.Probability.BrownianMotion.Basic

/-! # P001, `lem:K2-cell`: the cell bound on the risk of test-then-commit

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-cell`] Let `b > 0`, `S ∈ (0, 1/4]` and `J ≥ 1`. For `v ≥ 0` and
`μ := 2v`, let `r_{TC,J}(v)` be the right side of `(eq:K2-rho)` with each of the three series of
Lemma `lem:K2-series` truncated after `J` terms, and let
`ε_J(v) = 2v [2 (4 cosh(μb)/b) c_J + (1/(2b))(16 c_J + 2g_J/ω_J)
+ (1 - 4S) g_J (μ + ω_J)/(b ω_J²)]`.
Then `r_TC(v) ≤ r_{TC,J}(v) + ε_J(v)` for every `v ≥ 0`, and for `0 ≤ v < w ≤ 4`,
`sup_{x ∈ [v, w]} r_TC(x) ≤ max(r_{TC,J}(v) + ε_J(v), r_{TC,J}(w) + ε_J(w)) + (2 + 16√S)(w - v)/2`.

Differences of form with the paper:

* `r_TC(v)` is the formula `(eq:K2-rho)`, `TwoArm.tcRisk P B b S v`, for any standard Brownian
  motion `B` on any `(Ω, P)`, as in `twoArm_tc_tail`; the clock limit is `S : ℝ≥0`.
* `r_{TC,J}` and `ε_J` are `TwoArm.tcRiskTrunc b S J` and `TwoArm.tcRiskErr b S J`.
* The bound on the supremum is stated at every `x ∈ [v, w]`. -/
theorem Incognita.Statements.P001.twoArm_tc_cell
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (B : NNReal → Ω → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    (J : ℕ) (hJ : 1 ≤ J) :
    (∀ v : ℝ, 0 ≤ v →
      Incognita.StochasticBandits.TwoArm.tcRisk P B b S v ≤
        Incognita.StochasticBandits.TwoArm.tcRiskTrunc b S J v +
          Incognita.StochasticBandits.TwoArm.tcRiskErr b S J v) ∧
    ∀ v w : ℝ, 0 ≤ v → v < w → w ≤ 4 → ∀ x ∈ Set.Icc v w,
      Incognita.StochasticBandits.TwoArm.tcRisk P B b S x ≤
        max (Incognita.StochasticBandits.TwoArm.tcRiskTrunc b S J v +
            Incognita.StochasticBandits.TwoArm.tcRiskErr b S J v)
          (Incognita.StochasticBandits.TwoArm.tcRiskTrunc b S J w +
            Incognita.StochasticBandits.TwoArm.tcRiskErr b S J w) +
          (2 + 16 * Real.sqrt S) * (w - v) / 2 := by
  sorry
