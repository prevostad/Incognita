/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmTest
public import Mathlib.Probability.BrownianMotion.Basic

/-! # P001, `lem:K2-series`: the series of the risk of test-then-commit

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-series`] Let `b > 0`, `S ∈ (0, 1/4]`, `v ≥ 0` and `μ := 2v`, let `B` be
a standard Brownian motion, `U_s = μs + B_s` and `H = inf{s ≤ S : |U_s| ≥ b}`. For `j ≥ 0` let
`ω_j = (2j + 1)π/(2b)`, `a_j = (ω_j² + μ²)/2`, and `ϱ(a) = e^{-aS}/a + 4(1 - e^{-aS}(1 + aS))/a²`.
Then
`E[H ∧ S] = (2 cosh(μb)/b) ∑_{j ≥ 0} (-1)^j 2ω_j (1 - e^{-a_j S}) / (μ² + ω_j²)²`,
`E_- = 1/(1 + e^{2μb}) - (e^{-μb}/(2b)) ∑_{j ≥ 0} (-1)^j ω_j ϱ(a_j)`,
`P_0 = (e^{-μ²S/2}/b) ∑_{j ≥ 0} e^{-ω_j² S/2} (μ + (-1)^j ω_j e^{-μb}) / (μ² + ω_j²)`.
Moreover, for `J ≥ 1`, the remainders after `J` terms are at most `(4 cosh(μb)/b) c_J`,
`(1/(2b))(16 c_J + 2g_J/ω_J)` and `g_J (μ + ω_J)/(b ω_J²)`, where
`c_J = (2b/π)³/(4(2J - 1)²)` and `g_J = e^{-ω_J² S/2}/(1 - e^{-πω_J S/b})`.

Differences of form with the paper:

* The probability space is any `(Ω, P)`; the standard Brownian motion is `B : ℝ≥0 → Ω → ℝ` with
  `IsPreBrownianReal B P`, measurable coordinates and continuous paths, as in
  `skorokhod_embedding`; the clock limit is `S : ℝ≥0`.
* `E[H ∧ S]` is `∫ (TwoArm.tcClock B μ b S : ℝ) dP`, `E_- = E[(1 - 4H) 1{H ≤ S, U_H = -b}]` is
  `TwoArm.tcWrongExit P B μ b S`, `P_0 = P(H > S, U_S < 0)` is `TwoArm.tcWrongEnd P B μ b S`.
* Each series is a `HasSum` (it converges absolutely) of its terms with their prefactors
  (`TwoArm.tcClockTerm`, `TwoArm.tcExitTerm` with the sign `-`, `TwoArm.tcEndTerm`); the
  remainder after `J` terms is the distance between the quantity and the sum of the first `J`
  terms (constant `1/(1 + e^{2μb})` of `E_-` included). `ω_J, c_J, g_J` are `TwoArm.tcFreq b J`,
  `TwoArm.tcRemC b J`, `TwoArm.tcRemG b S J`. -/
theorem Incognita.Statements.P001.twoArm_tc_series
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (B : NNReal → Ω → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    (v : ℝ) (hv : 0 ≤ v) :
    HasSum (Incognita.StochasticBandits.TwoArm.tcClockTerm (2 * v) b S)
        (∫ ω, (Incognita.StochasticBandits.TwoArm.tcClock B (2 * v) b S ω : ℝ) ∂P) ∧
    HasSum (Incognita.StochasticBandits.TwoArm.tcExitTerm (2 * v) b S)
        (Incognita.StochasticBandits.TwoArm.tcWrongExit P B (2 * v) b S -
          1 / (1 + Real.exp (2 * (2 * v) * b))) ∧
    HasSum (Incognita.StochasticBandits.TwoArm.tcEndTerm (2 * v) b S)
        (Incognita.StochasticBandits.TwoArm.tcWrongEnd P B (2 * v) b S) ∧
    ∀ J : ℕ, 1 ≤ J →
      |∫ ω, (Incognita.StochasticBandits.TwoArm.tcClock B (2 * v) b S ω : ℝ) ∂P -
          ∑ j ∈ Finset.range J, Incognita.StochasticBandits.TwoArm.tcClockTerm (2 * v) b S j| ≤
        4 * Real.cosh (2 * v * b) / b * Incognita.StochasticBandits.TwoArm.tcRemC b J ∧
      |Incognita.StochasticBandits.TwoArm.tcWrongExit P B (2 * v) b S -
          (1 / (1 + Real.exp (2 * (2 * v) * b)) +
            ∑ j ∈ Finset.range J, Incognita.StochasticBandits.TwoArm.tcExitTerm (2 * v) b S j)| ≤
        1 / (2 * b) * (16 * Incognita.StochasticBandits.TwoArm.tcRemC b J +
          2 * Incognita.StochasticBandits.TwoArm.tcRemG b S J /
            Incognita.StochasticBandits.TwoArm.tcFreq b J) ∧
      |Incognita.StochasticBandits.TwoArm.tcWrongEnd P B (2 * v) b S -
          ∑ j ∈ Finset.range J, Incognita.StochasticBandits.TwoArm.tcEndTerm (2 * v) b S j| ≤
        Incognita.StochasticBandits.TwoArm.tcRemG b S J *
            (2 * v + Incognita.StochasticBandits.TwoArm.tcFreq b J) /
          (b * Incognita.StochasticBandits.TwoArm.tcFreq b J ^ 2) := by
  sorry
