/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmPolicies
public import Mathlib.Probability.BrownianMotion.Basic

/-! # P001, `lem:K2-rho`: the risk of test-then-commit

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-rho`] Let `b > 0` and `S ∈ (0, 1/4]` (Definition `def:K2-tc`), let
`v ≥ 0`, `μ = 2v`, `Ū_s = μs + B_s` for a standard Brownian motion `B`,
`H = inf{s ≤ S : |Ū_s| ≥ b}`, `E_- = E[(1 - 4H) 1{H ≤ S, Ū_H = -b}]` and
`P_0 = P(H > S, Ū_S < 0)`. Then, for every `h` with half-gap `v`,
`r_TC(v) := r(TC(b, S), h) = 2v[2E[H ∧ S] + E_- + (1 - 4S)P_0]`, and `r_TC(-v) = r_TC(v)`.

Differences of form with the paper:

* The two arms are `Fin 2` (arm `1` of the paper is `0`); an instance with half-gap `v` is
  `h = (m + v, m - v)` for any `m` (`![m + v, m - v]`), and one with half-gap `-v` is
  `(m - v, m + v)`.
* `TC(b, S)` is run on a strong model `(P, U, Y)` of the limit game
  (`LimitGame.IsStrongModel (Fin 2) P U Y`, Definition `def:g-pol`): its run is `TwoArm.tcRun`
  (balanced sampling until the clock `H ∧ S` of `Ū_s = (Y_1(2s) - Y_2(2s))/2`, then the arm `0` if
  `Ū ≥ 0` and the arm `1` otherwise), and `r(TC(b, S), h)` is `TwoArm.tcPolicyRisk P Y b S h`, the
  expected loss of the run on the drifted paths, in `[0, ∞]`.
* The right side is the formula `(eq:K2-rho)`, `TwoArm.tcRisk P' B b S v`, for any standard
  Brownian motion `B` (`IsPreBrownianReal`, measurable coordinates, continuous paths) on any
  probability space `(Ω', P')`, as in `twoArm_tc_tail`: the paper's `B` is any Brownian motion,
  and the formula depends only on its law. The clock limit is `S : ℝ≥0`. -/
theorem Incognita.Statements.P001.twoArm_tc_risk
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} (P' : MeasureTheory.Measure Ω')
    [MeasureTheory.IsProbabilityMeasure P']
    (B : NNReal → Ω' → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P')
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    (v : ℝ) (hv : 0 ≤ v) (m : ℝ) :
    Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![m + v, m - v] =
        ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.tcRisk P' B b S v) ∧
      Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![m - v, m + v] =
        Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![m + v, m - v] := by
  sorry
