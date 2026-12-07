/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmTest
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.CDF

/-! # P001, `lem:K2-tail`: the risk of test-then-commit for large gaps

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-tail`] Let `b > 0` and `S ∈ (0, 1/4]` (Definition `def:K2-tc`), and let
`r_TC` be the risk of test-then-commit, formula `(eq:K2-rho)`. For `v ≥ 0`,
`r_TC(v) ≤ 2b + 2v e^{-4vb} + 2v(1 - 4S) Φ(-2v√S)`. If `4bV_1 ≥ 1` and `2V_1√S ≥ 1`, the right-hand
side is non-increasing on `[V_1, ∞)`.

Differences of form with the paper:

* `r_TC(v)` is the formula `(eq:K2-rho)`, `TwoArm.tcRisk P B b S v`, for any standard Brownian
  motion `B` on any `(Ω, P)` (`IsPreBrownianReal B P`, measurable coordinates, continuous paths,
  as in `skorokhod_embedding`); that it is the risk of the policy `TC(b, S)` is Lemma
  `lem:K2-rho`, not frozen (the batched policies are not defined). The clock limit is
  `S : ℝ≥0`.
* `Φ` is the distribution function `cdf (gaussianReal 0 1)` of the standard Gaussian law.
* "Non-increasing on `[V_1, ∞)`" is `AntitoneOn` on `Set.Ici V₁`. -/
theorem Incognita.Statements.P001.twoArm_tc_tail
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (B : NNReal → Ω → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4) :
    (∀ v : ℝ, 0 ≤ v →
      Incognita.StochasticBandits.TwoArm.tcRisk P B b S v ≤
        2 * b + 2 * v * Real.exp (-4 * v * b) +
          2 * v * (1 - 4 * S) *
            ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-2 * v * Real.sqrt S)) ∧
    ∀ V₁ : ℝ, 1 ≤ 4 * b * V₁ → 1 ≤ 2 * V₁ * Real.sqrt S →
      AntitoneOn (fun v : ℝ ↦ 2 * b + 2 * v * Real.exp (-4 * v * b) +
          2 * v * (1 - 4 * S) *
            ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-2 * v * Real.sqrt S))
        (Set.Ici V₁) := by
  sorry
