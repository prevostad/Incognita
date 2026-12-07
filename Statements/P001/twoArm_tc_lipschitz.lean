/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmTest
public import Mathlib.Probability.BrownianMotion.Basic

/-! # P001, `lem:K2-lip`, first claim: the risk of test-then-commit is Lipschitz in the half-gap

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-lip`, first claim] Let `b > 0` and `S ∈ (0, 1/4]`
(Definition `def:K2-tc`), and let `r_TC` be the risk of test-then-commit, formula `(eq:K2-rho)`.
For `v ≥ 0`, `|r_TC'(v)| ≤ 2 + 4v√S`.

Differences of form with the paper:

* `r_TC(v)` is the formula `(eq:K2-rho)`, `TwoArm.tcRisk P B b S v`, for any standard Brownian
  motion `B` on any `(Ω, P)`, as in `twoArm_tc_tail`; the clock limit is `S : ℝ≥0`.
* The derivative is a derivative within `[0, ∞)` (`HasDerivWithinAt` on `Set.Ici 0`): a
  derivative at `v > 0`, the right derivative at `v = 0`, where the paper's `r_TC` is defined for
  `v ≥ 0`; the statement asserts that it exists.
* The second claim of the lemma (the same bound for the batched versions `TC_δ(b, S)`) is not
  part of this statement: the batched policies are not defined. -/
theorem Incognita.Statements.P001.twoArm_tc_lipschitz
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (B : NNReal → Ω → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4) :
    ∀ v : ℝ, 0 ≤ v → ∃ r' : ℝ,
      HasDerivWithinAt (Incognita.StochasticBandits.TwoArm.tcRisk P B b S) r' (Set.Ici 0) v ∧
        |r'| ≤ 2 + 4 * v * Real.sqrt S := by
  sorry
