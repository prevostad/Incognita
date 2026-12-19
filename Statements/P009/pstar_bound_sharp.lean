/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # P009, `lem:2b-gauss`(c): the crossing bound `p*` with the constant `2 √(2e)`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:2b-gauss`(c)] If `b ≥ 1`, the crossing bound of `lem:crossing`(ii)
satisfies, for every `m ≥ 1`, `p*(b, m) ≤ 2 √(2e) ((b² + 1) log m + 1) φ(b) / b`, where
`p*(b, m) = inf_{η > 0} 2 (⌊log m / log (1 + η)⌋ + 1) Φ̄(b / √(1 + η))`.

Differences of form with the paper (`blueprint.md`, decision 21): `p*(b, m)` is written out as in
`crossing_sqrt` (the indexed infimum over the subtype `Ioi 0`, the natural floor `⌊·⌋₊`,
`Φ̄(x) = cdf (gaussianReal 0 1) (-x)`); `φ` is `gaussianPDFReal 0 1`; `m` is a natural number, as
in `lem:crossing`(ii). -/
theorem Incognita.Statements.P009.pstar_bound_sharp {b : ℝ} (hb : 1 ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(b / √(1 + (η : ℝ)))) ≤
      2 * √(2 * Real.exp 1) * ((b ^ 2 + 1) * Real.log m + 1) *
        (ProbabilityTheory.gaussianPDFReal 0 1 b / b) := by
  sorry
