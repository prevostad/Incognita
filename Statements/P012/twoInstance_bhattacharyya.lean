/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, after `thm:fluct`: the class `Θ_p` is in the first regime of the bound

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`), for the entry
SC6 of its `statement-corrections.md`; its docstring gives the statement in words and every
difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:fluct`, the paragraph "Two regimes" after it, (a), the class `Θ_p`] Let
`p ∈ (1/2, 1)`. On the class `Θ_p = {θ°, θ^p}`, the instance `θ^p` is confusing for `θ°` and differs
from it on the arm `2` only, with `KL(θ°_2, θ^p_2) < ∞`, and
`2 Ch_{1/2}(θ°_2, θ^p_2) = KL(θ°_2, θ^p_2)`: the pair `(θ°, θ^p)` is in the case (a) of
`Incognita.Statements.P012.bhattacharyya_bound_regimes`.

Differences of form with the paper: the paper says "This is the case of the class `Θ_p`, where the
likelihood ratio is constant under the truth"; the truth is `θ°`, the instance of `Θ_p` that has a
confusing one. The reason given, on the likelihood ratio, is the condition of equality of Theorem
`thm:fluct`, equivalent to the last conclusion
(`Incognita.Statements.P012.two_mul_chernoffCoeff_half_le_klDiv`). The first four conclusions are
the hypotheses of the theorem on `λ = θ^p` and `b = 2`. `Θ_p` is
written as in `Incognita.Statements.P012.twoInstance_constants`: arm `1` of the paper is `true`, arm
`2` is `false`, `θ° = twoArmInstance 0` and `θ^p = twoArmInstance p`. -/
theorem Incognita.Statements.P012.twoInstance_bhattacharyya {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance 0,
      Incognita.BatchedBandits.twoArmInstance p}) :
    Incognita.BatchedBandits.twoArmInstance p ∈
      Incognita.BatchedBandits.confusing Θ (Incognita.BatchedBandits.twoArmInstance 0) ∧
    Incognita.BatchedBandits.twoArmInstance p false ≠
      Incognita.BatchedBandits.twoArmInstance 0 false ∧
    (∀ c, c ≠ false → Incognita.BatchedBandits.twoArmInstance p c =
      Incognita.BatchedBandits.twoArmInstance 0 c) ∧
    InformationTheory.klDiv (Incognita.BatchedBandits.twoArmInstance 0 false)
      (Incognita.BatchedBandits.twoArmInstance p false) ≠ ⊤ ∧
    2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2)
        (Incognita.BatchedBandits.twoArmInstance 0 false)
        (Incognita.BatchedBandits.twoArmInstance p false) =
      InformationTheory.klDiv (Incognita.BatchedBandits.twoArmInstance 0 false)
        (Incognita.BatchedBandits.twoArmInstance p false) := by
  sorry
