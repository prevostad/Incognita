/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GapUniform
public import Incognita.BatchedBandits.MeanBandit

/-! # P015, `thm:main`: (iv), no learner is uniform of a degree below `x`

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Theorem `thm:main`(iv)] Consider the Gaussian case, `x ∈ (1, ∞)` and a grid with
`x_ℓ → x`. If `0 < β < x`, no batched learner is `β`-uniform.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* It is the Gaussian case of Proposition `prop:threshold`(i), whose frozen statement is
  `Incognita.Statements.P015.uniform_degree`. -/
theorem Incognita.Statements.P015.main_degree {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 x) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g) :
    ¬ IsGapUniform alg g (meanClass (gaussianReal 0 1) (Set.Icc 0 1)) β := by
  sorry
