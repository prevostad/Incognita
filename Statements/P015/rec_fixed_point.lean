/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:fixed-point`: the fixed point of the limiting recursion

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:fixed-point`] Let `x ∈ (1, ∞)`, `β ∈ (x, ∞]` and `ω ∈ [0, 1]` with
`(1 + ω) x ≤ β`, and let `F` and `z⋆` be as in Definition `def:recursion`. For every real `z`,
`F(z) - z⋆ = -(x / β) (z - z⋆)`, where `x / β = 0` if `β = ∞`. If `z ≤ 1 / x²`, then
`F(z) ≥ f = 1 / (4 x³)`.

* The degree `β` is in `ℝ≥0∞`; `F` is `NAP.recMap x β w` and `z⋆` is `NAP.recPoint x β w`, with
  `w = ω`. The quotient `x / β` is taken in `ℝ≥0∞`, where `x / ∞ = 0`. -/
theorem Incognita.Statements.P015.rec_fixed_point {x : ℝ} (hx : 1 < x) {β : ENNReal}
    (hβ : ENNReal.ofReal x < β) {w : ℝ} (hw : w ∈ Set.Icc 0 1)
    (hwβ : ENNReal.ofReal ((1 + w) * x) ≤ β) (z : ℝ) :
    NAP.recMap x β w z - NAP.recPoint x β w =
        -(ENNReal.ofReal x / β).toReal * (z - NAP.recPoint x β w) ∧
      (z ≤ 1 / x ^ 2 → 1 / (4 * x ^ 3) ≤ NAP.recMap x β w z) := by
  sorry
