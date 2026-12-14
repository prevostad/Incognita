/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # P004, `lem:jump`: the index after a negative jump

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:jump`] Let `s ≥ 1`, let `x_1, …, x_{s-1} ≤ 1` and `y ≥ 0`, and let `Q̂`
be the empirical law of `(x_1, …, x_{s-1}, -y)`. Then `s 𝒦_inf(Q̂, 0) + log s ≥ log y - 1`, with
`log 0 = -∞`.

Differences of form with the paper:
* The points are a sequence `x : ℕ → ℝ` indexed from `0`: the paper's `x_1, …, x_{s-1}` are
  `x 0, …, x (s - 2)`, and `Q̂` is `(s : ℝ≥0∞)⁻¹ • (∑_{l < s - 1} δ_{x l} + δ_{-y})`.
* `𝒦_inf` is LMLExplore's `dInf semiBoundedLaws`, in `ℝ≥0∞`. The inequality is in `EReal`:
  `s 𝒦_inf(Q̂, 0)` is the product in `EReal` (`s · ∞ = ∞` for `s ≥ 1`), `log s` is `Real.log s`
  (`s ≥ 1`), and `log y` is Mathlib's `ENNReal.log (ENNReal.ofReal y)`, which is `⊥` for `y = 0`
  (the paper's `log 0 = -∞`), so that `log y - 1 = -∞` then. -/
theorem Incognita.Statements.P004.jump_index_ge {s : ℕ} (hs : 1 ≤ s) {x : ℕ → ℝ}
    (hx : ∀ l < s - 1, x l ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    ENNReal.log (ENNReal.ofReal y) - 1 ≤
      ((s : ℝ) : EReal) * ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
          ((s : ENNReal)⁻¹ • (∑ l ∈ Finset.range (s - 1), MeasureTheory.Measure.dirac (x l) +
            MeasureTheory.Measure.dirac (-y))) 0 : ENNReal) : EReal) +
        ((Real.log s : ℝ) : EReal) := by
  sorry
