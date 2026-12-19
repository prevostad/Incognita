/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # P009, `lem:2a-sums`(c): a sum of a unimodal function on a separated sequence (corrected)

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:2a-sums`(c)] Let `φ ≥ 0` be integrable on `(0, ∞)`, non-decreasing on
`(0, x*]` and non-increasing on `[x*, ∞)`, and let `0 < x₁ < x₂ < ⋯` with `x_{j+1} - x_j ≥ h > 0`.
Then `h ∑_j φ(x_j) ≤ ∫_0^∞ φ + 2 h sup φ`.

Correction SC1 of `papers/P009-regret-beyond-log/statement-corrections.md`: this statement
replaces `Incognita.Statements.P009.sum_unimodal_le_integral`, whose right-hand side parsed as
`∫_0^∞ (φ + 2 h sup φ)` (Mathlib's integral notation extends as far right as possible), a Bochner
integral equal to `0` when `sup φ > 0`. Here the integral is in parentheses: the right-hand side is
`(∫_0^∞ φ) + 2 h sup φ`, as in the paper. The hypotheses and the summability conjunct are
unchanged.

Differences of form with the paper:
* `φ : ℝ → ℝ` is constrained on `(0, ∞)` only: non-decreasing on `(0, x*]` and non-increasing on
  `[x*, ∞) ∩ (0, ∞)`, for any real `x*`. `sup φ` is the supremum over `(0, ∞)`, an indexed
  supremum over the subtype, and `φ` is assumed bounded above on `(0, ∞)`: otherwise the paper's
  right-hand side is `+∞` and its claim is void, while Lean's `⨆` of an unbounded family is a junk
  value. For `x* > 0` the hypothesis follows from the others (`φ ≤ φ(x*)`).
* The sequence is `x : ℕ → ℝ` (`x_j` is `x (j - 1)`) with `0 < x 0` and `x j + h ≤ x (j + 1)`; a
  finite sequence is the case where it is continued with the gap `h`, which only adds non-negative
  terms. The sum is a `tsum`, and the series is summable (stated, since Mathlib's `tsum` of a series
  that is not summable is `0`). `∫_0^∞ φ` is the integral over `Set.Ioi 0`. -/
theorem Incognita.Statements.P009.sum_unimodal_le_integral_v2 {φ : ℝ → ℝ}
    (hφ0 : ∀ x, 0 < x → 0 ≤ φ x) (hφi : MeasureTheory.IntegrableOn φ (Set.Ioi 0))
    (hbdd : BddAbove (φ '' Set.Ioi 0)) {xs : ℝ} (hmono : MonotoneOn φ (Set.Ioc 0 xs))
    (hanti : AntitoneOn φ (Set.Ici xs ∩ Set.Ioi 0)) {h : ℝ} (hh : 0 < h) {x : ℕ → ℝ}
    (hx0 : 0 < x 0) (hgap : ∀ j, x j + h ≤ x (j + 1)) :
    Summable (fun j ↦ φ (x j)) ∧
      h * ∑' j, φ (x j) ≤ (∫ t in Set.Ioi 0, φ t) + 2 * h * ⨆ t : Set.Ioi (0 : ℝ), φ t := by
  sorry
