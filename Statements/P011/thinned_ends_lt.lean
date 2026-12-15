/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Thinned

/-! # P011, `lem:thinned`(ii): the thinned ends before a round depend on the ends before it

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:thinned`(ii)] Let `y ∈ (1, ∞)`. For every round `t`, the ends of the
thinned grid `g̃` smaller than `t` depend on `g` only through the ends of `g` smaller than `t`: if
two grids `g, g'` have the same ends smaller than `t`, then `g̃` and `g̃'` have the same ends
smaller than `t`.

Differences of form with the paper:
* "Depend only through" is written as this implication between two grids, the form in which the
  proof of Lemma `lem:virtual` (Step 1c) uses it.
* "The ends of `g` smaller than `t`" is the set `Set.range g.t ∩ Set.Iio t` (it contains
  `t 0 = 0` when `t ≥ 1`, for both grids alike); `t : ℕ` is the paper's round, compared with the
  ends as an integer, so no shift of rounds is involved. The statement holds for every `t : ℕ`.
* The thinned grid is `g.thin hy` (Definition `def:thinned`, see
  `Incognita.Statements.P011.thinned_grid`); grids for any number `K` of arms. -/
theorem Incognita.Statements.P011.thinned_ends_lt {K : ℕ} {y : ℝ} (hy : 1 < y)
    (g g' : Incognita.BatchedBandits.Grid K) (t : ℕ)
    (h : Set.range g.t ∩ Set.Iio t = Set.range g'.t ∩ Set.Iio t) :
    Set.range (g.thin hy).t ∩ Set.Iio t = Set.range (g'.thin hy).t ∩ Set.Iio t := by
  sorry
