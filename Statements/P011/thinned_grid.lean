/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Thinned

/-! # P011, `lem:thinned`(i): the thinned grid keeps ends of the grid, and windows fit in batches

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:thinned`(i)] Let `y ∈ (1, ∞)` and `g` a grid. Then the thinned grid `g̃`
is a grid, every end of `g̃` is an end of `g`, and `t̃_k < T_k ≤ t̃_(k+1)` for every `k ≥ 1`, where
`T_k = ⌈t̃_k ^ y⌉` is the end of the window of batch `k + 1` of `g̃`.

Differences of form with the paper:
* The thinned grid (Definition `def:thinned`) is `g.thin hy : Grid K`, whose ends are
  `g.thinSeq y`; that it is a grid is part of the definition (a `Grid` carries the proof that its
  ends start at `0`, increase strictly and have `max 2 K ≤ t 1`), so the statement keeps the other
  two claims.
* "Every end of `g̃` is an end of `g`" is `(g.thin hy).t k ∈ Set.range g.t` for every `k` (for
  `k = 0` both are `0`).
* `T_k = ⌈t̃_k ^ y⌉` is written inline, `⌈((g.thin hy).t k : ℝ) ^ y⌉₊` (real power, `Nat.ceil`).
* Grids for any number `K` of arms (decision 10 of the blueprint). -/
theorem Incognita.Statements.P011.thinned_grid {K : ℕ} {y : ℝ} (hy : 1 < y)
    (g : Incognita.BatchedBandits.Grid K) :
    (∀ k : ℕ, (g.thin hy).t k ∈ Set.range g.t) ∧
      ∀ k : ℕ, 1 ≤ k →
        (g.thin hy).t k < ⌈((g.thin hy).t k : ℝ) ^ y⌉₊ ∧
          ⌈((g.thin hy).t k : ℝ) ^ y⌉₊ ≤ (g.thin hy).t (k + 1) := by
  sorry
