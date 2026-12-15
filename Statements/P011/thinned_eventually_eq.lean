/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Thinned
public import Mathlib.Topology.Order.Basic

/-! # P011, `lem:thinned`(iii): on a grid of `𝒢_x` with `x > y`, the thinned grid is a shift of it

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:thinned`(iii)] Let `y ∈ (1, ∞)` and `g ∈ 𝒢_x` with `x > y`. There are
integers `k₀ ≥ 1` and `d ≥ 0` such that `t̃_k = t_(k+d)` for every `k ≥ k₀`; in particular
`g̃ ∈ 𝒢_x`.

Differences of form with the paper:
* `g ∈ 𝒢_x` (Definition `def:conv`) is `Tendsto g.ratio atTop (nhds x)`, as in
  `Incognita.Statements.P011.main_lower`; so is `g̃ ∈ 𝒢_x`, for the thinned grid `g.thin hy`
  (Definition `def:thinned`, see `Incognita.Statements.P011.thinned_grid`).
* `d ≥ 0` is `d : ℕ`; grids for any number `K` of arms. -/
theorem Incognita.Statements.P011.thinned_eventually_eq {K : ℕ} {x y : ℝ} (hy : 1 < y)
    (hxy : y < x) (g : Incognita.BatchedBandits.Grid K)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    (∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∃ d : ℕ, ∀ k : ℕ, k₀ ≤ k → (g.thin hy).t k = g.t (k + d)) ∧
      Filter.Tendsto (g.thin hy).ratio Filter.atTop (nhds x) := by
  sorry
