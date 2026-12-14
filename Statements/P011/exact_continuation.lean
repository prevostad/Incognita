/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Profile

/-! # P011, `lem:exact`: exact continuations are eventually exact grids of 𝒢_x

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:exact`] Let `x > 1` and `p = (t_1, …, t_m)` a prefix. Then the exact
continuation `E_x(p)` is a grid that extends `p`, and, for every `ℓ ≥ m`, `t_ℓ < t_(ℓ+1)` and
`x ≤ log t_(ℓ+1) / log t_ℓ ≤ x + log 2 / log t_ℓ`. In particular `E_x(p)` is an eventually exact
grid of `𝒢_x`.

Differences of form with the paper:
* The number of arms is any `K : ℕ` (the lemma does not use `K ≥ 2`); grids are `Grid K`
  [INC-P006, Definition `def:grid`], `𝒢_x` is `Filter.Tendsto g.ratio Filter.atTop (nhds x)`.
* A prefix is `p : GridPrefix K` (`p.len = m`, `p.t j = t_j` for `1 ≤ j ≤ m`); `E_x(p)` is the
  sequence `p.exactSeq x : ℕ → ℕ` (`t 0 = 0`, the prefix, then `t (ℓ + 1) = ⌈t ℓ ^ x⌉₊` for
  `ℓ ≥ m`). "`E_x(p)` is a grid" is the existence of `g : Grid K` with `g.t = p.exactSeq x`, and
  the other claims are about this grid; "extends" is `Grid.Extends`, "eventually exact" is
  `Grid.IsEventuallyExact`.
* `log` is `Real.log` of the ends cast to `ℝ`. -/
theorem Incognita.Statements.P011.exact_continuation {K : ℕ} {x : ℝ} (hx : 1 < x)
    (p : Incognita.BatchedBandits.GridPrefix K) :
    ∃ g : Incognita.BatchedBandits.Grid K, g.t = p.exactSeq x ∧ g.Extends p ∧
      (∀ ℓ, p.len ≤ ℓ → g.t ℓ < g.t (ℓ + 1) ∧
        x ≤ Real.log (g.t (ℓ + 1)) / Real.log (g.t ℓ) ∧
        Real.log (g.t (ℓ + 1)) / Real.log (g.t ℓ) ≤ x + Real.log 2 / Real.log (g.t ℓ)) ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ g.IsEventuallyExact x := by
  sorry
