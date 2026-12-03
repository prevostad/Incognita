/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid

/-! # P006, `lem:grid`(i): the batch ends grow at least linearly

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Lemma `lem:grid`(i)] For every grid `g`, `t_ℓ ≥ t_1 + ℓ - 1` for every `ℓ ≥ 1`; in
particular `t_ℓ → ∞`.

Differences of form with the paper:
* A grid is a `Grid K` (`t 0 = 0`, `t` strictly increasing, `max 2 K ≤ t 1`), for any number of
  arms `K`: the paper's grids for `K` arms. The subtraction `t 1 + ℓ - 1` is in `ℕ` and exact for
  `ℓ ≥ 1`. -/
theorem Incognita.Statements.P006.grid_t_ge {K : ℕ} (g : Incognita.BatchedBandits.Grid K) :
    (∀ ℓ, 1 ≤ ℓ → g.t 1 + ℓ - 1 ≤ g.t ℓ) ∧ Filter.Tendsto g.t Filter.atTop Filter.atTop := by
  sorry
