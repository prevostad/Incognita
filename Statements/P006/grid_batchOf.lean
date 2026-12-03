/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid

/-! # P006, `lem:grid`(ii): every round is in exactly one batch

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Lemma `lem:grid`(ii)] For every grid `g`: every round `t ≥ 1` belongs to exactly one
batch, namely `b(t)`, and `t_{b(t)-1} < t ≤ t_{b(t)}`; moreover `b(t_ℓ) = ℓ`, `b` is
nondecreasing, and `b(t) = 1` if and only if `t ≤ t_1`.

Differences of form with the paper:
* Rounds are numbered from `0` (the paper's paragraph "Rounds numbered from zero"): the paper's
  round `t ≥ 1` is the round `n = t - 1 ≥ 0`, batch `ℓ ≥ 1` is the set of rounds
  `t (ℓ - 1) ≤ n < t ℓ`, and `b(t)` is `g.batchOf n` (`min {ℓ ≥ 1 | n < t ℓ}`). So
  `t_{b(t)-1} < t ≤ t_{b(t)}` reads `t (b - 1) ≤ n < t b`; `b(t_ℓ) = ℓ` reads
  `batchOf (t ℓ - 1) = ℓ` (the paper's round `t_ℓ` is the round `t ℓ - 1`, `ℓ ≥ 1`); `t ≤ t_1`
  reads `n < t 1`.
* "Exactly one batch, namely `b(t)`" is the first conjunct: for `ℓ ≥ 1`, the round `n` is in batch
  `ℓ` if and only if `ℓ = batchOf n`; the second records `1 ≤ batchOf n`, implicit in the paper.
* A grid is a `Grid K`, for any number of arms `K`. -/
theorem Incognita.Statements.P006.grid_batchOf {K : ℕ} (g : Incognita.BatchedBandits.Grid K) :
    (∀ n ℓ, 1 ≤ ℓ → (g.t (ℓ - 1) ≤ n ∧ n < g.t ℓ ↔ g.batchOf n = ℓ)) ∧
      (∀ n, 1 ≤ g.batchOf n ∧ g.t (g.batchOf n - 1) ≤ n ∧ n < g.t (g.batchOf n)) ∧
      (∀ ℓ, 1 ≤ ℓ → g.batchOf (g.t ℓ - 1) = ℓ) ∧
      Monotone g.batchOf ∧
      (∀ n, g.batchOf n = 1 ↔ n < g.t 1) := by
  sorry
