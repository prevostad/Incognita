/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid
public import LeanMachineLearning.SequentialLearning.FiniteActions

/-! # P000, `lem:distinct`: distinct counts

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:distinct`(i), (ii)] For a batch `j ≥ 2` let
`n_j(a) = N_a(t_j) - N_a(t_(j-1))`.
(i) If `N_a(t_1) ≥ 1`, then for `g ≥ 0` and a property `Q` of integers,
`∑_{j=2}^L g(N_a(t_(j-1))) 1(Q(N_a(t_(j-1))), n_j(a) > 0) ≤ ∑_{n=1}^{t_L} g(n) 1(Q(n))`.
(ii) If `N_a(t_j) ≤ M_x` for every `j ∈ [2, L]` such that `P(j)` holds and `n_j(a) > 0`, then
`∑_{j=2}^L n_j(a) 1(P(j)) ≤ M_x`.

Differences of form with the paper:
* The counts are those of one run: any sequence of actions `A : ℕ → Ω → α` and outcome `ω`, with
  LML's `Learning.pullCount A a t ω`, the number of rounds `s < t` with `A s ω = a`. The grid is
  `g : Incognita.BatchedBandits.Grid K` [INC-P006]. Rounds are numbered from `0`; the count at a
  batch end, `N_a(t_j)`, is `pullCount A a (g.t j) ω` in both numberings. The lemma is a property
  of the sequence of counts of the run, so it is stated for every sequence of actions (the run of
  any batched learner on any outcome is one).
* `g`, `Q`, `P` and `M_x` are `G : ℕ → ℝ` (nonnegative), `Q P : ℕ → Prop` (with decidability
  instances to write the indicators as `if … then … else 0`) and `M : ℝ`; the sums `∑_{j=2}^L` and
  `∑_{n=1}^{t_L}` are over `Finset.Icc 2 L` and `Finset.Icc 1 (g.t L)`; `n_j(a) > 0` is
  `N_a(t_(j-1)) < N_a(t_j)`, and `n_j(a)` in (ii) is the real difference of the counts.
* (ii) assumes `M ≥ 0`, which the paper leaves implicit (`M_x` bounds counts): without it the
  claim fails when no `j ∈ [2, L]` has `P(j)` and `n_j(a) > 0` (the sum is then `0`) and
  `M_x < 0`. -/
theorem Incognita.Statements.P000.distinct_counts {α Ω : Type*} [DecidableEq α] {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) (A : ℕ → Ω → α) (a : α) (ω : Ω) (L : ℕ) :
    (1 ≤ Learning.pullCount A a (g.t 1) ω → ∀ (G : ℕ → ℝ), (∀ n, 0 ≤ G n) →
        ∀ (Q : ℕ → Prop) [DecidablePred Q],
          ∑ j ∈ Finset.Icc 2 L,
              (if Q (Learning.pullCount A a (g.t (j - 1)) ω) ∧
                  Learning.pullCount A a (g.t (j - 1)) ω < Learning.pullCount A a (g.t j) ω
                then G (Learning.pullCount A a (g.t (j - 1)) ω) else 0) ≤
            ∑ n ∈ Finset.Icc 1 (g.t L), if Q n then G n else 0) ∧
      ∀ (P : ℕ → Prop) [DecidablePred P] (M : ℝ), 0 ≤ M →
        (∀ j ∈ Finset.Icc 2 L, P j →
          Learning.pullCount A a (g.t (j - 1)) ω < Learning.pullCount A a (g.t j) ω →
          (Learning.pullCount A a (g.t j) ω : ℝ) ≤ M) →
        ∑ j ∈ Finset.Icc 2 L,
            (if P j then ((Learning.pullCount A a (g.t j) ω : ℝ) -
              Learning.pullCount A a (g.t (j - 1)) ω) else 0) ≤ M := by
  sorry
