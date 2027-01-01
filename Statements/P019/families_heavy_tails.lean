/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box
public import Incognita.StochasticBandits.FirstOrderIndices

/-! # P019, `cor:families`(d): KL_inf-UCB is an optimal box for heavy tails

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Corollary `cor:families`(d), with its sentence "In each case"] Let `γ > 0` and
`D > 0`, and let `F` be the class of the laws `P` with `∫ |y|^{1+γ} P(dy) ≤ D` and mean smaller than
`D^{1/(1+γ)}`.
1. For all `P, Q ∈ F` with `m(P) < m(Q)`, the pair `(P, m(Q))` is regular in `F`.
2. The policy of [AJK21] is an optimal box on `F`. In particular there is an optimal box.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* The laws with `∫ |y|^{1+γ} P(dy) ≤ D` are `momentLaws γ D`, where the integral is in `[0, ∞]`.
* The policy KL_inf-UCB of [AJK21, Algorithm 1], with batches of one sample (`η̃ = 0`), is the index
  policy for `kinfIndex` on the class `momentLaws γ D`, without the condition on the mean. Its index
  is `sup {μ : N_a 𝒦_inf(P̂_a, μ) ≤ g}` with `g = log t + 2 log log t + 2 log(1 + N_a) + 1`. There
  `t` is the number of the round to play, counted from `1`: it is `n + 1` at the round `n` of LML.
  This level is P005's `klucbKurtThreshold`, which replaces `t` by `max(t, 3)`; with two arms,
  `t ≥ 3` once each arm has been pulled.
* [AJK21] defines `𝒦_inf` by the laws of mean at least `μ`, and `dInf` by those of mean larger than
  `μ`: the supremum is the same (see `kinfIndex`).
* An arm not pulled yet has the index `∞`, so that each arm is pulled once first. Ties are
  arbitrary: the claim is for every learner that follows the index, and it says that there is
  one. -/
theorem Incognita.Statements.P019.families_heavy_tails {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    (∀ P ∈ {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))},
      ∀ Q ∈ {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))}, P[id] < Q[id] →
        IsRegularPair {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))} P Q[id]) ∧
    (∃ box : Algorithm Unit (Fin 2) ℝ, IsIndexPolicy box
      (kinfIndex (momentLaws γ D) fun n N ↦ klucbKurtThreshold (n + 1) N)) ∧
    ∀ box : Algorithm Unit (Fin 2) ℝ, IsIndexPolicy box
      (kinfIndex (momentLaws γ D) fun n N ↦ klucbKurtThreshold (n + 1) N) →
        IsOptimalBox {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))} box := by
  sorry
