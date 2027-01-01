/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Lift

/-! # P019, `lem:service`: what a period provides

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Incognita.BatchedBandits

open scoped Finset

/-- [INC-P019, Lemma `lem:service`] Let `k ≥ k₀`. There is a round `t ∈ (s_k, s_{k+1}]` with
`λ_t ≥ i_{k+1}` and `N_c(s_{k+1}) ≥ n_c(t)` for every arm `c`. Consequently:
(i) the leader `ô_k` and every arm that is not rejected at `s_k` belong to `𝒲_{k+1}`;
(ii) `N_c(s_{k+1}) ≥ 2 m_{i_{k+1}}` for every arm `c`.

The conventions are in the docstring of `Incognita.Statements.P019.chain_law`. Those on the runs of
`Lift`, common to `service`, `wrong_leader` and `planning`:
* The claim holds for all seeds `u` and stacks `X`. The run of `Lift` is a trajectory `ω`: at every
  round `n` (the paper's `n + 1`), `hact` says that the arm is that of `Lift.next`, and `hrew` that
  the reward is the first element of the stack of this arm not yet read. There is exactly one such
  `ω`. `N k c` is `N_c(s_k)`.
* `𝒲_k`, `ô_k`, the rejections and the targets are `Lift.wellSampled`, `Lift.leader`,
  `Lift.IsRejected` and `Lift.target` for the stacks `X` and the counts `N k`, as in Definition
  `def:lift`. `Lift.next` computes them on the observed part of `X` completed by `0`; the results
  are the same (modelling decision 11 of the paper's `blueprint.md`).
* `A` (the paper's `α`) and `k₀` are constants of (S1) and (S2) (`hS`). (S3) is not needed, nor any
  property of the box and of the statistic `Ψ`, which is `0` for a learner without a guard. -/
theorem Incognita.Statements.P019.service {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    (Ψ : TwoSampleStatistic) (g : Grid (Fintype.card α)) (D : LiftSchedule) (hD : D.IsSchedule g)
    {A k₀ : ℕ} (hA : 1 ≤ A) (hk₀ : 1 ≤ k₀)
    (hS : ∀ k, k₀ ≤ k →
      D.level (D.stop (k + 1)) ≤ A * D.testLevel k ∧
      Fintype.card α * Lift.maxSamples β₀ (D.level (D.stop (k + 1))) <
        #{t ∈ Finset.Ioc (D.stop k) (D.stop (k + 1)) | D.testLevel (k + 1) ≤ D.level t})
    (u : Lift.Seed α) (X : α → ℕ → ℝ) (ω : ℕ → Round Unit α ℝ)
    (hact : ∀ n, IT.action n ω = Lift.next e box β₀ Ψ D u n (IT.hist n ω))
    (hrew : ∀ n, IT.feedback n ω = X (IT.action n ω) (pullCount IT.action (IT.action n ω) n ω))
    {N : ℕ → α → ℕ} (hN : ∀ k c, N k c = pullCount IT.action c (D.stop k) ω) {k : ℕ}
    (hk : k₀ ≤ k) :
    (∃ t ∈ Set.Ioc (D.stop k) (D.stop (k + 1)), D.testLevel (k + 1) ≤ D.level t ∧
      ∀ c, Lift.target e box β₀ Ψ u X (N k) (D.testLevel k) (D.conf k) (D.level t) c ≤
        N (k + 1) c) ∧
    Lift.leader e box β₀ u X (N k) (D.testLevel k) ∈
      Lift.wellSampled β₀ (N (k + 1)) (D.testLevel (k + 1)) ∧
    (∀ c, ¬ Lift.IsRejected e box β₀ Ψ u X (N k) (D.testLevel k) (D.conf k) c →
      c ∈ Lift.wellSampled β₀ (N (k + 1)) (D.testLevel (k + 1))) ∧
    ∀ c, 2 * Lift.numDuels β₀ (D.testLevel (k + 1)) ≤ N (k + 1) c := by
  sorry
