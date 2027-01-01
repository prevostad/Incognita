/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftFailures

/-! # P019, `lem:leader`: a wrong leader has a cause

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Incognita.BatchedBandits

open scoped Finset

/-- [INC-P019, Lemma `lem:leader`] Let `k ≥ k₀ + 1`. If the leader `ô_k` is sub-optimal, then
`ℬ¹_{i_k} ∪ ℬ¹_{i_{k-1}} ∪ ℛ_{k-1}` holds.

The conventions are in the docstrings of `Incognita.Statements.P019.chain_law` and, for the runs of
`Lift`, of `Incognita.Statements.P019.service`. The events of Definition `def:bad` are
`Lift.wrongVote` and `Lift.wrongRejection`, at the seeds and the stacks of the run. The instance `ν`
enters only through the means of its laws, which say which arms are optimal. -/
theorem Incognita.Statements.P019.wrong_leader {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    (Ψ : TwoSampleStatistic) (g : Grid (Fintype.card α)) (D : LiftSchedule) (hD : D.IsSchedule g)
    {A k₀ : ℕ} (hA : 1 ≤ A) (hk₀ : 1 ≤ k₀)
    (hS : ∀ k, k₀ ≤ k →
      D.level (D.stop (k + 1)) ≤ A * D.testLevel k ∧
      Fintype.card α * Lift.maxSamples β₀ (D.level (D.stop (k + 1))) <
        #{t ∈ Finset.Ioc (D.stop k) (D.stop (k + 1)) | D.testLevel (k + 1) ≤ D.level t})
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (u : Lift.Seed α) (X : α → ℕ → ℝ)
    (ω : ℕ → Round Unit α ℝ)
    (hact : ∀ n, IT.action n ω = Lift.next e box β₀ Ψ D u n (IT.hist n ω))
    (hrew : ∀ n, IT.feedback n ω = X (IT.action n ω) (pullCount IT.action (IT.action n ω) n ω))
    {N : ℕ → α → ℕ} (hN : ∀ k c, N k c = pullCount IT.action c (D.stop k) ω) {k : ℕ}
    (hk : k₀ + 1 ≤ k) :
    0 < gap ν (Lift.leader e box β₀ u X (N k) (D.testLevel k)) →
      (u, X) ∈ Lift.wrongVote e box β₀ ν (D.testLevel k) ∪
        Lift.wrongVote e box β₀ ν (D.testLevel (k - 1)) ∪
        Lift.wrongRejection box β₀ Ψ ν (D.testLevel (k - 1)) (D.conf (k - 1)) := by
  sorry
