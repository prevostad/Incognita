/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftFailures

/-! # P019, `lem:plan`: planning

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped Finset

/-- [INC-P019, Lemma `lem:plan`] Let `a` be a sub-optimal arm. For `k` large, if `ô_{k-1}` and `ô_k`
are optimal and `ℬ³_j ∪ ℬ⁴_j` holds for no `j ∈ [i_{k-1}, A i_k]`, then
`n_a(t) ≤ m_{λ_t} (ξ̄_{λ_t} + 3)` for every `t ∈ (s_k, s_{k+1}]`.

The conventions are in the docstrings of `Incognita.Statements.P019.chain_law` and, for the runs of
`Lift`, of `Incognita.Statements.P019.service`. The setting is that of
`Incognita.Statements.P019.schedule_transfer`.
* `A` and `k₀` are constants of (S1) and (S2) for the admissible schedule `D`; the paper writes `α`
  for `A`.
* `B₄ j` is the event `ℬ⁴_j` of Definition `def:bad`. In the case (a) of Theorem `thm:schedule`
  there is no guard (`Ψ = 0` and `φ_k = 0`), and it is empty. In the cases (b) and (c) it is
  `Lift.guardFailure`, for constants `b c o` as in `Incognita.Statements.P019.gain_size`.
* "For `k` large" depends neither on the seeds and the stacks nor on the run. `ξ̄_j` is
  `Lift.maxExpectedCost box β₀ ν j a`. -/
theorem Incognita.Statements.P019.planning {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    (g : Grid (Fintype.card α)) (D : LiftSchedule) (hD : D.IsSchedule g)
    (hadm : D.IsAdmissible (Fintype.card α) β₀) {A k₀ : ℕ} (hA : 1 ≤ A) (hk₀ : 1 ≤ k₀)
    (hS : ∀ k, k₀ ≤ k →
      D.level (D.stop (k + 1)) ≤ A * D.testLevel k ∧
      Fintype.card α * Lift.maxSamples β₀ (D.level (D.stop (k + 1))) <
        #{t ∈ Finset.Ioc (D.stop k) (D.stop (k + 1)) | D.testLevel (k + 1) ≤ D.level t})
    (Ψ : TwoSampleStatistic) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ν ∈ productClass (fun _ ↦ F)) (B₄ : ℕ → Set (Lift.Seed α × (α → ℕ → ℝ)))
    (hΨ : (Ψ = 0 ∧ (∀ k, 1 ≤ k → D.conf k = 0) ∧ ∀ j, B₄ j = ∅) ∨
      (((IsGuard F Ψ ∧ Tendsto D.conf atTop (nhds 0)) ∨ IsStrongGuard F Ψ) ∧
        ∃ b : α → α → ℝ, (∀ c o, 0 < gap ν c → gap ν o = 0 → Ψ.Detects (ν c) (ν o) (b c o) ∧
          (IsStrongGuard F Ψ →
            LMLExplore.Bandits.dInf F (ν c) (⨆ i, (ν i)[id]) < ENNReal.ofReal (b c o))) ∧
          ∀ j, B₄ j = Lift.guardFailure box β₀ Ψ ν b j))
    {a : α} (ha : 0 < gap ν a) :
    ∀ᶠ k : ℕ in atTop, ∀ (u : Lift.Seed α) (X : α → ℕ → ℝ) (ω : ℕ → Round Unit α ℝ),
      (∀ n, IT.action n ω = Lift.next e box β₀ Ψ D u n (IT.hist n ω)) →
      (∀ n, IT.feedback n ω = X (IT.action n ω) (pullCount IT.action (IT.action n ω) n ω)) →
      ∀ N : ℕ → α → ℕ, (∀ k c, N k c = pullCount IT.action c (D.stop k) ω) →
        gap ν (Lift.leader e box β₀ u X (N (k - 1)) (D.testLevel (k - 1))) = 0 →
        gap ν (Lift.leader e box β₀ u X (N k) (D.testLevel k)) = 0 →
        (∀ j ∈ Set.Icc (D.testLevel (k - 1)) (A * D.testLevel k),
          (u, X) ∉ Lift.atypicalCost box β₀ ν j ∪ B₄ j) →
        ∀ t ∈ Set.Ioc (D.stop k) (D.stop (k + 1)),
          Lift.target e box β₀ Ψ u X (N k) (D.testLevel k) (D.conf k) (D.level t) a ≤
            Lift.numDuels β₀ (D.level t) * (Lift.maxExpectedCost box β₀ ν (D.level t) a + 3) := by
  sorry
