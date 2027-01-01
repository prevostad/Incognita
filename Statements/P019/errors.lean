/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftFailures

/-! # P019, `lem:errors`: the errors of the tests are unlikely

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Lemma `lem:errors`] For `j` large, `ℙ(ℬ¹_j) ≤ K² e^{-3j/2}`,
`ℙ(ℬ²_j) ≤ K² e^{-(1 + η_j/4) j}` and `ℙ(ℬ³_j) ≤ e^{-j^{1/3}}`.

The conventions are in the docstring of `Incognita.Statements.P019.chain_law`. Here `F` is a class,
`box` a logarithmic box on `F`, and `ν` an instance of elements of `F` with `K ≥ 2` arms. The events
of Definition `def:bad` are `Lift.wrongVote`, `Lift.wrongVerdicts` and `Lift.atypicalCost`, sets of
pairs (seeds, stacks); the first one depends on the order `e` of the arms. -/
theorem Incognita.Statements.P019.errors {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) {box : Algorithm Unit (Fin 2) ℝ}
    (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ν ∈ productClass (fun _ ↦ F)) :
    ∀ᶠ j : ℕ in atTop,
      ((Lift.seedLaw α).prod (streamMeasure ν)).real
          {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.wrongVote e box β₀ ν j} ≤
        (Fintype.card α : ℝ) ^ 2 * Real.exp (-(3 * j / 2)) ∧
      ((Lift.seedLaw α).prod (streamMeasure ν)).real
          {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.wrongVerdicts box β₀ ν j} ≤
        (Fintype.card α : ℝ) ^ 2 * Real.exp (-((1 + Lift.eta β₀ j / 4) * j)) ∧
      ((Lift.seedLaw α).prod (streamMeasure ν)).real
          {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.atypicalCost box β₀ ν j} ≤
        Real.exp (-(j : ℝ) ^ (1 / 3 : ℝ)) := by
  sorry
