/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftFailures

/-! # P019, `lem:gain`(ii): the failures of the guard are rare

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Lemma `lem:gain`(ii)] Suppose that there is a guard, as in case (b) or (c) of Theorem
`thm:schedule`. For every integer `A ≥ 1`, `∑_{j ≥ 1} V_{A j} ℙ(ℬ⁴_j) < ∞`.

The conventions are in the docstring of `Incognita.Statements.P019.chain_law`, and those on the
constants `b c o` of `ℬ⁴_j` in the docstring of `Incognita.Statements.P019.gain_size`.
* The claim does not involve the schedule, so the two cases reduce to "`Ψ` is a guard for `F`".
* `Summable` is convergence of the series of nonnegative terms; its term `j = 0` plays no role. -/
theorem Incognita.Statements.P019.gain_summable {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box)
    {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) (Ψ : TwoSampleStatistic) (hΨ : IsGuard F Ψ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) (b : α → α → ℝ)
    (hb : ∀ c o, 0 < gap ν c → gap ν o = 0 → Ψ.Detects (ν c) (ν o) (b c o) ∧
      (IsStrongGuard F Ψ →
        LMLExplore.Bandits.dInf F (ν c) (⨆ i, (ν i)[id]) < ENNReal.ofReal (b c o))) {A : ℕ}
    (hA : 1 ≤ A) :
    Summable fun j : ℕ ↦ (Lift.maxSamples β₀ (A * j) : ℝ) *
      ((Lift.seedLaw α).prod (streamMeasure ν)).real
        {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.guardFailure box β₀ Ψ ν b j} := by
  sorry
