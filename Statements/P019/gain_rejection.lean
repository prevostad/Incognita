/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftFailures

/-! # P019, `lem:gain`(iii): the guard makes the wrong rejections less likely

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Lemma `lem:gain`(iii)] Suppose that there is a guard, as in case (b) or (c) of
Theorem `thm:schedule`. There are `η ∈ (0, 1/4]` and `C₁ < ∞`, which depend on `ν` and `Ψ` only,
such that for `k` large, with `j = i_k`, `ℙ(ℛ_k) ≤ C₁ exp(-(1 + η φ_k + η_j/4) j)`.

The conventions are in the docstring of `Incognita.Statements.P019.chain_law`.
* `η` and `C₁` are chosen before the box, `β₀`, the grid and the schedule; "for `k` large" is after
  them. The two cases have "`Ψ` is a guard" in common: what distinguishes them, `φ_k → 0` or "`Ψ` is
  strong", is a hypothesis on the schedule.
* `ℛ_k` is `Lift.wrongRejection` at the level `i_k` and the confidence `φ_k`. -/
theorem Incognita.Statements.P019.gain_rejection {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (Ψ : TwoSampleStatistic) (hΨ : IsGuard F Ψ) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) :
    ∃ η C₁ : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ box : Algorithm Unit (Fin 2) ℝ, IsLogarithmicBox F box →
      ∀ β₀ : ℝ, 1 ≤ β₀ → ∀ (g : Grid (Fintype.card α)) (D : LiftSchedule), D.IsSchedule g →
        D.IsAdmissible (Fintype.card α) β₀ →
          Tendsto D.conf atTop (nhds 0) ∨ IsStrongGuard F Ψ →
            ∀ᶠ k : ℕ in atTop, ((Lift.seedLaw α).prod (streamMeasure ν)).real
                {p | (p.1, fun a i ↦ p.2 i a) ∈
                  Lift.wrongRejection box β₀ Ψ ν (D.testLevel k) (D.conf k)} ≤
              C₁ * Real.exp (-((1 + η * D.conf k + Lift.eta β₀ (D.testLevel k) / 4) *
                D.testLevel k)) := by
  sorry
