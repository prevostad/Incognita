/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftLevels

/-! # P019, `thm:schedule`: the transfer along an admissible schedule

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Theorem `thm:schedule`] Let `F` be a class, `box` a logarithmic box on `F` and `D` an
admissible schedule on a grid `g`. Suppose that one of the following holds:
(a) there is no guard, and `φ_k = 0` for every `k`;
(b) `Ψ` is a guard for `F` and `φ_k → 0`;
(c) `Ψ` is a strong guard for `F`.
Then, for every instance `ν` of elements of `F` and every sub-optimal arm `a`, the learner `Lift`
with the schedule `D` satisfies `limsup_t E_ν[N_a(t)] / λ_t ≤ C_a`, where `t` runs over all the
rounds.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* The schedule is `D : LiftSchedule`, with `λ_t = D.level t`, `i_k = D.testLevel k` and
  `φ_k = D.conf k`. `D.IsSchedule g` is the first list of Definition `def:schedule`, and
  `D.IsAdmissible K β₀` is (S1)–(S3), where `β₀ ≥ 1`, the parameter of Definition `def:params`,
  enters through `V_j`.
* `lift` has an argument for the guard. "There is no guard" is the value `Ψ = 0` of this argument,
  which `lift` does not read when the confidences are `0`. -/
theorem Incognita.Statements.P019.schedule_transfer {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    (g : Grid (Fintype.card α)) (D : LiftSchedule) (hD : D.IsSchedule g)
    (hadm : D.IsAdmissible (Fintype.card α) β₀) (Ψ : TwoSampleStatistic)
    (hΨ : (Ψ = 0 ∧ ∀ k, 1 ≤ k → D.conf k = 0) ∨ (IsGuard F Ψ ∧ Tendsto D.conf atTop (nhds 0)) ∨
      IsStrongGuard F Ψ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) {a : α}
    (ha : 0 < gap ν a) :
    limsup (fun t : ℕ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a t ω : ℝ)
      ∂(trajMeasure (lift e box β₀ Ψ D) (Environment.bandit ν))) / D.level t)) atTop ≤
        boxConstant box ν a := by
  sorry
