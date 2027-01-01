/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftLevels

/-! # P019, `lem:levels`(v): the schedule of `Lift_0^Ψ` is admissible

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Lemma `lem:levels`(v)] Let `K ≥ 2`. The learner `Lift_0^Ψ` belongs to `𝓜_0` for every
guard `Ψ`. On every grid with limit `x`, its schedule is admissible, and
`limsup_t λ_t / log t ≤ x²`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* "For every guard `Ψ`" is: for every class `F` and every guard `Ψ` for `F`. The lemma uses no
  property of the guard.
* The `limsup` of `λ_t / log t` is over all the rounds `t`, in `ℝ≥0∞`.
* The schedule is `D = LiftSchedule.uninformed g g.doubling.ratio 0 1`, with `λ_t = D.level t`:
  `ε = 0` and the confidences are `1`.
  "Its schedule is admissible" is `D.IsSchedule g`, the first list of Definition `def:schedule`, and
  `D.IsAdmissible K β₀`, (S1)–(S3), where `β₀ ≥ 1` is the parameter of Definition `def:params`.
* The learner for imposed grids is the family `g ↦ liftZeroGuard e box β₀ Ψ g`, for any box: the
  lemma uses no property of the box. -/
theorem Incognita.Statements.P019.levels_zero_guard {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {Ψ : TwoSampleStatistic} (hΨ : IsGuard F Ψ) {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) :
    InfoModel (0 : ℕ∞) (liftZeroGuard e box β₀ Ψ) ∧
      ∀ x : ℝ, 1 ≤ x → ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) →
        (LiftSchedule.uninformed g g.doubling.ratio 0 1).IsSchedule g ∧
        (LiftSchedule.uninformed g g.doubling.ratio 0 1).IsAdmissible (Fintype.card α) β₀ ∧
        limsup (fun t : ℕ ↦ ENNReal.ofReal
          (((LiftSchedule.uninformed g g.doubling.ratio 0 1).level t : ℝ) / Real.log t)) atTop ≤
            ENNReal.ofReal (x ^ 2) := by
  sorry
