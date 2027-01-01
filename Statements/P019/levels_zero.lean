/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftLevels

/-! # P019, `lem:levels`(iv): the schedule of `Lift_0^ε` is admissible

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Lemma `lem:levels`(iv)] Let `K ≥ 2` and `ε > 0`. The learner `Lift_0^ε` belongs to
`𝓜_0`. On every grid with limit `x`, its schedule is admissible, and
`limsup_t λ_t / log t ≤ (1 + ε) x²`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* The `limsup` of `λ_t / log t` is over all the rounds `t`, in `ℝ≥0∞`.
* The schedule is `D = LiftSchedule.uninformed g g.doubling.ratio ε 0`, with `λ_t = D.level t`,
  for `x̂_k = g.doubling.ratio k`.
  "Its schedule is admissible" is `D.IsSchedule g`, the first list of Definition `def:schedule`, and
  `D.IsAdmissible K β₀`, (S1)–(S3), where `β₀ ≥ 1` is the parameter of Definition `def:params`.
* The learner for imposed grids is the family `g ↦ liftZero e box β₀ ε g`, for any box: the
  lemma uses no property of the box. -/
theorem Incognita.Statements.P019.levels_zero {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    {ε : ℝ} (hε : 0 < ε) :
    InfoModel (0 : ℕ∞) (liftZero e box β₀ ε) ∧
      ∀ x : ℝ, 1 ≤ x → ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) →
        (LiftSchedule.uninformed g g.doubling.ratio ε 0).IsSchedule g ∧
        (LiftSchedule.uninformed g g.doubling.ratio ε 0).IsAdmissible (Fintype.card α) β₀ ∧
        limsup (fun t : ℕ ↦ ENNReal.ofReal
          (((LiftSchedule.uninformed g g.doubling.ratio ε 0).level t : ℝ) / Real.log t)) atTop ≤
            ENNReal.ofReal ((1 + ε) * x ^ 2) := by
  sorry
