/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftLevels

/-! # P019, `lem:levels`(i): the schedule of `Lift_3` is admissible

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Lemma `lem:levels`(i)] Let `K ≥ 2`. The learner `Lift_3` belongs to `𝓜_3`. On every
grid with bounded ratios and long batches, its schedule is admissible, and `λ_{t_ℓ} = ⌈log t_{ℓ+2}⌉`
for every `ℓ ≥ 1`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* The schedule is `D = LiftSchedule.threeEnds g`, with `λ_t = D.level t`.
  "Its schedule is admissible" is `D.IsSchedule g`, the first list of Definition `def:schedule`, and
  `D.IsAdmissible K β₀`, (S1)–(S3), where `β₀ ≥ 1` is the parameter of Definition `def:params`.
* The learner for imposed grids is the family `g ↦ liftThree e box β₀ g`, for any box: the
  lemma uses no property of the box. -/
theorem Incognita.Statements.P019.levels_three {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) :
    InfoModel (3 : ℕ∞) (liftThree e box β₀) ∧
      ∀ g : Grid (Fintype.card α), (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) → g.HasLongBatches →
        (LiftSchedule.threeEnds g).IsSchedule g ∧
        (LiftSchedule.threeEnds g).IsAdmissible (Fintype.card α) β₀ ∧
        ∀ ℓ, 1 ≤ ℓ → (LiftSchedule.threeEnds g).level (g.t ℓ) = ⌈Real.log (g.t (ℓ + 2))⌉₊ := by
  sorry
