/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftLevels

/-! # P019, `lem:levels`(iii): the schedule of `Lift_0^{X,ε}` is admissible

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Lemma `lem:levels`(iii)] Let `K ≥ 2`, `ε > 0` and `X ≥ 1`. The learner `Lift_0^{X,ε}`
belongs to `𝓜_0`. On every grid with `limsup_ℓ x_ℓ ≤ X`, its schedule is admissible, and
`λ_t / log t → (1 + ε) X²` as `t → ∞`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* `limsup_ℓ x_ℓ ≤ X`, with `x_ℓ = g.ratio ℓ`, is taken in `EReal`, as in `longGridClass`; the lemma
  does not ask for long batches.
* The schedule is `D = LiftSchedule.uninformed g (fun _ ↦ X) ε 0`, with `λ_t = D.level t`, for
  `x̂_k = X`.
  "Its schedule is admissible" is `D.IsSchedule g`, the first list of Definition `def:schedule`, and
  `D.IsAdmissible K β₀`, (S1)–(S3), where `β₀ ≥ 1` is the parameter of Definition `def:params`.
* The learner for imposed grids is the family `g ↦ liftZeroFactor e box β₀ X ε g`, for any box: the
  lemma uses no property of the box. -/
theorem Incognita.Statements.P019.levels_zero_factor {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    {X : ℝ} (hX : 1 ≤ X) {ε : ℝ} (hε : 0 < ε) :
    InfoModel (0 : ℕ∞) (liftZeroFactor e box β₀ X ε) ∧
      ∀ g : Grid (Fintype.card α), limsup (fun ℓ ↦ (g.ratio ℓ : EReal)) atTop ≤ X →
        (LiftSchedule.uninformed g (fun _ ↦ X) ε 0).IsSchedule g ∧
        (LiftSchedule.uninformed g (fun _ ↦ X) ε 0).IsAdmissible (Fintype.card α) β₀ ∧
        Tendsto (fun t : ℕ ↦ ((LiftSchedule.uninformed g (fun _ ↦ X) ε 0).level t : ℝ) /
          Real.log t) atTop (nhds ((1 + ε) * X ^ 2)) := by
  sorry
