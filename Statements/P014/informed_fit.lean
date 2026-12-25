/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadBound
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # P014, `lem:informed`: the levels of the informed learners fit the grid

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:informed`] Let `ν ∈ 𝒫` with a sub-optimal arm. (i) If
`limsup_ℓ x_ℓ < ∞` and `B_ℓ / log t_ℓ → ∞`, then `TA₃` satisfies Assumption `ass:level` for some `X`
and some `i₀`. (ii) If `X ≥ 1` and `g ∈ 𝒢_X`, then `TA₂^X` satisfies Assumption `ass:level` with
`X + 1` in place of `X`, for some `i₀`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
The setting is that of `Incognita.Statements.P014.explicit_bound`.
* `TA₃` and `TA₂^X` run `TwoAhead` with the levels `g.levelThree` and `g.levelTwo X` and the nets
  `Grid.informedNet` of these levels (`ta3`, `ta2`). The conditions of Definition `def:algo` on the
  levels and the nets, which are not in Assumption `ass:level`, hold for both
  (`Incognita.P014.isInput_levelThree`, `Incognita.P014.isInput_levelTwo`).
* The hypotheses of (i) are written as in `Incognita.Statements.P014.main_upper`. `𝒢_X` is
  `gridClass K X`. The side conditions `X ≥ 1` and `i₀ ≥ 1` of the assumption are in the
  conclusions. -/
theorem Incognita.Statements.P014.informed_fit {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a) :
    ((∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) →
      Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop →
      ∃ X : ℝ, 1 ≤ X ∧ ∃ i₀, 1 ≤ i₀ ∧
        TwoAhead.LevelFits g g.levelThree (g.informedNet g.levelThree) (minGap ν) X i₀) ∧
    ∀ X : ℝ, 1 ≤ X → g ∈ gridClass (Fintype.card α) X →
      ∃ i₀, 1 ≤ i₀ ∧ TwoAhead.LevelFits g (g.levelTwo X) (g.informedNet (g.levelTwo X))
        (minGap ν) (X + 1) i₀ := by
  sorry
