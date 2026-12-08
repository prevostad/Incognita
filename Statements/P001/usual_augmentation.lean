/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import TauCeti.Probability.Process.Filtration.NullAugmentation

/-! # P001, `lem:g-UA`: usual augmentation of the canonical filtration

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-UA`] For a probability `Q` on `Ω`, let `(𝓕^Q_t)_{t ∈ [0, 1]}` be the
`Q`-completion of `(⋂_{s > t} 𝓕_s)_{t < 1}`, with `𝓕^Q_1` the `Q`-completion of `𝓕_1`. An
`(𝓕_t)`-adapted integrable process `M` with continuous paths is an `(𝓕_t, Q)`-martingale if and
only if it is an `(𝓕^Q_t, Q)`-martingale.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix); `Ω` is `LimitGame.Omega α` (the statement holds for every probability `Q` on
  `Omega α`, not only those carried by `C₀ × 𝒜`).
* The right-continuous modification `(⋂_{s > t} 𝓕_s)_{t < 1}` with `𝓕_1` at `t = 1` is Mathlib's
  `Filtration.rightCont` applied to `LimitGame.filtration α` (`rightCont_eq_of_not_isMax` for
  `t < 1`, `rightCont_eq_of_isMax` at `t = 1`).
* Its `Q`-completion is Tau Ceti's `Filtration.nullAugment Q`, which lives on Mathlib's completed
  measurable space `MeasureTheory.NullMeasurableSpace (Omega α) Q` (whose `MeasurableSpace`
  instance is definitionally `eventuallyMeasurableSpace _ (ae Q)`); the measure on the completed
  space is Mathlib's `Q.completion`.
* "Integrable" is `∀ t, Integrable (M t) Q`; "continuous paths" is
  `∀ ω, Continuous fun t ↦ M t ω`; "`(𝓕_t)`-adapted" is `Adapted (filtration α) M`. -/
theorem Incognita.Statements.P001.usual_augmentation
    {α : Type*} [Fintype α] [Nontrivial α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    [MeasureTheory.IsProbabilityMeasure Q]
    (M : unitInterval → Incognita.StochasticBandits.LimitGame.Omega α → ℝ)
    (hMa : MeasureTheory.Adapted (Incognita.StochasticBandits.LimitGame.filtration α) M)
    (hMi : ∀ t, MeasureTheory.Integrable (M t) Q)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) :
    MeasureTheory.Martingale M (Incognita.StochasticBandits.LimitGame.filtration α) Q ↔
      MeasureTheory.Martingale
        (Ω := MeasureTheory.NullMeasurableSpace (Incognita.StochasticBandits.LimitGame.Omega α) Q)
        M ((Incognita.StochasticBandits.LimitGame.filtration α).rightCont.nullAugment Q)
        Q.completion := by
  sorry
