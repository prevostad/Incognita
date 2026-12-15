/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `prop:dual`(i), in the level: `𝒦(P, ·)` is non-decreasing and right-continuous

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Proposition `prop:dual`(i), monotonicity and right-continuity] Let `κ > 1`. For every
law `P`, `μ ↦ 𝒦(P, μ)` is non-decreasing and right-continuous.

Differences of form with the paper:
* A law is a probability measure `P` on `ℝ`; `𝒦(P, μ)` is LMLExplore's `dInf (kurtosisLaws κ) P μ`,
  in `ℝ≥0∞` with its order topology (the topology of `[0, ∞]`).
* Right-continuity is `ContinuousWithinAt` on `[μ, ∞)` at every `μ`.
* The formulas of the same item are the frozen statement
  `Incognita.Statements.P005.kinf_eq_normalised`. -/
theorem Incognita.Statements.P005.kinf_mono_rightContinuous {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] :
    Monotone (fun μ ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ) ∧
      ∀ μ : ℝ, ContinuousWithinAt
        (fun μ' ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ')
        (Set.Ici μ) μ := by
  sorry
