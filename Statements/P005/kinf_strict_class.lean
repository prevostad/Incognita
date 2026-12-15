/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:strict`(b): the class of kurtosis less than `κ` has the same information function

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:strict`(b)] Let `κ > 1`. For every law `P` and `μ ∈ ℝ`,
`𝒦_inf(P, μ; 𝓗_κ^<) = 𝒦(P, μ)`.

Differences of form with the paper:
* A law is a probability measure `P` on `ℝ`; `𝓗_κ^<` is written
  `{Q ∈ kurtosisLaws κ | kurtosis Q < κ}` (decision 1 of `blueprint.md`); `𝒦_inf(P, μ; 𝒟)` is
  LMLExplore's `dInf 𝒟 P μ`, and `𝒦(P, μ)` is `dInf (kurtosisLaws κ) P μ`, in `ℝ≥0∞`. -/
theorem Incognita.Statements.P005.kinf_strict_class {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] (μ : ℝ) :
    LMLExplore.Bandits.dInf {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
        Incognita.StochasticBandits.kurtosis Q < κ} P μ =
      LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ := by
  sorry
