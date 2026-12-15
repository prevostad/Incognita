/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:strict`(a): the strict and the non-strict information functions coincide

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:strict`(a)] Let `κ > 1`. For every law `P` and `μ ∈ ℝ`,
`𝒦(P, μ) = 𝒦^≥(P, μ)`; hence `μ ↦ 𝒦(P, μ)` is non-decreasing and right-continuous.

Differences of form with the paper:
* A law is a probability measure `P` on `ℝ`; `𝒦(P, μ)` is LMLExplore's `dInf (kurtosisLaws κ) P μ`,
  in `ℝ≥0∞` with its order topology, and `𝒦^≥(P, μ)` is written out,
  `⨅ Q ∈ {Q ∈ 𝓗_κ | μ ≤ m(Q)}, KL(P, Q)` with `m(Q) = ∫ x, id x ∂Q` and Mathlib's `klDiv`.
* Right-continuity is `ContinuousWithinAt` on `[μ, ∞)` at every `μ`. -/
theorem Incognita.Statements.P005.kinf_eq_kinf_ge {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] :
    (∀ μ : ℝ, LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ =
        ⨅ Q ∈ {Q | Q ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧ μ ≤ ∫ x, id x ∂Q},
          InformationTheory.klDiv P Q) ∧
      Monotone (fun μ ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ) ∧
      ∀ μ : ℝ, ContinuousWithinAt
        (fun μ' ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ')
        (Set.Ici μ) μ := by
  sorry
