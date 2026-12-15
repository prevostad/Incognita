/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:G`(d): invariance of `𝒦` under the affine maps

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:G`(d)] Let `κ > 1`. For every law `P`, `c ∈ ℝ`, `s > 0` and `μ ∈ ℝ`, with
`P'` the image of `P` under `x ↦ c + s x`, `𝒦(P', c + s μ) = 𝒦(P, μ)`.

Differences of form with the paper:
* A law is a probability measure `P` on `ℝ`; `P'` is `P.map (fun x ↦ c + s * x)`.
* `𝒦(P, μ)` is LMLExplore's `dInf (kurtosisLaws κ) P μ`, in `ℝ≥0∞`. -/
theorem Incognita.Statements.P005.kinf_affine {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] (c s : ℝ) (hs : 0 < s)
    (μ : ℝ) :
    LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
        (P.map fun x ↦ c + s * x) (c + s * μ) =
      LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ := by
  sorry
