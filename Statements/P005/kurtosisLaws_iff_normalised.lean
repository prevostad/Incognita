/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:G`(b): a law of bounded kurtosis is a normalised law up to location and scale

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:G`(b)] Let `κ > 1`. For every law `Q` and every `c ∈ ℝ`: `Q ∈ 𝓗_κ` and
`m(Q) = c` if and only if `τ_{c,s} Q ∈ 𝒢` for some `s > 0`; and then `s = σ(Q)` is such an `s`.

Differences of form with the paper:
* A law is a probability measure `Q` on `ℝ`; `𝓗_κ` is `kurtosisLaws κ`, `𝒢` is
  `normalisedKurtosisLaws κ`, `m(Q)` is `∫ x, id x ∂Q`, `σ(Q)` is `√(variance id Q)`, and
  `τ_{c,s} Q` is `Q.map (fun x ↦ (x - c) / s)`.
* "And then `s = σ(Q)` is such an `s`" is the implication from `Q ∈ 𝓗_κ` and `m(Q) = c` to
  `τ_{c,σ(Q)} Q ∈ 𝒢`. -/
theorem Incognita.Statements.P005.kurtosisLaws_iff_normalised {κ : ℝ} (hκ : 1 < κ)
    (Q : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure Q] (c : ℝ) :
    (Q ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧ ∫ x, id x ∂Q = c ↔
        ∃ s : ℝ, 0 < s ∧ Q.map (fun x ↦ (x - c) / s) ∈
          Incognita.StochasticBandits.normalisedKurtosisLaws κ) ∧
      (Q ∈ Incognita.StochasticBandits.kurtosisLaws κ → ∫ x, id x ∂Q = c →
        Q.map (fun x ↦ (x - c) / √(ProbabilityTheory.variance id Q)) ∈
          Incognita.StochasticBandits.normalisedKurtosisLaws κ) := by
  sorry
