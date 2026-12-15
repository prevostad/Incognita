/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:repr`: `𝒦^≥` and `𝒦` as infima over the location and the scale

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:repr`] Let `κ > 1`. For every law `P` and every `μ ∈ ℝ`,
`𝒦^≥(P, μ) = inf_{c ≥ μ, s > 0} 𝒦_𝒢(τ_{c,s} P)` and `𝒦(P, μ) = inf_{c > μ, s > 0} 𝒦_𝒢(τ_{c,s} P)`.

Differences of form with the paper:
* A law is a probability measure `P` on `ℝ`; `𝒦(P, μ)` is LMLExplore's `dInf (kurtosisLaws κ) P μ`
  (in `ℝ≥0∞`), and `𝒦^≥(P, μ)` is written out, `⨅ Q ∈ {Q ∈ 𝓗_κ | μ ≤ m(Q)}, KL(P, Q)` with
  `m(Q) = ∫ x, id x ∂Q` and Mathlib's `klDiv` (decision 2 of `blueprint.md`).
* `𝒦_𝒢` is `normalisedKinf κ`; `τ_{c,s} P` is `P.map (fun x ↦ (x - c) / s)`; the infima over `c`
  and `s` are iterated `⨅` in `ℝ≥0∞`. -/
theorem Incognita.Statements.P005.kinf_repr {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] (μ : ℝ) :
    ⨅ Q ∈ {Q | Q ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧ μ ≤ ∫ x, id x ∂Q},
          InformationTheory.klDiv P Q =
        ⨅ c ∈ Set.Ici μ, ⨅ s ∈ Set.Ioi (0 : ℝ),
          Incognita.StochasticBandits.normalisedKinf κ (P.map fun x ↦ (x - c) / s) ∧
      LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ =
        ⨅ c ∈ Set.Ioi μ, ⨅ s ∈ Set.Ioi (0 : ℝ),
          Incognita.StochasticBandits.normalisedKinf κ (P.map fun x ↦ (x - c) / s) := by
  sorry
