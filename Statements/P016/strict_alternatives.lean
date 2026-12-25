/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P016, lem:perturb: strict alternatives for the closed class

[INC-P016, Lemma (lem:perturb)]. Let `(ν, ν') ∈ Θ` with `μ⋆ < 1`, let `a` be a suboptimal arm, and
let `Q, Q'` be laws on `[0, 1]` with `m(Q) ≥ μ⋆`, `d(Q, Q') ≤ L_a`, `KL(ν_a, Q) < ∞` and
`KL(ν'_a, Q') < ∞`. For every `η > 0` there are laws `Q̃, Q̃'` on `[0, 1]` with `m(Q̃) > μ⋆`,
`d(Q̃, Q̃') < L_a`, `KL(ν_a, Q̃) ≤ KL(ν_a, Q) + η` and `KL(ν'_a, Q̃') ≤ KL(ν'_a, Q') + η`.

Form: that of `Incognita.Statements.P013.strict_alternatives`. The arm enters only through
`P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`), `l = L_a > 0` and `μ = μ⋆ > μ_a`; `(ν, ν') ∈ Θ` enters
through `d(ν_a, ν'_a) ≤ L_a`. The divergences are in `[0, ∞]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P016

/-- [INC-P016, Lemma `lem:perturb`] The constraints of an alternative pair can be made strict at an
arbitrarily small cost. -/
theorem strict_alternatives {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    (hPP' : unitIpm 𝓕 P P' ≤ l) {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1)
    {Q Q' : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hQ' : Q' ∈ unitIntervalLaws)
    (hQμ : μ ≤ (Q : Measure ℝ)[id]) (hQQ' : unitIpm 𝓕 Q Q' ≤ l)
    (hKL : klDiv (P : Measure ℝ) Q < ∞) (hKL' : klDiv (P' : Measure ℝ) Q' < ∞) {η : ℝ}
    (hη : 0 < η) :
    ∃ Qt ∈ unitIntervalLaws, ∃ Qt' ∈ unitIntervalLaws,
      μ < (Qt : Measure ℝ)[id] ∧ unitIpm 𝓕 Qt Qt' < l ∧
      klDiv (P : Measure ℝ) Qt ≤ klDiv (P : Measure ℝ) Q + ENNReal.ofReal η ∧
      klDiv (P' : Measure ℝ) Qt' ≤ klDiv (P' : Measure ℝ) Q' + ENNReal.ofReal η := by
  sorry

end Incognita.Statements.P016
