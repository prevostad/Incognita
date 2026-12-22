/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, lem:projection: the projection on the laws of mean at least `μ`

[INC-P013, Lemma (lem:projection)]. Let `P ∈ 𝒫` and `μ ∈ (m(P), 1)`. Then `𝒦_inf(P, μ) ∈ (0, ∞)`,
and there is exactly one law `Q⋆ ∈ 𝒫` with `m(Q⋆) ≥ μ` and `KL(P, Q⋆) = 𝒦_inf(P, μ)`; it has
`m(Q⋆) = μ`.

Form: `K` names `𝒦_inf(P, μ)`, LMLExplore's `kInfUpper` over `unitIntervalLaws` with the mean
`Q[id]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:projection`] For `m(P) < μ < 1`, `𝒦_inf(P, μ)` is positive and finite and
is attained by exactly one law of mean at least `μ`, whose mean is `μ`. -/
theorem projection {P : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) {μ : ℝ}
    (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ) :
    0 < K ∧ K < ∞ ∧ ∃ Q ∈ unitIntervalLaws, (Q : Measure ℝ)[id] = μ ∧ klDiv (P : Measure ℝ) Q = K ∧
      ∀ Q' ∈ unitIntervalLaws, μ ≤ (Q' : Measure ℝ)[id] → klDiv (P : Measure ℝ) Q' = K →
        Q' = Q := by
  sorry

end Incognita.Statements.P013
