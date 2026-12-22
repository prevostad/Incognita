/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, prop:gain (c): comparison with the mean gap

[INC-P013, Proposition (prop:gain), item (c)]. Let `μ_a < μ⋆ < 1` and `μ'_a = m(ν'_a)`. Then
`d(Q⋆_a, ν'_a) ≥ |μ⋆ - μ'_a|`, with equality for the mean gap. So if the source data help for the
mean gap with bound `L_a` (that is, `|μ⋆ - μ'_a| > L_a`), they help for each of the four distances
with the same bound.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`, LMLExplore's
`unitIntervalLaws`), `l = L_a > 0` and `μ = μ⋆ > μ_a`, so the statement is about them. `K` names
`𝒦_inf(ν_a, μ⋆)`, LMLExplore's `kInfUpper` over `unitIntervalLaws`, which is in `(0, ∞)` by
lem:projection, so `K.toReal` is its value; `Q⋆_a` is any law `Q` with `m(Q) ≥ μ⋆` and
`KL(ν_a, Q) = K`, and by the same lemma there is exactly one. "The source data help" is
`D_a(c) < 1/𝒦_inf(ν_a, μ⋆)` for every `c > 0`, the left side of the criterion of item (a). The
distance is quantified in the conclusion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Proposition `prop:gain`(c)] `d(Q⋆_a, ν'_a) ≥ |μ⋆ - μ'_a|`, with equality for the mean
gap: source data that help for the mean gap help for the four distances. -/
theorem gain_mean_comparison {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ)
    {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hQμ : μ ≤ (Q : Measure ℝ)[id])
    (hQK : klDiv (P : Measure ℝ) Q = K) :
    (∀ 𝓕 ∈ unitDistanceClasses, |μ - (P' : Measure ℝ)[id]| ≤ unitIpm 𝓕 Q P') ∧
    unitIpm unitMeanClass Q P' = |μ - (P' : Measure ℝ)[id]| ∧
    (l < |μ - (P' : Measure ℝ)[id]| → ∀ 𝓕 ∈ unitDistanceClasses, ∀ c : ℝ, 0 < c →
      unitDriftConstant 𝓕 l P P' μ c < 1 / K.toReal) := by
  sorry

end Incognita.Statements.P013
