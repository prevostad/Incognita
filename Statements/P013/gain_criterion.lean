/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, prop:gain (a): when the source data help

[INC-P013, Proposition (prop:gain), item (a)]. Let `μ_a < μ⋆ < 1`. For every `c > 0`,
`D_a(c) < 1/𝒦_inf(ν_a, μ⋆)` if and only if `d(Q⋆_a, ν'_a) > L_a`; if `d(Q⋆_a, ν'_a) ≤ L_a`, then
`D_a(c) = 1/𝒦_inf(ν_a, μ⋆)` for every `c ≥ 0`; and `D_a(0) = 1/𝒦_inf(ν_a, μ⋆)` in all cases.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`, LMLExplore's
`unitIntervalLaws`), `l = L_a > 0` and `μ = μ⋆ > μ_a`, so the statement is about them. `K` names
`𝒦_inf(ν_a, μ⋆)`, LMLExplore's `kInfUpper` over `unitIntervalLaws`, which is in `(0, ∞)` by
lem:projection, so `K.toReal` is its value; `Q⋆_a` is any law `Q` with `m(Q) ≥ μ⋆` and
`KL(ν_a, Q) = K`, and by the same lemma there is exactly one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Proposition `prop:gain`(a)] The source data improve the constant exactly when
`d(Q⋆_a, ν'_a) > L_a`. -/
theorem gain_criterion {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ)
    {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hQμ : μ ≤ (Q : Measure ℝ)[id])
    (hQK : klDiv (P : Measure ℝ) Q = K) :
    (∀ c : ℝ, 0 < c → (unitDriftConstant 𝓕 l P P' μ c < 1 / K.toReal ↔ l < unitIpm 𝓕 Q P')) ∧
    (unitIpm 𝓕 Q P' ≤ l → ∀ c : ℝ, 0 ≤ c → unitDriftConstant 𝓕 l P P' μ c = 1 / K.toReal) ∧
    unitDriftConstant 𝓕 l P P' μ 0 = 1 / K.toReal := by
  sorry

end Incognita.Statements.P013
