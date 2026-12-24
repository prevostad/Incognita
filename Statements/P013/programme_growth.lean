/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, lem:growth: growth of the programme

[INC-P013, Lemma (lem:growth)]. For an arm with `μ_a < μ⋆`, `c ≥ 0` and `J_a(·, c)` finite on
`(0, ∞)`, every `x > D_a(c)` satisfies `J_a(x, c) ≥ 1 + (x - D_a(c)) 𝒦_inf(ν_a, μ⋆)`.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`, LMLExplore's
`unitIntervalLaws`), `l = L_a > 0` and `μ = μ⋆ > μ_a`, so the statement is about them. A best mean
satisfies `μ ≤ 1`. The inequality is in `ℝ≥0∞`; `𝒦_inf` is LMLExplore's `kInfUpper` over
`unitIntervalLaws`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:growth`] Beyond `D_a(c)`, the programme grows at least linearly, with
slope `𝒦_inf(ν_a, μ⋆)`. -/
theorem programme_growth {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (hfin : ∀ x : ℝ, 0 < x → unitProgramme 𝓕 l P P' μ x c < ∞)
    {x : ℝ} (hx : unitDriftConstant 𝓕 l P P' μ c < x) :
    1 + ENNReal.ofReal (x - unitDriftConstant 𝓕 l P P' μ c) *
        kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ ≤
      unitProgramme 𝓕 l P P' μ x c := by
  sorry

end Incognita.Statements.P013
