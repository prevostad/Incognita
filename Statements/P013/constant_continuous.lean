/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, lem:D-cont: continuity of the constant in the source ratio

[INC-P013, Lemma (lem:D-cont)]. If `μ_a < μ⋆ < 1`, then `c ↦ D_a(c)` is continuous and nonincreasing
on `[0, ∞)`.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`, LMLExplore's
`unitIntervalLaws`), `l = L_a > 0` and `μ = μ⋆ > μ_a`, so the statement is about them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:D-cont`] For `μ_a < μ⋆ < 1`, `c ↦ D_a(c)` is continuous and nonincreasing
on `[0, ∞)`. -/
theorem constant_continuous {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) :
    ContinuousOn (fun c ↦ unitDriftConstant 𝓕 l P P' μ c) (Set.Ici 0) ∧
      AntitoneOn (fun c ↦ unitDriftConstant 𝓕 l P P' μ c) (Set.Ici 0) := by
  sorry

end Incognita.Statements.P013
