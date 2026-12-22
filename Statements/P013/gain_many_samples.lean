/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, prop:gain (b): many source samples

[INC-P013, Proposition (prop:gain), item (b)]. Let `μ_a < μ⋆ < 1` and
`𝒦^∞_a = inf {KL(ν_a, Q) : Q ∈ 𝒫, m(Q) ≥ μ⋆, d(Q, ν'_a) ≤ L_a}`. Then `D_a(c) ≥ 1/𝒦^∞_a` for every
`c ≥ 0`, and `D_a(c) → 1/𝒦^∞_a` as `c → ∞`, with `1/∞ = 0`.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`, LMLExplore's
`unitIntervalLaws`), `l = L_a > 0` and `μ = μ⋆ > μ_a`, so the statement is about them. `Kinfty`
names `𝒦^∞_a`, LMLExplore's `kInfUpper` over the laws of `[0, 1]` within `L_a` of `ν'_a`. The claims
are in `ℝ≥0∞`, where `∞⁻¹ = 0`; `D_a(c) ≥ 0`, so `ENNReal.ofReal` loses nothing, and
`𝒦^∞_a ≥ 𝒦_inf(ν_a, μ⋆) > 0`, so `(𝒦^∞_a)⁻¹` is finite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Proposition `prop:gain`(b)] `D_a(c)` is at least `1/𝒦^∞_a`, and tends to it as
`c → ∞`. -/
theorem gain_many_samples {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {Kinfty : ℝ≥0∞}
    (hK : Kinfty = kInfUpper ProbabilityMeasure.toMeasure
      {Q ∈ unitIntervalLaws | unitIpm 𝓕 Q P' ≤ l} (fun Q ↦ (Q : Measure ℝ)[id]) P μ) :
    (∀ c : ℝ, 0 ≤ c → Kinfty⁻¹ ≤ ENNReal.ofReal (unitDriftConstant 𝓕 l P P' μ c)) ∧
    Tendsto (fun c : ℝ ↦ ENNReal.ofReal (unitDriftConstant 𝓕 l P P' μ c)) atTop (𝓝 Kinfty⁻¹) := by
  sorry

end Incognita.Statements.P013
