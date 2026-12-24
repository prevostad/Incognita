/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, prop:splitting (a): the source-only exponent of total variation

[INC-P013, Proposition (prop:splitting), item (a)]. Let `d = TV`, `μ_a < μ⋆ < 1`, `L_a ∈ (0, 1)`,
`Λ_TV = inf {KL(ν'_a, Q') : (Q, Q') ∈ 𝒫², m(Q) ≥ μ⋆, TV(Q, Q') ≤ L_a}` and
`m^TV = inf_{t ∈ [0,1]} {(1 - t) L_a + ∫ max(y, t) dν'_a(y)}`. Then
`Λ_TV = lim_{x ↓ 0} J_a(x, 1) = sup_{t ∈ [0,1]} 𝒦_inf(ν'_a ∘ T_t⁻¹, μ⋆ - (1 - t) L_a)`, with
`T_t(y) = max(y, t)`; `Λ_TV > 0` if and only if `m^TV < μ⋆`; and, for every `c ≥ 0`, `D_a(c) = 0` if
and only if `c Λ_TV ≥ 1`.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`, LMLExplore's
`unitIntervalLaws`), `l = L_a` and `μ = μ⋆ > μ_a`, so the statement is about them. `Lam` names
`Λ_TV`, an infimum in `ℝ≥0∞` over `unitAltPairs`, and `mTV` names `m^TV`, a real infimum of values
bounded below by `0`. `𝒦_inf` is LMLExplore's `kInfUpper` over `unitIntervalLaws`. `c Λ_TV` is a
product in `ℝ≥0∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Proposition `prop:splitting`(a)] The source-only exponent `Λ_TV` is the limit of
`J_a(x, 1)` as `x ↓ 0` and a supremum of divergences `𝒦_inf` of clipped source laws; it is positive
exactly when `m^TV < μ⋆`, and `D_a(c) = 0` exactly when `c Λ_TV ≥ 1`. -/
theorem splitting_source_exponent {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {Lam : ℝ≥0∞}
    (hLam : Lam = ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2) {mTV : ℝ}
    (hmTV : mTV = ⨅ t : Set.Icc (0 : ℝ) 1,
      ((1 - (t : ℝ)) * l + ∫ y, max y (t : ℝ) ∂(P' : Measure ℝ))) :
    Tendsto (fun x : ℝ ↦ unitProgramme unitTvClass l P P' μ x 1) (𝓝[>] 0) (𝓝 Lam) ∧
    Lam = ⨆ t : Set.Icc (0 : ℝ) 1,
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
        (P'.map fun y ↦ max y (t : ℝ)) (μ - (1 - (t : ℝ)) * l) ∧
    (0 < Lam ↔ mTV < μ) ∧
    ∀ c : ℝ, 0 ≤ c → (unitDriftConstant unitTvClass l P P' μ c = 0 ↔
      1 ≤ ENNReal.ofReal c * Lam) := by
  sorry

end Incognita.Statements.P013
