/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitGridConstant

/-! # P013, lem:J-order: order of the programmes

[INC-P013, Lemma (lem:J-order)]. For all `x, c ≥ 0`, every `M ≥ 1` and every multiple `M'` of `M`,
`J^(M)_a(x, c) ≤ J^(M')_a(x, c) ≤ J_a(x, c)`.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`, LMLExplore's
`unitIntervalLaws`), `l = L_a > 0` and `μ = μ⋆ > μ_a`, so the statement is about them. A best mean
satisfies `μ ≤ 1`. `μ_a < μ⋆` is the standing hypothesis of the section of the lemma ("we fix the
instance and the arm `a` with `μ_a < μ⋆`"). `J^(M)_a` is `unitGridProgramme`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:J-order`] The programme increases when the grid is refined, and is at most
the programme on `[0, 1]`. -/
theorem programme_order {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ ≤ 1)
    {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) {M M' : ℕ} (hM : 1 ≤ M) (hM' : 1 ≤ M') (hdvd : M ∣ M') :
    unitGridProgramme M 𝓕 l P P' μ x c ≤ unitGridProgramme M' 𝓕 l P P' μ x c ∧
      unitGridProgramme M' 𝓕 l P P' μ x c ≤ unitProgramme 𝓕 l P P' μ x c := by
  sorry

end Incognita.Statements.P013
