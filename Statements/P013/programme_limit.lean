/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitGridConstant

/-! # P013, lem:J-limit: limit of the programmes

[INC-P013, Lemma (lem:J-limit)]. For all `x, c ≥ 0`, `J^(M)_a(x, c) → J_a(x, c)` as `M → ∞`.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`, LMLExplore's
`unitIntervalLaws`), `l = L_a > 0` and `μ = μ⋆ > μ_a`, so the statement is about them. A best mean
satisfies `μ ≤ 1`. `μ_a < μ⋆` is the standing hypothesis of the section of the lemma. The limit is
in `ℝ≥0∞`, the value `∞` included. `J^(M)_a` is `unitGridProgramme`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:J-limit`] The programme on the grid `S_M` tends to the programme on
`[0, 1]` as `M → ∞`. -/
theorem programme_limit {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ ≤ 1)
    {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    Tendsto (fun M : ℕ ↦ unitGridProgramme M 𝓕 l P P' μ x c) atTop
      (𝓝 (unitProgramme 𝓕 l P P' μ x c)) := by
  sorry

end Incognita.Statements.P013
