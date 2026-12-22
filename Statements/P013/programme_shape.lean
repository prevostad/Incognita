/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, lem:D-limit: from the programme to the constant

[INC-P013, Lemma (lem:D-limit)]. For an arm with `μ_a < μ⋆` and `c ≥ 0`, `x ↦ J_a(x, c)` is either
`+∞` on `(0, ∞)` or finite, concave, nondecreasing and strictly increasing on `(0, ∞)`; in both
cases `D_a(c) < ∞` and `J_a(x, c) > 1` for every `x > D_a(c)`.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`, LMLExplore's
`unitIntervalLaws`), `l = L_a > 0` and `μ = μ⋆ > μ_a`, so the statement is about them. A best mean
satisfies `μ ≤ 1`. `J_a` is in `ℝ≥0∞`; concavity is that of its real values. "Nondecreasing" is part
of `StrictMonoOn`. `D_a(c)` is a real infimum, so `D_a(c) < ∞` is written as the nonemptiness of the
set `{x > 0 : J_a(x, c) ≥ 1}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:D-limit`] `J_a(·, c)` is infinite on `(0, ∞)`, or finite, concave and
strictly increasing there; `D_a(c)` is finite, and `J_a(·, c) > 1` beyond it. -/
theorem programme_shape {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) :
    ((∀ x : ℝ, 0 < x → unitProgramme 𝓕 l P P' μ x c = ∞) ∨
      ((∀ x : ℝ, 0 < x → unitProgramme 𝓕 l P P' μ x c < ∞) ∧
        ConcaveOn ℝ (Set.Ioi 0) (fun x ↦ (unitProgramme 𝓕 l P P' μ x c).toReal) ∧
        StrictMonoOn (fun x ↦ unitProgramme 𝓕 l P P' μ x c) (Set.Ioi 0))) ∧
    {x : ℝ | 0 < x ∧ 1 ≤ unitProgramme 𝓕 l P P' μ x c}.Nonempty ∧
    ∀ x : ℝ, unitDriftConstant 𝓕 l P P' μ c < x → 1 < unitProgramme 𝓕 l P P' μ x c := by
  sorry

end Incognita.Statements.P013
