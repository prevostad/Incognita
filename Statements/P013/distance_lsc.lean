/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, lem:lsc-d: weak lower semicontinuity of the distances

[INC-P013, Lemma (lem:lsc-d)]. For each of the four distances, if `P_n → P` and `Q_n → Q` weakly in
`𝒫`, then `d(P, Q) ≤ liminf_n d(P_n, Q_n)`.

Form: "for each of the four distances" is `∀ 𝓕 ∈ unitDistanceClasses`; weak convergence is that of
Mathlib's `ProbabilityMeasure ℝ`. The `liminf` is a real one, of a sequence with values in `[0, 1]`,
so it is not a junk value.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:lsc-d`] Each of the four distances is weakly lower semicontinuous on the
laws of `[0, 1]`. -/
theorem distance_lsc {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {Pn Qn : ℕ → ProbabilityMeasure ℝ} {P Q : ProbabilityMeasure ℝ}
    (hPn : ∀ n, Pn n ∈ unitIntervalLaws) (hQn : ∀ n, Qn n ∈ unitIntervalLaws)
    (hP : P ∈ unitIntervalLaws) (hQ : Q ∈ unitIntervalLaws)
    (hPlim : Tendsto Pn atTop (𝓝 P)) (hQlim : Tendsto Qn atTop (𝓝 Q)) :
    unitIpm 𝓕 P Q ≤ liminf (fun n ↦ unitIpm 𝓕 (Pn n) (Qn n)) atTop := by
  sorry

end Incognita.Statements.P013
