/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, lem:tv-max-mean: the maximum mean in a total-variation ball

[INC-P013, Lemma (lem:tv-max-mean)]. For every law `Q'` on `[0, 1]` and `L ∈ [0, 1]`,
`sup {m(Q) : Q ∈ 𝒫, TV(Q, Q') ≤ L} = inf_{t ∈ [0,1]} {(1 - t) L + ∫ max(y, t) dQ'(y)}`, and the
supremum is attained.

Form: "the supremum is attained and equals the infimum" is `IsGreatest`. The infimum is a real
`iInf` over the subtype `[0, 1]`, nonempty, of values bounded below by `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:tv-max-mean`] The largest mean of a law within total variation `L` of `Q'`
is attained, and is an infimum over the clipping levels `t ∈ [0, 1]`. -/
theorem tv_max_mean {Q' : ProbabilityMeasure ℝ} (hQ' : Q' ∈ unitIntervalLaws) {L : ℝ}
    (hL : L ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest ((fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ)[id]) ''
        {Q ∈ unitIntervalLaws | unitIpm unitTvClass Q Q' ≤ L})
      (⨅ t : Set.Icc (0 : ℝ) 1, ((1 - (t : ℝ)) * L + ∫ y, max y (t : ℝ) ∂(Q' : Measure ℝ))) := by
  sorry

end Incognita.Statements.P013
