/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.EvidenceSchedule

/-! # P018, `lem:schedule`: slow schedules exist -/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:schedule`] There is a slow schedule that depends only on the model.

Form: the schedule is chosen after the model `M` and before anything else (parameter, sizes,
horizon), which is what "depends only on the model" says. -/
theorem slow_schedule {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) :
    ∃ S : Schedule α, M.IsSlowSchedule S := by
  sorry

end Incognita.Statements.P018
