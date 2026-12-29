/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.EvidenceSchedule
public import Incognita.TransferBandits.StructuredGame

/-! # P018, `lem:source`, first claim: the evidence of the source data is a prior evidence -/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:source`, first claim] Let the sizes be size rules and `T ≥ T_0`. For
every schedule, the evidence of the source data is a prior evidence.

Form: `IsPriorEvidence` is (G1)–(G3) at the horizon `T`, for the laws of the source data under the
parameters `ϑ`; the evidence is computed with the cells of level `h_T` and at most `m_T` samples
of each source. -/
theorem source_prior_evidence {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {ρ : ℕ → SourceSpace ι → ι → ℕ}
    (hρ : IsSourceStrategy ρ) (S : Schedule α) {T : ℕ} (hT : S.start ≤ T) :
    IsPriorEvidence (M.sourcePrior ρ T) (M.sourceEvidence (S.level T) (S.maxPulls T)) := by
  sorry

end Incognita.Statements.P018
