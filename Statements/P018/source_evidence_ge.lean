/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.EvidenceSchedule
public import Incognita.TransferBandits.StructuredGame

/-! # P018, `lem:source`, second claim: the evidence of the source data on the good event -/

@[expose] public section

open Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:source`, second claim] Let the schedule be slow and `θ ∈ Θ`. For
`T ≥ T_0`, on `Ω_T`, for every `ϑ ∈ Θ`, `𝔾_T(ϑ) ≥ (∑_j (c_{T,j} ∧ w_T) κ'_j(θ, ϑ) - s_T) log T`,
where `s_T = |𝒥| (3 + 2 κ̄) / w_T²` tends to `0`. This bound holds for arbitrary sizes.

Form: the inequality holds at every point `ω` of the source space whose stacks satisfy the
condition of `Ω_T` on the sources, and for every size map `N`, a size rule or not; the source data
are `sourceData N ω`. The sum and `log T` are in `[0, ∞]`, and `s_T log T` is subtracted in
`[-∞, ∞]`. The number `κ̄` is `divergenceBound`, finite by `lem:cont`, so its `toReal` is exact.
-/
theorem source_evidence_ge {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {S : Schedule α} (hS : M.IsSlowSchedule S)
    (θ : Θ) {s : ℕ → ℝ} (hs : ∀ T : ℕ, s T =
      Fintype.card ι * (3 + 2 * M.divergenceBound.toReal) / S.width T ^ 2) :
    Tendsto s atTop (𝓝 0) ∧
      ∀ T : ℕ, S.start ≤ T → ∀ (N : SourceSpace ι → ι → ℕ) (ω : SourceSpace ι),
        ω.2 ∈ goodStacks (M.source θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T) →
        ∀ ϑ, (((∑ j, min (sizeRatio T (sourceData N ω) j) (ENNReal.ofReal (S.width T)) *
              M.sourceKL j θ ϑ) * ENNReal.ofReal (Real.log T) : ℝ≥0∞) : EReal) -
            ((s T * Real.log T : ℝ) : EReal) ≤
          M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData N ω) ϑ := by
  sorry

end Incognita.Statements.P018
