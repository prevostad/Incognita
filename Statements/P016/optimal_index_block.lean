/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CappedTransferEvents

/-! # P016, lem:opt: the index of the optimal arms

[INC-P016, Lemma (lem:opt)]. In the setting of thm:tight, for `t ≥ K` let `𝓛_t` be the event that
`U_i(t) < μ⋆ - σ_t` for some optimal arm `i`, where `U_i(t) = U_i(t, L_i + σ_t)`. There is a
`j₀ ≥ 2`, which does not depend on `T` nor on the source strategy, such that, for every `j ≥ j₀`,
`P(⋃_{2^j ≤ t < 2^{j+1}, t ≥ K} 𝓛_t) ≤ K / (2^j (j log 2)²)`.

Form: `𝓛_t` is `HasLowOptimalIndex`, read on the rounding seed `w`, the source data and the first
`t` rounds. The probability is that of the seed and, given the seed, of the game of
`seededCapped h𝓕 L S w`, as in `Incognita.Statements.P013.fast_optimal_arm`; the mixture of these
games is the game of Capped-Transfer (`lintegral_gameMeasure_cappedTransfer`). The union is over the
rounds of a game of `T` rounds, for every `T`: the whole block when `T ≥ 2^{j+1} - 1`. "Not
depending on `T` nor on the source strategy" is the order of the quantifiers; for a fixed `T` the
strategy is one measurable size map `N`, here arbitrary, so the sizes may also be those of another
horizon. The arm `a` of the setting plays no role.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P016

/-- [INC-P016, Lemma `lem:opt`] On the closed class `Θ`, uniformly in the horizon and in the source
sizes, the probability that the index of an optimal arm is below `μ⋆ - σ_t` at some round `t ≥ K` of
the block `2^j ≤ t < 2^{j+1}` is at most `K / (2^j (j log 2)²)` for `j` large. -/
theorem optimal_index_block {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) :
    ∃ j₀ : ℕ, 2 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j →
      ∀ (T : ℕ) (N : SourceSpace α → α → ℕ), Measurable N →
        ∫⁻ w, gameMeasure ν' N ν (seededCapped h𝓕 L S w) T
            {x | ∃ (t : ℕ) (ht : t ≤ T), 2 ^ j ≤ t ∧ t < 2 ^ (j + 1) ∧ Fintype.card α ≤ t ∧
              HasLowOptimalIndex 𝓕 L S ν w t (x.1, Fin.take t ht x.2)} ∂(seedMeasure α) ≤
          ENNReal.ofReal (Fintype.card α / (2 ^ j * (j * Real.log 2) ^ 2)) := by
  sorry

end Incognita.Statements.P016
