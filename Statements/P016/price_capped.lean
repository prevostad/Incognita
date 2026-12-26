/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CappedTransfer
public import Incognita.TransferBandits.SourceStrategy

/-! # P016, prop:price (ii): the price of a rate, for Capped-Transfer

[INC-P016, Proposition (prop:price), item (ii)]. Let `K ≥ 2`, `L ∈ (0, ∞)^K`, let `d` be one of the
four distances and fix a schedule. There are `u₀` and `C`, which depend only on `K` and on the
schedule, such that the following holds for all integers `T ≥ u ≥ u₀`, every source strategy and
every `(ν, ν') ∈ Θ`. If all the gaps of the suboptimal arms are at least
`sup_{t ≥ u} max(3 τ_t, 8 σ_t + 8/M_t)`, then every suboptimal arm `k` satisfies
`E[N_k(T)] ≤ u + C + 8 log T/(μ⋆ - μ_k)²`.

Form: the conventions are those of `Incognita.Statements.P016.capped_upper_bound`; `τ`, `σ` and `M`
are `S.margin`, `S.width` and `S.grid`. "Which depend only on `K` and on the schedule" is the order
of the quantifiers: `u₀` and `C` are chosen after `K` and `S`, before the set of the `K` arms, the
distance, the bounds, the horizon, the strategy and the instance. "At least the supremum over
`t ≥ u`" is "at least each term". The horizon is fixed, so the source strategy is one measurable
size map `N`, and the law of the game is `gameMeasure` (`sourceGame_toPriorData`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P016

/-- [INC-P016, Proposition `prop:price`(ii)] Uniformly over the instances of `Θ` whose gaps are at
least `max(3 τ_t, 8 σ_t + 8/M_t)` for every `t ≥ u`, and over the source strategies, Capped-Transfer
pulls a suboptimal arm `k` at most `u + C + 8 log T/(μ⋆ - μ_k)²` times on average, with `C`
depending only on `K` and on the schedule. -/
theorem price_capped {K : ℕ} (hK : 2 ≤ K) (S : CappedSchedule) :
    ∃ (u₀ : ℕ) (C : ℝ), ∀ {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
      [MeasurableSingletonClass α], Fintype.card α = K →
      ∀ {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ), (∀ k, 0 < L k) →
      ∀ T u : ℕ, u₀ ≤ u → u ≤ T → ∀ N : SourceSpace α → α → ℕ, Measurable N →
      ∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ unitClosedDriftClass 𝓕 L →
      (∀ k, (ν k)[id] < bestMean ν → ∀ t, u ≤ t →
        max (3 * S.margin t) (8 * S.width t + 8 / S.grid t) ≤ bestMean ν - (ν k)[id]) →
      ∀ k, (ν k)[id] < bestMean ν →
        ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν (cappedTransfer h𝓕 L S) T) ≤
          ENNReal.ofReal (u + C + 8 * Real.log T / (bestMean ν - (ν k)[id]) ^ 2) := by
  sorry

end Incognita.Statements.P016
