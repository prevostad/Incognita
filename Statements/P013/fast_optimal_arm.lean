/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RoundedTransfer

/-! # P013, thm:fast: the optimal arm with the exploration bonus

[INC-P013, Theorem (thm:fast), last claim]. For every `ψ` as in def:fast-schedule and every
`ε ∈ (0, 1]`, there is a constant `C`, depending only on `ε`, `ψ` and
`g = L_{i⋆} - d(ν_{i⋆}, ν'_{i⋆})`, such that, in the setting of the theorem, for every `T ≥ 3` and
every sequence of source sizes, possibly random,
`∑_{t=K}^{T-1} P(U_{i⋆}(t) < μ⋆ - ε) ≤ C (1 + log log T)`.

Form. The setting is that of `Incognita.Statements.P013.refined_upper_bound`. "Depending only on" is
the order of the quantifiers: `C` is chosen after `ψ`, `ε` and `g > 0`, before the arms, the
distance, the bounds, the instance, the schedule and the sizes. The sum of the probabilities is the
expectation of `lowIndexCount` (`𝒜_T`), under the law of the seed `w` and, given `w`, the law of the
game of `seededTransfer 𝓕 L M (bonusRate ψ M) w`. The horizon is fixed, so that the sizes are one
measurable size map `N`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P013

/-- [INC-P013, Theorem `thm:fast`, last claim] With the exploration bonus, the expected number of
rounds at which the index of the optimal arm is below `μ⋆ - ε` is at most `C (1 + log log T)`, with
`C` depending only on `ε`, `ψ` and the margin of the optimal arm. -/
theorem fast_optimal_arm {ψ : ℕ → ℝ} (hψ : IsBonus ψ) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {g : ℝ}
    (hg : 0 < g) :
    ∃ C : ℝ, ∀ {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
      [MeasurableSingletonClass α], 2 ≤ Fintype.card α → ∀ 𝓕 ∈ unitDistanceClasses,
      ∀ L : α → ℝ, (∀ k, 0 < L k) → ∀ ν ∈ unitBandits α, ∀ ν' ∈ unitBandits α,
      ∀ i : α, (ν i)[id] = bestMean ν → L i - unitIpm 𝓕 (ν i) (ν' i) = g →
      ∀ M : ℕ → ℕ, IsFastGridSchedule ψ M → ∀ T : ℕ, 3 ≤ T →
      ∀ N : SourceSpace α → α → ℕ, Measurable N →
      ∫⁻ w, ∫⁻ x, (lowIndexCount 𝓕 L M (bonusRate ψ M) w i (bestMean ν - ε) x : ℝ≥0∞)
        ∂(gameMeasure ν' N ν (seededTransfer 𝓕 L M (bonusRate ψ M) w) T) ∂(seedMeasure α) ≤
      ENNReal.ofReal (C * (1 + Real.log (Real.log T))) := by
  sorry

end Incognita.Statements.P013
