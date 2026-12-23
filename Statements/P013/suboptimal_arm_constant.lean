/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RoundedTransfer

/-! # P013, lem:sub-sched (b): the suboptimal arm and the constant `D_a`

[INC-P013, Lemma (lem:sub-sched), item (b)]. In the setting of thm:refined and thm:fast, with an arm
`a` such that `μ_a < μ⋆`, assume `μ⋆ < 1` and let `γ > 0`. There is
`ε₀ ∈ (0, min (1, μ⋆ - μ_a))` such that, for every `ε ∈ (0, ε₀)` and every sequence of source sizes
`N'(T)`, possibly random,
`E 𝓑_T ≤ E[D_a(N'_a(T) / log T)] log T + 2 γ log T + o(log T)`.

Form. The setting, the source sizes and the conventions are those of
`Incognita.Statements.P013.refined_upper_bound`. `E 𝓑_T` is the expectation of `highPullCount` at
the level `μ⋆ - ε`, under the law of the seed `w` and, given `w`, the law of the game of
`seededTransfer 𝓕 L M δ w`. The term `o(log T)` is written: for every `κ > 0`, eventually
`E 𝓑_T ≤ E[D_a(N'_a(T) / log T)] log T + (2 γ + κ) log T`. It may depend on `ε` and on the sizes, as
in the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:sub-sched`(b)] If `μ⋆ < 1`, for `ε` small enough and all random source
sizes, `E 𝓑_T ≤ E[D_a(N'_a(T) / log T)] log T + 2 γ log T + o(log T)`. -/
theorem suboptimal_arm_constant {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    {M : ℕ → ℕ} {δ : ℕ → ℝ} (hM : IsRoundedSchedule M δ) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hμ : bestMean ν < 1) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (min 1 (bestMean ν - (ν a)[id])), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∀ N' : ℕ → SourceSpace α → α → ℕ, (∀ T, Measurable (N' T)) → ∀ κ : ℝ, 0 < κ →
      ∀ᶠ T : ℕ in atTop,
        ∫⁻ w, ∫⁻ x, (highPullCount 𝓕 L M δ w a (bestMean ν - ε) x : ℝ≥0∞)
          ∂(gameMeasure ν' (N' T) ν (seededTransfer 𝓕 L M δ w) T) ∂(seedMeasure α) ≤
        (∫⁻ ω, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a ((N' T ω a : ℝ) / Real.log T))
          ∂(sourceMeasure ν')) * ENNReal.ofReal (Real.log T) +
        ENNReal.ofReal ((2 * γ + κ) * Real.log T) := by
  sorry

end Incognita.Statements.P013
