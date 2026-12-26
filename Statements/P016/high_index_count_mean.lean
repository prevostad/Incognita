/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CappedTransferEvents
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P016, lem:sub (b): the expected number of rounds where the index is high

[INC-P016, Lemma (lem:sub), item (b)]. In the setting of thm:tight, let `Σ_T` be the count of
`Incognita.Statements.P016.high_index_count`. For every `γ > 0` there is a sequence `θ_T → 0` such
that, for every source strategy and every event `𝓔` determined by `U'` and the source stacks,
`E[Σ_T 𝟙_𝓔] ≤ E[D_a(N'_a(T)/log T) 𝟙_𝓔] log T + (2γ + θ_T) log T` for every `T ≥ 3`.

Form. `Σ_T` reads the rounding seed `w`, the source space `ω'` and the target stacks `X`, which are
independent, so its expectation is an iterated integral over `seedMeasure α`, `sourceMeasure ν'` and
`Bandits.streamMeasure ν`. The event `𝓔` is a measurable set of the source space, and an expectation
with its indicator is an integral over it. The sequence `θ` is chosen after the instance and `γ`,
before the horizon, the sizes and `𝓔`; for a fixed `T` the strategy is one measurable size map `N`.
Expectations are in `[0, ∞]`, and `ENNReal.ofReal` loses nothing: a sequence `θ` can be replaced by
its positive part.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P016

/-- [INC-P016, Lemma `lem:sub`(b)] On every event of the source, the expectation of `Σ_T` is at most
that of `D_a(N'_a(T)/log T) log T`, up to `(2γ + θ_T) log T` with `θ_T → 0` uniformly in the source
sizes and in the event. -/
theorem high_index_count_mean {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν) {γ : ℝ} (hγ : 0 < γ) :
    ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 0) ∧
      ∀ T : ℕ, 3 ≤ T → ∀ N : SourceSpace α → α → ℕ, Measurable N →
      ∀ E : Set (SourceSpace α), MeasurableSet E →
        ∫⁻ w, ∫⁻ ω' in E, ∫⁻ X, (enlargedSubCount 𝓕 (L a) (bestMean ν) S T (w.2 a)
            (fun j ↦ X j a) (N ω' a) (w.1 a) (ω'.2 a) : ℝ≥0∞)
          ∂(Bandits.streamMeasure ν) ∂(sourceMeasure ν') ∂(seedMeasure α) ≤
        (∫⁻ ω' in E, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (N ω' a / Real.log T))
          ∂(sourceMeasure ν')) * ENNReal.ofReal (Real.log T) +
        ENNReal.ofReal ((2 * γ + θ T) * Real.log T) := by
  sorry

end Incognita.Statements.P016
