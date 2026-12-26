/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CappedTransferEvents
public import Incognita.TransferBandits.UnitStacks
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P016, lem:cap-opt: what a pull tells

[INC-P016, Lemma (lem:cap-opt)]. In the setting of thm:tight, with `Δ_k = μ⋆ - μ_k` and
`b_a = β(ν'_a, L_a)`, there is a `t₀ ≥ max(K, 3)`, which does not depend on `T` nor on the source
strategy, such that, for every `t ≥ t₀`, the following holds on `𝒢_t`.
(a) Some optimal arm is not dropped at round `t`.
(b) If `𝓛_t` does not hold and `A_{t+1} = k` is suboptimal, then `U_k(t) ≥ μ⋆ - σ_t` and
`N_k(t) ≤ 8 log t / Δ_k²`.
(c) If `A_{t+1} = a`, `b_a ≤ μ⋆` and `N'_a(T) ≥ g(t) log t`, then `N_i(t) ≤ 32 log t / τ_t²` for
every optimal arm `i`.

Form. The claims are on one path. As in `Incognita.Statements.P013.suboptimal_arm_count`, they are
stated for every rounding seed `w`, every point `ω'` of the source space with stacks in `[0, 1]` and
the section `alg` of `seededCapped h𝓕 L S w` at the source data of `ω'` (it exists:
`exists_algorithm_section`), almost surely in LML's array model `arrayMeasure ν`, where `ω.2 j k` is
the paper's `X_{k,j+1}`. It is almost sure because the learner pulls the prescribed arms, and the
rewards are in `[0, 1]`, only almost surely. The stacks of `ω'` are in `[0, 1]` almost surely
(`ae_mem_unitSourceSpace`). The paper's `A_{t+1}` is the action of the round `t` (0-based), and the
state after `t` rounds is `(sourceData N ω', histPairs (hist alg ω t))`. The learner does not use
the horizon, which enters only through the sizes: `N` is `N'(T)`, any measurable size map, and "not
depending on `T` nor on the source strategy" is the order of the quantifiers. `𝒢_t`, `𝓛_t`, `U_k(t)`
and "dropped" are `TypicalSamples`, `HasLowOptimalIndex`, `cappedIndex` and `IsDropped`.
`[DecidableEq α]` is needed by LML's array model.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits.ArrayModel Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P016

/-- [INC-P016, Lemma `lem:cap-opt`(a); Lemma `lem:cap-opt`(b); Lemma `lem:cap-opt`(c)] From some
round on, uniformly in the horizon and in the source sizes, when the samples are typical: some
optimal arm is not dropped; a suboptimal arm pulled while no optimal index is low has a high index
and few pulls; and if the suboptimal arm `a` has a ceiling at most `μ⋆` and a large source and is
pulled, then every optimal arm has few pulls. -/
theorem pull_consequences {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν) :
    ∃ t₀ : ℕ, max (Fintype.card α) 3 ≤ t₀ ∧
      ∀ N : SourceSpace α → α → ℕ, Measurable N → ∀ ω' ∈ unitSourceSpace α,
      ∀ (w : RoundingSeed α) (alg : Algorithm Unit α ℝ),
      (∀ n (x : Fin n → α × ℝ), alg.policy n (pairsHist x, ()) =
        (seededCapped h𝓕 L S w).policy n (sourceData N ω', x)) →
      ∀ᵐ ω ∂(arrayMeasure ν), ∀ t : ℕ, t₀ ≤ t → TypicalSamples S.rate ν ν' t ω.2 ω'.2 →
        let x : Source α × (Fin t → α × ℝ) := (sourceData N ω', histPairs (hist alg ω t))
        (∃ i, (ν i)[id] = bestMean ν ∧ ¬ IsDropped 𝓕 L S.rate S.margin x i) ∧
        (¬ HasLowOptimalIndex 𝓕 L S ν w t x →
          ∀ k, action alg t ω = k → (ν k)[id] < bestMean ν →
            ((bestMean ν - S.width t : ℝ) : EReal) ≤ cappedIndex 𝓕 L S w t x k ∧
            (onlineCount k x.2 : ℝ) ≤ 8 * Real.log t / (bestMean ν - (ν k)[id]) ^ 2) ∧
        (action alg t ω = a → unitCeiling 𝓕 (L a) (ν' a) ≤ bestMean ν →
          S.rate t * Real.log t ≤ N ω' a →
          ∀ i, (ν i)[id] = bestMean ν →
            (onlineCount i x.2 : ℝ) ≤ 32 * Real.log t / S.margin t ^ 2) := by
  sorry

end Incognita.Statements.P016
