/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RoundedTransfer
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P013, lem:sub-sched (a): the suboptimal arm and its rounded empirical laws

[INC-P013, Lemma (lem:sub-sched), item (a)]. In the setting of thm:refined and thm:fast, with an arm
`a` such that `μ_a < μ⋆`, let `ε ∈ (0, 1]` with `ε < μ⋆ - μ_a`, let `δ̄_t` be the rate of the
learner (`δ_t` or `δ⁺_t`), and `𝓑⁰_T = ∑_{s=1}^T 𝟙(∃ m ≥ M_s, s 𝒦_inf(ν̂^m_{a,s}, μ⋆ - ε) ≤ δ̄_T)`.
Then `𝓑_T ≤ 𝓑⁰_T`; `𝒦_ε = 𝒦_inf(ν_a, μ⋆ - ε) ∈ (0, ∞)`; and for every `ξ ∈ (0, 𝒦_ε)` there are
`ϱ_ξ ∈ (0, 1]` and `T₁`, not depending on the source sizes, such that
`E 𝓑⁰_T ≤ δ̄_T / (𝒦_ε - ξ) + 128 / ϱ_ξ³` for every `T ≥ T₁`.

Form. The setting is that of `Incognita.Statements.P013.refined_upper_bound`. The first inequality
is pathwise and reads the stack of the arm `a` beyond the observed rewards. As in
`Incognita.Statements.P002.sub_reduction`, it is stated for every seed `w`, all source data `s` and
the section `alg` of the seeded learner at `s` (it exists: `exists_algorithm_section`), almost
surely in LML's array model `arrayMeasure ν`, where `ω.2 j a` is the paper's `X_{a,j+1}`; it is
almost sure because the learner pulls the prescribed arms only almost surely. `𝓑_T` is
`highPullCount` and `𝓑⁰_T` is `gridSubCount`, on the stack of `a` and its rounding variables
`w.2 a`. `𝓑⁰_T` does not read the source data, so the bound holds for all source sizes.
`[DecidableEq α]` is needed by LML's array model.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:sub-sched`(a)] The rounds `t ≥ K` at which the suboptimal arm `a` is
pulled with an index at least `μ⋆ - ε` are at most `𝓑⁰_T`, whose expectation is at most
`δ̄_T / (𝒦_ε - ξ) + 128 / ϱ_ξ³` for `T` large, uniformly in the source sizes. -/
theorem suboptimal_arm_count {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    {M : ℕ → ℕ} {δ : ℕ → ℝ} (hM : IsRoundedSchedule M δ) {a : α} (ha : (ν a)[id] < bestMean ν)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hεa : ε < bestMean ν - (ν a)[id])
    {P : ProbabilityMeasure ℝ} (hP : (P : Measure ℝ) = ν a) {Kε : ℝ≥0∞}
    (hKε : Kε = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν - ε)) :
    (∀ (T : ℕ) (w : RoundingSeed α) (s : Source α) (alg : Algorithm Unit α ℝ),
      (∀ n (x : Fin n → α × ℝ),
        alg.policy n (pairsHist x, ()) = (seededTransfer 𝓕 L M δ w).policy n (s, x)) →
      ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν),
        highPullCount 𝓕 L M δ w a (bestMean ν - ε)
            (s, histPairs (Bandits.ArrayModel.hist alg ω T)) ≤
          gridSubCount M (δ T) (bestMean ν - ε) T (w.2 a) fun j ↦ ω.2 j a) ∧
    0 < Kε ∧ Kε < ∞ ∧
    ∀ ξ : ℝ, 0 < ξ → ENNReal.ofReal ξ < Kε → ∃ ϱ ∈ Set.Ioc (0 : ℝ) 1, ∃ T₁ : ℕ, ∀ T ≥ T₁,
      ∫⁻ w, ∫⁻ ω, (gridSubCount M (δ T) (bestMean ν - ε) T (w.2 a) (fun j ↦ ω.2 j a) : ℝ≥0∞)
        ∂(Bandits.ArrayModel.arrayMeasure ν) ∂(seedMeasure α) ≤
      ENNReal.ofReal (δ T) / (Kε - ENNReal.ofReal ξ) + ENNReal.ofReal (128 / ϱ ^ 3) := by
  sorry

end Incognita.Statements.P013
