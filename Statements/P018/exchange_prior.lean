/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredGame

/-! # P018, `lem:exchange`(a): prior and online information, arbitrary prior data -/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

open Classical in
/-- [INC-P018, Lemma `lem:exchange`(a)] Let `θ ∈ Θ_1`, `ϑ ∈ 𝓐_θ`, `δ ∈ (0, 1)` and `B > 0`. For
arbitrary prior data and every consistent learner, the probability under `ℙ_θ` that
`λ_T(ϑ) + ∑_{k ≠ k⋆} κ_k(θ, ϑ) N_k(T) ≤ (1 - δ) log T` and `max_{k ≠ k⋆} N_k(T) ≤ B log T` tends to
`0` as `T → ∞`.

Form: the prior data `Z_T` have the law `P T ϑ` under `ϑ`, on a space that may depend on `T`, and
the probability is under the law `priorGame` of the pairs `x` (prior data, online history). `λ_T(ϑ)`
is `priorLogRatio (P T θ) (P T ϑ) x.1`, in `EReal`, added to a real number; another version of the
density changes it on a `ℙ_θ`-null set only. The divergences are finite, so `toReal` is exact. -/
theorem exchange_prior {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal)
    {𝒵 : ℕ → Type*} [∀ T, MeasurableSpace (𝒵 T)] {P : (T : ℕ) → Θ → Measure (𝒵 T)}
    [∀ T ϑ, IsProbabilityMeasure (P T ϑ)] {π : (T : ℕ) → PriorDataAlgorithm (𝒵 T) α}
    (hπ : M.IsConsistentLearner P π) {ϑ : Θ} (hϑ : ϑ ∈ M.alternatives θ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {B : ℝ} (hB : 0 < B) :
    Tendsto (fun T : ℕ ↦ priorGame (P T θ) (M.target θ) (π T) T
      {x | priorLogRatio (P T θ) (P T ϑ) x.1 +
          ((∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
            (M.targetKL k θ ϑ).toReal * onlineCount k x.2 : ℝ) : EReal) ≤
          (((1 - δ) * Real.log T : ℝ) : EReal) ∧
        ∀ k ≠ bestArm (M.target θ), (onlineCount k x.2 : ℝ) ≤ B * Real.log T}) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P018
