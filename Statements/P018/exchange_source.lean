/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredGame

/-! # P018, `lem:exchange`(b): source samples and online information -/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

open Classical in
/-- [INC-P018, Lemma `lem:exchange`(b)] Let `θ ∈ Θ_1`, `ϑ ∈ 𝓐_θ`, `δ ∈ (0, 1)` and `B > 0`. For
source data whose sizes are size rules, every consistent learner, and `S ⊂ 𝒥` with `κ'_j(θ, ϑ) = 0`
for every `j ∈ S`, the probability under `ℙ_θ` that `∑_{k ≠ k⋆} κ_k(θ, ϑ) N_k(T) + ∑_{j ∉ S} κ'_j(θ,
ϑ) N'_j(T) ≤ (1 - δ) log T`, `N_k(T) ≤ B log T` for every `k ≠ k⋆` and `N'_j(T) ≤ B log T` for every
`j ∉ S` tends to `0` as `T → ∞`.

Form: the sizes are `ρ`, and "size rules" is `IsSourceStrategy ρ`; `N'_j(T)` is `sourceCount j x.1`.
The prior randomisation `U'` is a sequence of independent uniform variables, without loss (blueprint
of P016, decision 4). The divergences are finite, so `toReal` is exact. -/
theorem exchange_source {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    {π : ℕ → PriorDataAlgorithm (Source ι) α} (hπ : M.IsConsistentLearner (M.sourcePrior ρ) π)
    {ϑ : Θ} (hϑ : ϑ ∈ M.alternatives θ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {B : ℝ} (hB : 0 < B)
    {S : Finset ι} (hS : ∀ j ∈ S, M.sourceKL j θ ϑ = 0) :
    Tendsto (fun T : ℕ ↦ priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T
      {x | ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
            (M.targetKL k θ ϑ).toReal * onlineCount k x.2 +
          ∑ j ∈ Sᶜ, (M.sourceKL j θ ϑ).toReal * sourceCount j x.1 ≤ (1 - δ) * Real.log T ∧
        (∀ k ≠ bestArm (M.target θ), (onlineCount k x.2 : ℝ) ≤ B * Real.log T) ∧
        ∀ j ∉ S, (sourceCount j x.1 : ℝ) ≤ B * Real.log T}) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P018
