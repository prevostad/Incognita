/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit

/-! # P018, `lem:run`: one plan is enough -/

@[expose] public section

open Bandits MeasureTheory Incognita.TransferBandits

open scoped NNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:run`] Let the schedule be slow and `θ ∈ Θ_1`. There is `T_1`, which
depends on `θ` and on the schedule only, such that the following holds for every `T ≥ T_1`, every
prior evidence and every `g_T ∈ [0, 1]`. On the good event `Ω_T`, suppose that there is
`n° ∈ {n_0, …, m_T}^K` with `∑_k n°_k κ_k(θ, ϑ) + 𝔾_T(ϑ) ≥ (1 + 2 ξ_T) log T` for every
`ϑ ∈ 𝓑^{g_T}_{k⋆}`. Then `Plan-Test-Commit` commits to `k⋆`, and
`R_T ≤ ∑_{k ≠ k⋆} Δ_k n°_k + K + 4 K η_T m_T`, with `η_T = w_T^{-3}`.

Form: a claim on every value `z` of the prior data and all stacks `X` of the arms in the good event,
without its condition on the source stacks, which the proof does not use: for general prior data
`def:good` drops it. The condition on `n°` is `IsSufficient`. In the bound the sum is over all the
arms, since `Δ_{k⋆} = 0`. The horizon `T_1` does not depend on the order `e` of the arms. -/
theorem one_plan {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences)
    {S : Schedule α} (hS : M.IsSlowSchedule S) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) :
    ∃ T₁ : ℕ, ∀ (e : Fin (Fintype.card α) ≃ α) (T : ℕ), T₁ ≤ T →
      ∀ (𝒵 : Type*) [MeasurableSpace 𝒵] (P : Θ → Measure 𝒵) (G : 𝒵 → Θ → EReal),
        (∀ ϑ, IsProbabilityMeasure (P ϑ)) → IsPriorEvidence P G → ∀ g ∈ Set.Icc (0 : ℝ) 1,
      ∀ (z : 𝒵), ∀ X ∈ goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T)
          (S.maxPulls T),
      ∀ n : α → ℕ, (∀ k, n k ∈ Set.Icc (initialPulls T) (S.maxPulls T)) →
        M.IsSufficient (G z) g ((1 + 2 * S.slack T) * Real.log T) θ (bestArm (M.target θ))
          (fun k ↦ (n k : ℝ≥0)) →
        M.PTCCommits e S g T (G z) X (bestArm (M.target θ)) ∧
        onlineRegret (M.target θ) (M.ptcHist e S g T (G z) X) ≤
          ∑ k, gap (M.target θ) k * n k + Fintype.card α +
            4 * Fintype.card α * (S.width T ^ 3)⁻¹ * S.maxPulls T := by
  sorry

end Incognita.Statements.P018
