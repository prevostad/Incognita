/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.AnytimePlanTestCommit

/-! # P018, `lem:explore`: short explorations and slow targets -/

@[expose] public section

open Incognita.TransferBandits

open scoped NNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:explore`] Consider `Anytime Plan-Test-Commit` with a slow schedule. For
every `u ≥ 1`, the exploration of the epoch `u` takes at most `K (m_u + 1) ≤ e^{L_u / 2}` rounds,
which is less than the length of the epoch. For `u ≥ 2`, coordinatewise,
`z̄_u = (1 - α_u) ∑_{v < u} a_{u-1,v} z_{v,u} + α_u z_{u,u} ≥ (1 - α_u) z̄_{u-1}`.

Form: a claim on all the source data `s`, all the stacks `X` of the arms and every order `e` of the
arms; `z_{v,u}` is the path of the estimate `θ̂_v` of the run. The length of the epoch is its number
of rounds `⌊e^{L_u}⌋ - ⌊e^{L_{u-1}}⌋`. -/
theorem short_explorations {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α)
    {M : StructuredModel Θ α ι} (hM : M.HasContinuousDivergences) {S : Schedule α}
    (hS : M.IsSlowSchedule S)
    (e : Fin (Fintype.card α) ≃ α) (s : Source ι) (X : α → ℕ → ℝ) :
    (∀ u : ℕ, 1 ≤ u →
      (M.aptExploration S e s X u).card ≤
        Fintype.card α * (S.maxPulls (S.epochHorizon u) + 1) ∧
      (Fintype.card α * (S.maxPulls (S.epochHorizon u) + 1) : ℝ) ≤ Real.exp (S.logEpoch u / 2) ∧
      Real.exp (S.logEpoch u / 2) < (S.epochEnd u : ℝ) - S.epochEnd (u - 1)) ∧
    ∀ u : ℕ, 2 ≤ u → ∀ k,
      M.runTarget S e s X u k =
        (1 - S.epochStep u) * ∑ v ∈ Finset.Icc 1 (u - 1), S.epochWeight (u - 1) v *
            M.estimatePath S s.1 v (M.runEstimate S e s X v) u k +
          S.epochStep u * M.estimatePath S s.1 u (M.runEstimate S e s X u) u k ∧
      (1 - S.epochStep u) * M.runTarget S e s X (u - 1) k ≤ M.runTarget S e s X u k := by
  sorry

end Incognita.Statements.P018
