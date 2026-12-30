/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit

/-! # P018, `lem:tolerance`: one tolerance -/

@[expose] public section

open Bandits Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:tolerance`] Let `θ ∈ Θ_1`, `g ∈ [0, 1]` and `ε > 0`. There is `T(g, ε)`,
which depends on `g`, `ε`, `θ` and the schedule only, such that, for all size rules and every
`T ≥ T(g, ε)`, `Plan-Test-Commit` with `g_T = g` satisfies, on the good event `Ω_T`,
`R_T ≤ (Φ^g_θ(c_T) + 2 ε) log T`, and it commits to `k⋆`.

Form: the schedule is slow and the evidence is that of the source data, as in `def:ptc`. A claim on
all the points `ω` of the source space (`ω.2` are the source stacks) and all the stacks `X` of the
arms in the good event; the source data are `sourceData (ρ T) ω`. The inequality is in `[0, ∞]`,
where the value is; `R_T ≥ 0`. -/
theorem one_tolerance {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences)
    {S : Schedule α} (hS : M.IsSlowSchedule S) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) {g ε : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ T₁ : ℕ, ∀ (e : Fin (Fintype.card α) ≃ α) (ρ : ℕ → SourceSpace ι → ι → ℕ),
      IsSourceStrategy ρ → ∀ T : ℕ, T₁ ≤ T → ∀ ω : SourceSpace ι,
      ω.2 ∈ goodStacks (M.source θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T) →
      ∀ X ∈ goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T),
        ENNReal.ofReal (onlineRegret (M.target θ) (M.ptcHist e S g T
            (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) ω)) X)) ≤
          (M.toleranceValue θ g (sizeRatio T (sourceData (ρ T) ω)) + ENNReal.ofReal (2 * ε)) *
            ENNReal.ofReal (Real.log T) ∧
        M.PTCCommits e S g T
          (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) ω)) X
          (bestArm (M.target θ)) := by
  sorry

end Incognita.Statements.P018
