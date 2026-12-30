/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.AnytimePlanTestCommit

/-! # P018, `lem:epochs`: only the late explorations count -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:epochs`] Let the sizes be size rules and consider `Anytime
Plan-Test-Commit` with a slow schedule. For `T > T_0` let `u_T` be the epoch that contains the round
`T`, `L = L_{u_T}`, and `E_T` the event that all the epochs `u ≤ u_T` with `L_u ≥ L^{1/4}` are good.
Then `L / log T → 1`, and:
(a) the learner is consistent;
(b) let `θ ∈ Θ_1`, and suppose that there is `u_3` such that UCB1 is not played in a safe epoch
`u ≥ u_3`. Then `R_T ≤ R°_T + Q_T`, where `R°_T` is the regret of the explorations of the epochs
`u ≤ u_T` with `L_u > √L` if `E_T` holds, and `0` otherwise, and `Q_T ≥ 0` satisfies
`E_θ[Q_T] = o(log T)`.

Form: the round `T` of the paper is the round `T - 1` here. In (b), `(ω, X)` are the source point
and the stacks of the arms, with their law under `ℙ_θ`; the hypothesis and the inequality hold at
every point. `R°_T` (`aptLateRegret`) counts the rounds of the explorations before the horizon only,
which gives a smaller `R°_T` than the whole explorations. The expectation of `Q_T` is in
`[0, ∞]`. The claims hold for every order `e` of the arms. -/
theorem late_explorations {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α)
    {M : StructuredModel Θ α ι} (hM : M.HasContinuousDivergences) {S : Schedule α}
    (hS : M.IsSlowSchedule S)
    (e : Fin (Fintype.card α) ≃ α) {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ) :
    Tendsto (fun T : ℕ ↦ S.logEpoch (S.epochOf (T - 1)) / Real.log T) atTop (𝓝 1) ∧
    M.IsConsistentLearner (M.sourcePrior ρ) (fun _ ↦ M.anytimePlanTestCommit S e) ∧
    ∀ θ ∈ M.uniqueOptimal,
      (∃ u₃ : ℕ, ∀ (T : ℕ) (ω : SourceSpace ι) (X : α → ℕ → ℝ) (u : ℕ), 1 ≤ u → u₃ ≤ u →
        M.IsSafeEpoch S θ ω.2 X u → ¬ M.PlaysUCB S e (sourceData (ρ T) ω) X u) →
      ∃ Q : ℕ → SourceSpace ι × (α → ℕ → ℝ) → ℝ≥0, (∀ T, Measurable (Q T)) ∧
        (∀ T : ℕ, S.start < T → ∀ (ω : SourceSpace ι) (X : α → ℕ → ℝ),
          onlineRegret (M.target θ) (M.aptHist S e (sourceData (ρ T) ω) X T) ≤
            M.aptLateRegret S e θ (sourceData (ρ T) ω) ω.2 X T + Q T (ω, X)) ∧
        Tendsto (fun T : ℕ ↦ (∫⁻ p, Q T p ∂((sourceMeasure (M.source θ)).prod
            (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k))) /
          ENNReal.ofReal (Real.log T)) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P018
