/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.AnytimePlanTestCommit

/-! # P018, `lem:purchases`: the purchases are sufficient -/

@[expose] public section

open Bandits Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:purchases`] Let the sizes be size rules and `θ ∈ Θ_1`, and consider
`Anytime Plan-Test-Commit` with a slow schedule. There are `C ≥ 1` and `u_2`, which depend on the
model, the schedule and `θ` only, such that the following holds for every safe epoch `u ≥ u_2`.
(a) `k̂ = k⋆`, and UCB1 is not played in the epoch `u`.
(b) `z̄_{u,k} ≤ C L_u` for every `k ≠ k⋆`.
(c) For every `ε > 0` there is `u'_ε`, which depends on the model, the schedule, `θ` and `ε` only,
such that, if `u ≥ u'_ε`, `∑_{k ≠ k⋆} Δ_k z̄_{u,k} ≤ (Γ_{K-1} V̄_θ(N'(T) / L_u) + ε) L_u`.

Form: the epochs are numbered from `1`, and `u'_ε` is a function of `ε`. A claim on all the horizons
`T` of the size rule, all the points `ω` of the source space (`ω.2` are the source stacks) and all
the stacks `X` of the arms for which the epoch `u` is safe, for every order `e` of the arms. In (a),
the estimate of the epoch `u` exists, and `k̂` is its optimal arm. The sum in (c) is over all the
arms, since `Δ_{k⋆} = 0`, and the inequality is in `[0, ∞]`, where the value is. -/
theorem sufficient_purchases {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α)
    {M : StructuredModel Θ α ι} (hM : M.HasContinuousDivergences) {S : Schedule α}
    (hS : M.IsSlowSchedule S)
    {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) :
    ∃ (C : ℝ) (u₂ : ℕ) (uε : ℝ → ℕ), 1 ≤ C ∧
      ∀ (e : Fin (Fintype.card α) ≃ α) (ρ : ℕ → SourceSpace ι → ι → ℕ), IsSourceStrategy ρ →
      ∀ (T : ℕ) (ω : SourceSpace ι) (X : α → ℕ → ℝ) (u : ℕ), 1 ≤ u → u₂ ≤ u →
      M.IsSafeEpoch S θ ω.2 X u →
        ((∃ θ', M.runEstimate S e (sourceData (ρ T) ω) X u = some θ' ∧
            bestArm (M.target θ') = bestArm (M.target θ)) ∧
          ¬ M.PlaysUCB S e (sourceData (ρ T) ω) X u) ∧
        (∀ k ≠ bestArm (M.target θ),
          M.runTarget S e (sourceData (ρ T) ω) X u k ≤ C * S.logEpoch u) ∧
        ∀ ε, 0 < ε → uε ε ≤ u →
          ENNReal.ofReal (∑ k, gap (M.target θ) k *
              M.runTarget S e (sourceData (ρ T) ω) X u k) ≤
            (priceOfGoods (Fintype.card α - 1) *
                M.closedValue θ (fun j ↦ ENNReal.ofReal (ρ T ω j / S.logEpoch u)) +
              ENNReal.ofReal ε) * ENNReal.ofReal (S.logEpoch u) := by
  sorry

end Incognita.Statements.P018
