/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.AnytimePlanTestCommit

/-! # P018, `lem:cost`: a close estimate costs little more -/

@[expose] public section

open Bandits Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:cost`] Let `θ ∈ Θ_1` and `C_2 = 2 (1 + |𝒥|) + 2 |𝒥| κ̄`. There are `u_1`
and, for every `ε > 0`, `u_ε ≥ u_1`, which depend on the model, the schedule, `θ` and `ε` only, such
that the following holds for all sizes `n`, all `u ≥ u_1`, all `v ≤ u` with `L_v ≥ √L_u`, and all
`θ'` that are `v`-close to `θ`.
(a) `θ' ∈ Θ_1`, its optimal arm is `k⋆`, and `|Δ_k(θ') - Δ_k(θ)| ≤ 2 η_v ≤ Δ_min / 2` for every `k`.
(b) `|need_u(θ', ϑ) - need_u(θ, ϑ)| ≤ C_2 L_u / w_u²` for every `ϑ ∈ Θ`.
(c) `S_{v,u}(θ')` is not empty. If `u ≥ u_ε`, the minimum of `∑_{k ≠ k⋆} Δ_k(θ') x_k` over
`S_{v,u}(θ')` is at most `(V̄_θ(n / L_u) + ε) L_u`.

Form: the schedule is slow, the epochs are numbered from `1`, and `η_v = w_v^{-3}`. `u_ε` is a
function of `ε`. The sum over all the arms is that over `k ≠ k⋆`, since `Δ_{k⋆}(θ') = 0`. The
minimum is written as an infimum, in `[0, ∞]`, where the value is. -/
theorem close_estimate {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α)
    {M : StructuredModel Θ α ι} (hM : M.HasContinuousDivergences) {S : Schedule α}
    (hS : M.IsSlowSchedule S)
    {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) :
    ∃ (u₁ : ℕ) (uε : ℝ → ℕ), (∀ ε, 0 < ε → u₁ ≤ uε ε) ∧
      ∀ (n : ι → ℕ) (u v : ℕ), u₁ ≤ u → v ∈ Set.Icc 1 u → √(S.logEpoch u) ≤ S.logEpoch v →
      ∀ θ' : Θ, M.IsEpochClose S n v θ θ' →
        (θ' ∈ M.uniqueOptimal ∧ bestArm (M.target θ') = bestArm (M.target θ) ∧
          (∀ k, |gap (M.target θ') k - gap (M.target θ) k| ≤
            2 * (S.width (S.epochHorizon v) ^ 3)⁻¹) ∧
          2 * (S.width (S.epochHorizon v) ^ 3)⁻¹ ≤ BatchedBandits.minGap (M.target θ) / 2) ∧
        (∀ ϑ, |M.missingEvidence S n u θ' ϑ - M.missingEvidence S n u θ ϑ| ≤
          (2 * (1 + Fintype.card ι) + 2 * Fintype.card ι * M.divergenceBound.toReal) *
            S.logEpoch u / S.width (S.epochHorizon u) ^ 2) ∧
        (M.sufficientPurchases S n v u θ').Nonempty ∧
        ∀ ε, 0 < ε → uε ε ≤ u →
          ⨅ x ∈ M.sufficientPurchases S n v u θ',
              ENNReal.ofReal (BatchedBandits.allocationCost x (M.target θ')) ≤
            (M.closedValue θ (fun j ↦ ENNReal.ofReal (n j / S.logEpoch u)) + ENNReal.ofReal ε) *
              ENNReal.ofReal (S.logEpoch u) := by
  sorry

end Incognita.Statements.P018
