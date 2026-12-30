/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit
public import Incognita.TransferBandits.StructuredExamples

/-! # P018, `prop:fixed`: constant parameters, for finite Bernoulli classes -/

@[expose] public section

open Bandits MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology unitInterval

namespace Incognita.Statements.P018

/-- [INC-P018, Proposition `prop:fixed`, claims (i) and (ii)] Let `Θ` be finite, let all the laws be
Bernoulli with means in `(0, 1)`, and let the prior data be source data whose sizes are size rules.
Consider `Plan-Test-Commit` with the constant parameters `w ≥ 1` and `r > 0` (the paper's `ρ`).
(i) It is consistent. For every `T ≥ T_0` and `θ ∈ Θ`, it commits to a suboptimal arm with
probability at most `1 / T`.
(ii) Let `θ ∈ Θ_1`, and let `κ₀` be the smallest positive number among the `κ_{k⋆}(θ, ϑ)` and
`κ'_j(θ, ϑ)`, `ϑ ∈ 𝓑_{k⋆}` (`∞` if there is none). If `w κ₀ > 1 + w^{-1/2}` and
`w > (1 + w^{-1/2}) H_θ / Δ_min`, then
`limsup_T E_θ[(R_T / log T - V_θ(c_T))_+] ≤ V_θ(0) / √w`.

Form: the model is `bernoulliSourceModel p q`, of means `p` for the arms and `q` for the sources;
`ass:model` holds in it and is not assumed. The schedule is `Schedule.constant`, whose `start` is
`T_0`, the tolerance is `0`, and the order `e` of the arms is arbitrary. The commitment is an event
of the stack model `priorStackMeasure` of [INC-P016], where `x.1` is the source data and `x.2.2` the
stacks of the arms; the law `Q` of the randomisation, which the learner ignores, is arbitrary. `κ₀`
is an infimum in `[0, ∞]`, of a finite set. The value is at most `H_θ` (`lem:value`(b)), so its
`toReal` is exact; `ENNReal.ofReal` is the positive part, and the upper limit is in `[0, ∞]`. -/
theorem fixed_parameters {Θ α ι : Type*} [MetricSpace Θ] [Finite Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {p : Θ → α → I} {q : Θ → ι → I}
    (hp : ∀ θ k, (p θ k : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hq : ∀ θ j, (q θ j : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {M : StructuredModel Θ α ι} (hM : M = bernoulliSourceModel p q)
    {w r : ℝ} (hw : 1 ≤ w) (hr : 0 < r) {S : Schedule α} (hS : S = Schedule.constant α w r hw hr)
    (e : Fin (Fintype.card α) ≃ α) {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ) :
    (M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S 0) ∧
      ∀ {𝒱 : Type*} [MeasurableSpace 𝒱] (Q : Measure 𝒱) [IsProbabilityMeasure Q] (T : ℕ),
        S.start ≤ T → ∀ θ, priorStackMeasure (M.sourcePrior ρ T θ) Q (M.target θ)
          {x | ∃ k, 0 < gap (M.target θ) k ∧ M.PTCCommits e S 0 T
            (M.sourceEvidence (S.level T) (S.maxPulls T) x.1) x.2.2 k} ≤ (T : ℝ≥0∞)⁻¹) ∧
    ∀ θ ∈ M.uniqueOptimal, ∀ κ₀ : ℝ≥0∞,
      κ₀ = sInf {κ | 0 < κ ∧ ∃ ϑ ∈ M.suboptimalAt (bestArm (M.target θ)),
        κ = M.targetKL (bestArm (M.target θ)) θ ϑ ∨ ∃ j, κ = M.sourceKL j θ ϑ} →
      ENNReal.ofReal (1 + w ^ (-(1 / 2) : ℝ)) < ENNReal.ofReal w * κ₀ →
      (1 + w ^ (-(1 / 2) : ℝ)) * (M.valueBound θ / BatchedBandits.minGap (M.target θ)) < w →
      limsup (fun T : ℕ ↦
        ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
            (M.value θ (sizeRatio T x.1)).toReal)
          ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S 0 T) T))
        atTop ≤ M.value θ 0 / ENNReal.ofReal √w := by
  sorry

end Incognita.Statements.P018
