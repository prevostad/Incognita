/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit

/-! # P018, after `thm:main`: the exact regret in expectation -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Theorem `thm:main`, the paragraph "In expectation" after it] Let the prior data be
source data whose sizes are size rules, and let `θ` be regular.
* Every consistent learner satisfies `liminf_T (E_θ[R_T] / log T - E_θ[V_θ(c_T)]) ≥ 0`.
* `Plan-Test-Commit` attains equality: for this learner, the difference tends to `0`.
* This is more than the bound at the mean size: `V_θ(E_θ[c_T]) ≤ E_θ[V_θ(c_T)]` for every `T ≥ 2`.

Form: `c_T` is `sizeRatio T x.1`. The value is at most `H_θ` (`lem:value`(b)), so its `toReal` is
exact, and `E_θ[V_θ(c_T)]` is an integral in `ℝ`. The lower limit is in `[-∞, ∞]`, since the regret
of a consistent learner may be larger than every multiple of `log T`. `Plan-Test-Commit` is that of
`exact_upper`, with the evidence of the source data and the tolerance `0`; it is consistent by that
statement, and the claim holds for every slow schedule `S`, not only for that of `lem:schedule`, and
for every order `e` of the arms. In the last claim, which the paper deduces from the convexity of
`V_θ`, the mean sizes are integrals in `[0, ∞]`, and may be infinite; `π` is any learner, because
the law of the sizes does not depend on it. -/
theorem expected_regret {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ} (hθ : M.IsRegular θ)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ) :
    (∀ π : ℕ → PriorDataAlgorithm (Source ι) α, M.IsConsistentLearner (M.sourcePrior ρ) π →
      0 ≤ liminf (fun T : ℕ ↦
        (((∫ x, onlineRegret (M.target θ) x.2
              ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T)) / Real.log T -
            ∫ x, (M.value θ (sizeRatio T x.1)).toReal
              ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T) : ℝ) : EReal)) atTop) ∧
    (∀ S : Schedule α, M.IsSlowSchedule S → ∀ e : Fin (Fintype.card α) ≃ α,
      Tendsto (fun T : ℕ ↦
        (∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ)
            (M.sourcePlanTestCommit e S 0 T) T)) / Real.log T -
          ∫ x, (M.value θ (sizeRatio T x.1)).toReal ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ)
            (M.sourcePlanTestCommit e S 0 T) T)) atTop (𝓝 0)) ∧
    ∀ (π : ℕ → PriorDataAlgorithm (Source ι) α) (T : ℕ), 2 ≤ T →
      (M.value θ fun j ↦ ∫⁻ x, sizeRatio T x.1 j
          ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T)).toReal ≤
        ∫ x, (M.value θ (sizeRatio T x.1)).toReal
          ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T) := by
  sorry

end Incognita.Statements.P018
