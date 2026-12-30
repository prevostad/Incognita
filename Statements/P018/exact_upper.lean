/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit

/-! # P018, `thm:main` (ii) and (iii): the regret of `Plan-Test-Commit` -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Theorem `thm:main`, claim (ii) and second claim of (iii)] Let the prior data be
source data. The learner `Plan-Test-Commit`, with the evidence of the source data, the tolerance `0`
and a slow schedule, depends neither on `θ` nor on the size rule. For every size rule:
(ii) it is consistent, and `E_θ[(R_T / log T - V̄_θ(c_T))_+] → 0` for every `θ ∈ Θ_1`;
(iii) if `θ` is regular, `E_θ|R_T / log T - V_θ(c_T)| → 0`.

Form: the claims hold for every slow schedule `S`, not only for that of `lem:schedule`, and for
every order `e` of the arms (ties and first pulls). `c_T` is `sizeRatio T x.1`. The values are at
most `H_θ` (`lem:value`(b)), so their `toReal` are exact; `ENNReal.ofReal` is the positive part, and
the expectations are in `[0, ∞]`. The claim (i) and the first claim of (iii) are the frozen
statement `lower_source` of `lem:lower`. -/
theorem exact_upper {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences)
    {S : Schedule α} (hS : M.IsSlowSchedule S) (e : Fin (Fintype.card α) ≃ α)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ) :
    M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S 0) ∧
    (∀ θ ∈ M.uniqueOptimal, Tendsto (fun T : ℕ ↦
      ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
          (M.closedValue θ (sizeRatio T x.1)).toReal)
        ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S 0 T) T))
      atTop (𝓝 0)) ∧
    ∀ θ, M.IsRegular θ → Tendsto (fun T : ℕ ↦
      ∫⁻ x, ENNReal.ofReal |onlineRegret (M.target θ) x.2 / Real.log T -
          (M.value θ (sizeRatio T x.1)).toReal|
        ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S 0 T) T))
      atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P018
