/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredExamples
public import Incognita.TransferBandits.StructuredGame

/-! # P018, `prop:three`: three parameters suffice for a positive price -/

@[expose] public section

open MeasureTheory Bandits Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Proposition `prop:three`] In the three-scenario model, let
`ϱ_k = Δ_k(θ) / κ_k(θ, ϑ_1)` for `k ∈ {2, 3}`, `T_i = 2^{4^i}` for `i ≥ 1`, and let the sizes be
deterministic, `N'(T) = ⌈log T_i / κ'_1(θ, ϑ_2)⌉` for `T_i ≤ T < T_{i+1}` and `N'(T) = 0` for
`T < T_1`. Every consistent anytime learner satisfies
`limsup_T (E_θ[R_T] / log T - V_θ(c_T)) ≥ (1 / (ϱ_3 - ϱ_2) + 2 / ϱ_2)⁻¹ > 0.06`.

Form: the parameters `θ, ϑ_1, ϑ_2` are `0, 1, 2`, and the arms `1, 2, 3` are `0, 1, 2`, so `ϱ_2`
is `r 1` and `ϱ_3` is `r 2`. The sizes are `n T`, and an anytime learner is one learner `π` for
all the horizons. The divergences are finite and the value is at most `H_θ` (`lem:value`(b)), so
`toReal` is exact. The upper limit is in `[-∞, ∞]`, since the regret of a consistent learner
divided by `log T` may be unbounded. -/
theorem three_scenarios {r : Fin 3 → ℝ} (hr : ∀ k, r k =
      gap (threeScenarioModel.target 0) k / (threeScenarioModel.targetKL k 0 1).toReal)
    {n : ℕ → ℕ} (hn0 : ∀ T < 2 ^ 4 ^ 1, n T = 0)
    (hn : ∀ i ≥ 1, ∀ T, 2 ^ 4 ^ i ≤ T → T < 2 ^ 4 ^ (i + 1) →
      n T = ⌈Real.log (2 ^ 4 ^ i) / (threeScenarioModel.sourceKL 0 0 2).toReal⌉₊)
    {π : PriorDataAlgorithm (Source (Fin 1)) (Fin 3)}
    (hπ : threeScenarioModel.IsConsistentLearner
      (threeScenarioModel.sourcePrior fun T ↦ constSize fun _ ↦ n T) fun _ ↦ π) :
    (((1 / (r 2 - r 1) + 2 / r 1)⁻¹ : ℝ) : EReal) ≤ limsup (fun T : ℕ ↦
        (((∫ x, onlineRegret (threeScenarioModel.target 0) x.2 ∂(priorGame
            (threeScenarioModel.sourcePrior (fun T ↦ constSize fun _ ↦ n T) T 0)
            (threeScenarioModel.target 0) π T)) / Real.log T -
          (threeScenarioModel.value 0 fun _ ↦ ENNReal.ofReal (n T / Real.log T)).toReal : ℝ) :
            EReal)) atTop ∧
      0.06 < (1 / (r 2 - r 1) + 2 / r 1)⁻¹ := by
  sorry

end Incognita.Statements.P018
