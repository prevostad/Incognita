/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Examples
public import Incognita.TransferBandits.RoundedTransfer

/-! # P013, cor:optimal: the regret of the fixed grids tends to the lower bound

[INC-P013, Corollary (cor:optimal), regret]. In the setting of
`Incognita.Statements.P013.grid_optimal_constant`, let
`𝓡 = ∑_{a : μ_a < μ⋆} (μ⋆ - μ_a) D_a(c_a)`. Every `π ∈ Cons(N')` has `liminf_T R_T / log T ≥ 𝓡`, and
the regret of `Rounded-Transfer_M` satisfies `lim_{M → ∞} limsup_T R_T / log T = 𝓡`.

Form. The regret, `𝓡` and the gap are written as in `Incognita.Statements.P013.exact_regret`;
`R π T` is the regret of `π` divided by `log T`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Corollary `cor:optimal`, regret] Every learner of `Cons(N')` has regret at least
`(𝓡 - o(1)) log T`, and the first-order constant of the regret on the grid `S_M` tends to `𝓡` as
`M → ∞`. -/
theorem grid_optimal_regret {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ unitDriftClass 𝓕 L) (N' : ℕ → α → ℕ) {c : α → ℝ}
    (hc : ∀ k, (ν k)[id] < bestMean ν →
      Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k))) :
    let R : TransferAlgorithm α → ℕ → ℝ≥0∞ := fun π T ↦
      (∑ k, ENNReal.ofReal (Bandits.gap ν k) * ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν π T)) / ENNReal.ofReal (Real.log T)
    let Rstar : ℝ≥0∞ := ∑ a ∈ Finset.univ.filter (fun a ↦ (ν a)[id] < bestMean ν),
      ENNReal.ofReal (Bandits.gap ν a) * ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (c a))
    (∀ π, IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π → Rstar ≤ liminf (R π) atTop) ∧
    Tendsto (fun M : ℕ ↦ limsup (R (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate)) atTop) atTop
      (𝓝 Rstar) := by
  sorry

end Incognita.Statements.P013
