/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Examples
public import Incognita.TransferBandits.RoundedTransfer
public import Incognita.TransferBandits.UnitGridConstant
public import Mathlib.MeasureTheory.Measure.DiracProba

/-! # P013, prop:fixed-grid: a fixed grid is not enough

[INC-P013, Proposition (prop:fixed-grid)]. Let `d` be one of the four distances, `M ≥ 2`,
`L ∈ (0, ∞)²`, `j ∈ {0, …, M-2}`, `x ∈ (j/M, (j+1)/M)`, `μ₁ ∈ [(j+1)/M, 1)`, `K = 2`,
`ν₁ = ν'₁ = δ_{μ₁}`, `ν₂ = ν'₂ = δ_x`, and `N'(T) = (0, 0)` for every `T`. Then `(ν, ν') ∈ Θ`,
`D₂(0) = 1/𝒦_inf(δ_x, μ₁)`, and `Rounded-Transfer_M` satisfies
`E[N₂(T)] / log T → 1/𝒦^(M)_2 > 1/𝒦_inf(δ_x, μ₁) = D₂(0)`.

Form. As in `Incognita.Statements.P013.dirac_constant`, the arms are the two elements `i` (the
paper's arm `1`) and `a` (arm `2`) of a type of cardinality `2`, and `ν' = ν`. The bounds `2 ≤ M`
and `j ≤ M - 2` are `j + 2 ≤ M`. `K` names `𝒦_inf(δ_x, μ₁)`; the reciprocals are in `ℝ≥0∞`, and
`D₂(0) ≥ 0` is compared through `ENNReal.ofReal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Proposition `prop:fixed-grid`] For every `M ≥ 2`, on the instance `(δ_{μ₁}, δ_x)`
without source data, the first-order constant of the learner on the grid `S_M` is strictly above
that of the lower bound. -/
theorem grid_suboptimal {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : Fintype.card α = 2) {i a : α} (hia : i ≠ a)
    {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {M j : ℕ}
    (hj : j + 2 ≤ M) {x μ₁ : ℝ} (hx : x ∈ Set.Ioo ((j : ℝ) / M) (((j : ℝ) + 1) / M))
    (hμ₁ : μ₁ ∈ Set.Ico (((j : ℝ) + 1) / M) 1) {ν : Kernel α ℝ} (hνi : ν i = Measure.dirac μ₁)
    (hνa : ν a = Measure.dirac x) {K : ℝ≥0∞}
    (hKinf : K = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) (diracProba x) μ₁) :
    (ν, ν) ∈ unitDriftClass 𝓕 L ∧
    ENNReal.ofReal (unitArmConstant 𝓕 L ν ν a 0) = K⁻¹ ∧
    Tendsto (fun T : ℕ ↦ (∫⁻ y, (onlineCount a y.2 : ℝ≥0∞) ∂(gameMeasure ν (constSize fun _ ↦ 0) ν
      (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate) T)) / ENNReal.ofReal (Real.log T)) atTop
      (𝓝 (unitGridKs M (ν a) (bestMean ν))⁻¹) ∧
    K⁻¹ < (unitGridKs M (ν a) (bestMean ν))⁻¹ := by
  sorry

end Incognita.Statements.P013
