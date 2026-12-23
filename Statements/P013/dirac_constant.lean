/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift
public import Mathlib.MeasureTheory.Measure.DiracProba

/-! # P013, prop:dirac: an explicit constant for Dirac laws

[INC-P013, Proposition (prop:dirac)]. Let `0 < z < μ₁ < 1`, `L ∈ (0, ∞)²`, `K = 2`,
`ν₁ = ν'₁ = δ_{μ₁}` and `ν₂ = ν'₂ = δ_z`. Then `(ν, ν') ∈ Θ`, `μ⋆ = μ₁`,
`𝒦_inf(δ_z, μ⋆) = log ((1 - z)/(1 - μ⋆))`, and, for every `c ≥ 0`,
`D₂(c) = (1 - c Λ_d)_+ / log ((1 - z)/(1 - μ⋆))`, where
`Λ_d = (log ((1 - z)/(1 - μ⋆ + L₂ (1 - z))))_+` for the total variation and the Kolmogorov distance,
and `Λ_d = (log ((1 - z)/(1 - μ⋆ + L₂)))_+` for `W₁` and the mean gap. In particular, if
`μ⋆ - z ≤ L₂ < (μ⋆ - z)/(1 - z)`, then `D₂(c) = 1/𝒦_inf(δ_z, μ⋆)` for every `c` when `d` is `W₁` or
the mean gap, whereas `D₂(c) < 1/𝒦_inf(δ_z, μ⋆)` for every `c > 0` and `D₂(c) = 0` for every
`c ≥ 1/Λ_d` when `d` is the total variation or the Kolmogorov distance.

Form: the arms are the two elements `i` (the paper's arm `1`) and `a` (arm `2`) of a type `α` of
cardinality `2`, and `ν' = ν`. `Lam1` names `Λ_d` for the total variation and the Kolmogorov
distance, and `Lam2` for `W₁` and the mean gap. `𝒦_inf` is LMLExplore's `kInfUpper` over
`unitIntervalLaws`, equal to `ENNReal.ofReal` of a positive logarithm; it is replaced by this value
`Kinf` in the claims on `D₂`. "For every `c`" is for every `c ≥ 0`, the domain of `D₂`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Proposition `prop:dirac`] On the instance `(δ_{μ₁}, δ_z)`, with the same source laws,
the constant splits into a target term and a source term, for each of the four distances; total
variation and the Kolmogorov distance can gain where `W₁` and the mean gap do not. -/
theorem dirac_constant {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : Fintype.card α = 2) {i a : α} (hia : i ≠ a) {z μ₁ : ℝ} (hz : 0 < z) (hzμ : z < μ₁)
    (hμ₁ : μ₁ < 1) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν : Kernel α ℝ}
    (hνi : ν i = Measure.dirac μ₁) (hνa : ν a = Measure.dirac z) {Kinf Lam1 Lam2 : ℝ}
    (hKinf : Kinf = Real.log ((1 - z) / (1 - μ₁)))
    (hLam1 : Lam1 = max (Real.log ((1 - z) / (1 - μ₁ + L a * (1 - z)))) 0)
    (hLam2 : Lam2 = max (Real.log ((1 - z) / (1 - μ₁ + L a))) 0) :
    (∀ 𝓕 ∈ unitDistanceClasses, (ν, ν) ∈ unitDriftClass 𝓕 L) ∧
    bestMean ν = μ₁ ∧
    kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
      (diracProba z) μ₁ = ENNReal.ofReal Kinf ∧
    (∀ 𝓕, 𝓕 = unitTvClass ∨ 𝓕 = unitKsClass → ∀ c : ℝ, 0 ≤ c →
      unitArmConstant 𝓕 L ν ν a c = max (1 - c * Lam1) 0 / Kinf) ∧
    (∀ 𝓕, 𝓕 = unitW1Class ∨ 𝓕 = unitMeanClass → ∀ c : ℝ, 0 ≤ c →
      unitArmConstant 𝓕 L ν ν a c = max (1 - c * Lam2) 0 / Kinf) ∧
    (μ₁ - z ≤ L a → L a < (μ₁ - z) / (1 - z) →
      (∀ 𝓕, 𝓕 = unitW1Class ∨ 𝓕 = unitMeanClass → ∀ c : ℝ, 0 ≤ c →
        unitArmConstant 𝓕 L ν ν a c = 1 / Kinf) ∧
      ∀ 𝓕, 𝓕 = unitTvClass ∨ 𝓕 = unitKsClass →
        (∀ c : ℝ, 0 < c → unitArmConstant 𝓕 L ν ν a c < 1 / Kinf) ∧
        ∀ c : ℝ, 1 / Lam1 ≤ c → unitArmConstant 𝓕 L ν ν a c = 0) := by
  sorry

end Incognita.Statements.P013
