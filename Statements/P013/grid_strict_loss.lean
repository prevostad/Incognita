/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitGridConstant
public import Mathlib.MeasureTheory.Measure.DiracProba

/-! # P013, lem:strict-loss: a strict loss on the grid

[INC-P013, Lemma (lem:strict-loss)]. Let `M ≥ 2`, `j ∈ {0, …, M-2}`, `x ∈ (j/M, (j+1)/M)`,
`μ₁ ∈ [(j+1)/M, 1)`, `ν₁ = δ_{μ₁}`, `ν₂ = δ_x`, `u = j/M`, `v = (j+1)/M` and `θ = M x - j`. Then
`𝒦^(M)_2 ≤ (1-θ) log ((1-u)/(1-μ₁)) + θ log ((1-v)/(1-μ₁)) < log ((1-x)/(1-μ₁)) = 𝒦_inf(δ_x, μ₁)`.

Form: the best mean of the instance is `μ₁`, so `𝒦^(M)_2` is `unitGridKs M δ_x μ₁`. The bounds
`2 ≤ M` and `j ≤ M - 2` are `j + 2 ≤ M`. The first and last relations are in `ℝ≥0∞`, for nonnegative
reals (`u < v ≤ μ₁` and `x < μ₁`); the strict one is between reals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:strict-loss`] Rounding `δ_x`, for `x` strictly inside a cell of the grid,
strictly decreases the divergence to the laws of mean at least `μ₁`. -/
theorem grid_strict_loss {M j : ℕ} (hj : j + 2 ≤ M) {u v x θ μ₁ : ℝ} (hu : u = (j : ℝ) / M)
    (hv : v = ((j : ℝ) + 1) / M) (hx : x ∈ Set.Ioo u v) (hμ₁ : μ₁ ∈ Set.Ico v 1)
    (hθ : θ = (M : ℝ) * x - j) :
    unitGridKs M (Measure.dirac x) μ₁ ≤ ENNReal.ofReal
      ((1 - θ) * Real.log ((1 - u) / (1 - μ₁)) + θ * Real.log ((1 - v) / (1 - μ₁))) ∧
    (1 - θ) * Real.log ((1 - u) / (1 - μ₁)) + θ * Real.log ((1 - v) / (1 - μ₁)) <
      Real.log ((1 - x) / (1 - μ₁)) ∧
    kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
      (diracProba x) μ₁ = ENNReal.ofReal (Real.log ((1 - x) / (1 - μ₁))) := by
  sorry

end Incognita.Statements.P013
