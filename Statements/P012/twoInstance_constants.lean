/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, `cor:two`: the class `Θ_p` and its constants

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:two`, the class and the constants] Let `p ∈ (1/2, 1)` and
`k_p = log (1 / (1 - p))`. The class `Θ_p = {θ°, θ^p}` satisfies Assumption `ass:class`, with
`C(θ°) = 1 / (2 k_p)` and `C(θ^p) = 0`, and the allocation `w^p = (0, 1 / k_p)` is covering, with
`c_{w^p} = C` on `Θ_p`.

Differences of form with the paper: those of the class, listed in the docstring of
`Incognita.Statements.P012.boundary_le_structured`. `Θ_p` is `{twoArmInstance 0, twoArmInstance p}`
on the arms `Bool`: arm `1` of the paper is `true`, arm `2` is `false`, `θ° = twoArmInstance 0`,
`θ^p = twoArmInstance p`, `p` in the unit interval; `k_p` is `Real.log (1 / (1 - p)) > 0`. `Θ_p`,
`k_p` and `w^p` are the variables `Θ`, `k` and `w`, given by their defining equations `hΘ`, `hk` and
`hw`. `w^p : Bool → ℝ≥0` is `0` at `true` and `k_p⁻¹` at `false` (`Real.toNNReal` of the positive
number `k_p`); the real cost `c_{w^p}(θ)` is compared with `C(θ) ∈ ℝ≥0∞` through
`ENNReal.ofReal`. -/
theorem Incognita.Statements.P012.twoInstance_constants {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance 0,
      Incognita.BatchedBandits.twoArmInstance p})
    {k : ℝ} (hk : k = Real.log (1 / (1 - (p : ℝ))))
    {w : Bool → NNReal} (hw : w = fun b ↦ if b then 0 else k.toNNReal⁻¹) :
    Incognita.BatchedBandits.IsStructuredClass Θ ∧
    Incognita.BatchedBandits.structuredConstant Θ
      (Incognita.BatchedBandits.twoArmInstance 0) = ENNReal.ofReal (1 / (2 * k)) ∧
    Incognita.BatchedBandits.structuredConstant Θ
      (Incognita.BatchedBandits.twoArmInstance p) = 0 ∧
    Incognita.BatchedBandits.IsCovering Θ w ∧
    ∀ θ ∈ Θ,
      ENNReal.ofReal (Incognita.BatchedBandits.allocationCost w θ) =
        Incognita.BatchedBandits.structuredConstant Θ θ := by
  sorry
