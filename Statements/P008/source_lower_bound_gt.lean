/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.TransferBandits.Consistency
public import Incognita.TransferBandits.PriorGame
public import LMLExplore.Bandits.LaiRobbins

/-! # P008, `cor:source`(ii): Theorem 2(ii) of [PMRM26]

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Bandits Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P008

/-- [INC-P008, Corollary `cor:source`(ii)] (Theorem 2(ii) of [PMRM26] in the setting of [INC-P003])
Under the setting of `cor:source`, for every arm `a ≠ aStar` with `μ'_a > μ_{aStar} - L_a`,
`liminf_{T → ∞} E[N_a(T)] / ln T ≥ 1 / 𝒦_inf(ν_a, μ_{aStar})`.

Differences of form with the paper: the same conventions as `source_lower_bound_le`
(`cor:source`(i)): finite type `α` with `2 ≤ Fintype.card α`; unique optimal arm `aStar`; objects of
[INC-P003] and [INC-P006]; expectations, ratios and `liminf` in `ℝ≥0∞`, with `1 / ∞ = 0` when
`μ_{aStar} = 1`. -/
theorem source_lower_bound_gt {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {π : TransferAlgorithm α} (hπ : IsConsistent L π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L)
    {aStar : α} (haStar : ∀ k, k ≠ aStar → (ν k)[id] < (ν aStar)[id])
    (f : ℕ → ℕ) (g : ℕ → PriorStrategy α)
    {a : α} (ha : a ≠ aStar)
    (hμ' : (ν aStar)[id] - L a < (ν' a)[id]) :
    1 / dInf Incognita.BatchedBandits.unitLaws (ν a) ((ν aStar)[id]) ≤
    liminf (fun T : ℕ ↦
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' ((g T).counts (f T)) ν π T)) /
        ENNReal.ofReal (Real.log T)) atTop := by
  sorry

end Incognita.Statements.P008
