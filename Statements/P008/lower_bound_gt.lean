/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.TransferBandits.DriftSets
public import Incognita.TransferBandits.LawDrift
public import LMLExplore.Bandits.LaiRobbins

/-! # P008, `thm:main`(ii): lower bound when `μ'_a > μ⋆ - L_a`

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Bandits Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P008

/-- [INC-P008, Theorem `thm:main`(ii)] Under the hypotheses of `thm:main`, if `μ'_a > μ⋆ - L_a`,
then `𝒦_a ∈ (0, ∞]`, `𝒦'_a = 0`, and `liminf_{T → ∞} E[N_a(T)] / ln T ≥ 1 / 𝒦_a`.

Differences of form with the paper: the same conventions as `lower_bound_lt` (`thm:main`(i)):
finite type `α` with `2 ≤ Fintype.card α`; objects of [INC-P003] and [INC-P006]; expectations,
ratios and `liminf` in `ℝ≥0∞` (with `1 / ∞ = 0`, matching the paper's `c / ∞ := 0`). -/
theorem lower_bound_gt {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (hfin : ∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    {a : α} (ha : (ν a)[id] < bestMean ν) (hμ' : bestMean ν - L a < (ν' a)[id]) :
    0 < dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ∧
      dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) = 0 ∧
      1 / dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
      liminf (fun T : ℕ ↦
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
          ENNReal.ofReal (Real.log T)) atTop := by
  sorry

end Incognita.Statements.P008
