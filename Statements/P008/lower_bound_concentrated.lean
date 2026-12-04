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

/-! # P008, `cor:concentration`: lower bound for concentrated source sizes

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Bandits Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P008

/-- [INC-P008, Corollary `cor:concentration`] Under the hypotheses of `thm:main`, assuming
`μ'_a ≠ μ⋆ - L_a` or `limsup_{T → ∞} E_{ν'}[N'^{(T)}_a] / ln T < ∞`, if
`E_{ν'} |N'^{(T)}_a - E_{ν'}[N'^{(T)}_a]| / ln T → 0`, then
`liminf_{T → ∞} E[N_a(T)] / ln T ≥ (1 / 𝒦_a) liminf_{T → ∞} E_{ν'}[(1 - 𝒦'_a N'^{(T)}_a / ln T)_+]`.

Differences of form with the paper:
* Same conventions as `lower_bound_lt` (`thm:main`(i)): finite type `α` with `2 ≤ Fintype.card α`;
  objects of [INC-P003] and [INC-P006]; the conclusion is in `ℝ≥0∞` using Lebesgue integrals `∫⁻`
  and truncated subtraction `1 - u` (exact for `(1 - u)_+`), with `c / ∞ = 0`.
* The concentration hypothesis uses Bochner integrals in `ℝ`; for `T ≥ 1`, `N'^{(T)}_a` is
  integrable under `sourceMeasure ν'` by `hρ` and `hfin`, so the Bochner integrals are exact, and
  `T ≤ 1` does not affect the limit along `atTop`. -/
theorem lower_bound_concentrated {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (hfin : ∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    {a : α} (ha : (ν a)[id] < bestMean ν)
    (hbd : (ν' a)[id] ≠ bestMean ν - L a ∨
      limsup (fun T : ℕ ↦
        (∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')) / ENNReal.ofReal (Real.log T)) atTop < ∞)
    (hconc : Tendsto (fun T : ℕ ↦
        (∫ ω, |(ρ T ω a : ℝ) - ∫ ω', (ρ T ω' a : ℝ) ∂(sourceMeasure ν')| ∂(sourceMeasure ν')) /
          Real.log T) atTop (𝓝 0)) :
    (liminf (fun T : ℕ ↦
        ∫⁻ ω, (1 - dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) *
          ((ρ T ω a : ℝ≥0∞) / ENNReal.ofReal (Real.log T))) ∂(sourceMeasure ν')) atTop) /
      dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
    liminf (fun T : ℕ ↦
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
        ENNReal.ofReal (Real.log T)) atTop := by
  sorry

end Incognita.Statements.P008
