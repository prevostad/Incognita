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

/-! # P008, `cor:source`(i): Theorem 2(i) of [PMRM26]

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Bandits Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P008

/-- [INC-P008, Corollary `cor:source`(i)] (Theorem 2(i) of [PMRM26] in the setting of [INC-P003])
Let `K ≥ 2`, `L ∈ (0, ∞)^K`, `π ∈ 𝒞_L`, `(ν, ν') ∈ 𝒫_L` with a unique optimal arm `aStar`, and for
each horizon `T` let `N'^{(T)}` be the counts of a prior bandit game over `f(T)` rounds. For every
arm `a ≠ aStar`, if `μ'_a ≤ μ_{aStar} - L_a` and `limsup_{T → ∞} E_{ν'}[N'^{(T)}_a] / ln T < ∞`,
then
`liminf_{T → ∞} E[N_a(T)] / ln T ≥`
`liminf_{T → ∞} (1 - E_{ν'}[N'^{(T)}_a] / ln T · 𝒦_inf(ν'_a, μ_{aStar} - L_a))_+`
`/ 𝒦_inf(ν_a, μ_{aStar})`.

Differences of form with the paper:
* Arms are a finite type `α` with `[Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α]` and `2 ≤ Fintype.card α`; the paper's arm `1` is the unique optimal
  arm `aStar : α`.
* `𝒞_L` and `𝒫_L` are `IsConsistent L` and `meanBand L` of [INC-P003]; each prior bandit game is
  `g T : PriorStrategy α` played over `f T` rounds (indexed by all `T : ℕ`; `T = 0` plays no role).
* Expectations, ratios, `limsup` and `liminf` are taken in `ℝ≥0∞`, with truncated subtraction
  `1 - u` for `(1 - u)_+` and `c / ∞ = 0` (matching the paper's convention when `μ_{aStar} = 1`).
* As recorded in [INC-P008], transfer learners observe the source data `D` rather than the
  interleaving order of the prior bandit game. -/
theorem source_lower_bound_le {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {π : TransferAlgorithm α} (hπ : IsConsistent L π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L)
    {aStar : α} (haStar : ∀ k, k ≠ aStar → (ν k)[id] < (ν aStar)[id])
    (f : ℕ → ℕ) (g : ℕ → PriorStrategy α)
    {a : α} (ha : a ≠ aStar)
    (hμ' : (ν' a)[id] ≤ (ν aStar)[id] - L a)
    (hbd : limsup (fun T : ℕ ↦
      (∫⁻ ω, ((g T).counts (f T) ω a : ℝ≥0∞) ∂(sourceMeasure ν')) /
        ENNReal.ofReal (Real.log T)) atTop < ∞) :
    (liminf (fun T : ℕ ↦
        1 - dInf Incognita.BatchedBandits.unitLaws (ν' a) ((ν aStar)[id] - L a) *
          ((∫⁻ ω, ((g T).counts (f T) ω a : ℝ≥0∞) ∂(sourceMeasure ν')) /
            ENNReal.ofReal (Real.log T))) atTop) /
      dInf Incognita.BatchedBandits.unitLaws (ν a) ((ν aStar)[id]) ≤
    liminf (fun T : ℕ ↦
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' ((g T).counts (f T)) ν π T)) /
        ENNReal.ofReal (Real.log T)) atTop := by
  sorry

end Incognita.Statements.P008
