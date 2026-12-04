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

/-! # P008, `thm:main`(i): lower bound when `μ'_a < μ⋆ - L_a`

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Bandits Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P008

/-- [INC-P008, Theorem `thm:main`(i)] Let `K ≥ 2`, `L ∈ (0, ∞)^K`, let `ℐ` be one of the four
drift sets `𝒫_L`, `𝒫^<_L`, `𝒫^+_L`, `𝒫^{+,<}_L`, let `π ∈ 𝒞(ℐ)`, `(ν, ν') ∈ ℐ`, and let `ρ` be a
source strategy with finite expected sizes `E_{ν'}[N'^{(T)}_k] < ∞` for every arm `k` and horizon
`T ≥ 1`. For a suboptimal arm `a` of `ν` with `μ'_a < μ⋆ - L_a`, we have `𝒦_a ∈ (0, ∞]`,
`𝒦'_a ∈ (0, ∞)`, and
`liminf_{T → ∞} E[N_a(T)] / ln T ≥ (1 / 𝒦_a) liminf_{T → ∞} (1 - 𝒦'_a E_{ν'}[N'^{(T)}_a] / ln T)_+`.

Differences of form with the paper:
* Arms are a finite type `α` with `[Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]`
  and `2 ≤ Fintype.card α` (the paper's `K ≥ 2`).
* Instances, source space, size rules, source strategies, transfer learners and the law of the game
  are those of [INC-P003] (0-based rounds and stacks; `ρ` is indexed by all `T : ℕ`, the finite-mean
  hypothesis being stated for `1 ≤ T`).
* Means are Bochner integrals `(ν k)[id]`, `μ⋆` is `bestMean ν = ⨆ k, (ν k)[id]`, and
  `𝒦_inf(P, μ)` is `dInf Incognita.BatchedBandits.unitLaws P μ` in `ℝ≥0∞` (as in [INC-P006]).
* Expectations of counts and sizes are Lebesgue integrals `∫⁻` in `ℝ≥0∞`, and the ratios and
  `liminf` are taken in `ℝ≥0∞` (at `T ≤ 1`, `ENNReal.ofReal (Real.log T) = 0`, which does not
  affect `liminf` along `atTop`). Truncated subtraction `1 - u` in `ℝ≥0∞` is exact for `(1 - u)_+`,
  and division by `∞` in `ℝ≥0∞` is `0`, matching the paper's conventions (`c / ∞ := 0`,
  `0 · ∞ := 0`). -/
theorem lower_bound_lt {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (hfin : ∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    {a : α} (ha : (ν a)[id] < bestMean ν) (hμ' : (ν' a)[id] < bestMean ν - L a) :
    0 < dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ∧
      0 < dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) ∧
      dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) < ∞ ∧
      (liminf (fun T : ℕ ↦
          1 - dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) *
            ((∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')) /
              ENNReal.ofReal (Real.log T))) atTop) /
        dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
      liminf (fun T : ℕ ↦
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
          ENNReal.ofReal (Real.log T)) atTop := by
  sorry

end Incognita.Statements.P008
