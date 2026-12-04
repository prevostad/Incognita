/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # P008, `prop:fixed`: change of measure with a source

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P008

/-- [INC-P008, Proposition `prop:fixed`] Let `K ≥ 2`, `N'` a size rule, `π` a transfer learner,
`T ≥ 1`, `a` an arm, and `(ν, ν')`, `(ν₂, ν₂')` two pairs of `𝒫^K × 𝒫^K` agreeing on every arm
`k ≠ a`, with `E_{ν'}[N'_k] < ∞` for every `k`. Then
`E_{ν'}[N'_a] KL(ν'_a, ν₂'_a) + E[N_a(T)] KL(ν_a, ν₂_a)`
`≥ (1 - E[N_a(T)] / T) ln(T / ∑_{k ≠ a} Ẽ[N_k(T)]) - ln 2`,
with `ln(T / 0) := ∞` and `0 · ∞ := 0`.

Differences of form with the paper:
* Arms are a finite type `α` with `[Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α]` and `2 ≤ Fintype.card α`; the sum over `k ≠ a` is over
  `Finset.univ.erase a`.
* Expectations of counts and sizes are Lebesgue integrals `∫⁻` in `ℝ≥0∞`, and `KL` is Mathlib's
  `klDiv` in `ℝ≥0∞` (with `0 * ∞ = 0`), matching [INC-P003].
* The inequality is stated in `EReal` (since the right-hand side can be as low as `-ln 2`): the
  logarithm `ln(T / S)` is Mathlib's `ENNReal.log ((T : ℝ≥0∞) / S)`, which equals `⊤` when `S = 0`
  (since `1 ≤ T`) and `Real.log (T / S)` when `S > 0`; multiplication in `EReal` satisfies
  `0 * ⊤ = 0`, matching the paper's conventions. -/
theorem change_of_measure {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {N : SourceSpace α → α → ℕ} (hN : IsSizeRule N) (π : TransferAlgorithm α)
    {T : ℕ} (hT : 1 ≤ T) (a : α)
    {ν ν' ν₂ ν₂' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α)
    (hν₂ : ν₂ ∈ unitBandits α) (hν₂' : ν₂' ∈ unitBandits α)
    (hdiff : ∀ k, k ≠ a → ν₂ k = ν k ∧ ν₂' k = ν' k)
    (hfin : ∀ k, ∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) :
    ((1 - (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T)) / (T : ℝ≥0∞) : ℝ≥0∞) :
        EReal) *
      ENNReal.log ((T : ℝ≥0∞) /
        ∑ k ∈ Finset.univ.erase a,
          ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν₂' N ν₂ π T)) -
      (Real.log 2 : EReal) ≤
    (((∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν')) * klDiv (ν' a) (ν₂' a) +
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T)) *
        klDiv (ν a) (ν₂ a) : ℝ≥0∞) : EReal) := by
  sorry

end Incognita.Statements.P008
