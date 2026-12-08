/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.DriftSets
public import Incognita.TransferBandits.LawDrift
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # P008, `lem:rate` (second claim): logarithmic rate under the alternative instance

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P008

/-- [INC-P008, Lemma `lem:rate`, second claim] Let `ℐ ⊆ 𝒫^K × 𝒫^K`, `π ∈ 𝒞(ℐ)`, `ρ` a source
strategy, and `a` an arm. If `(ν₂, ν₂') ∈ ℐ` and every arm `k ≠ a` is suboptimal for `ν₂`, then
for every `c ∈ (0, 1)` there is `T₀` such that, for every `T ≥ T₀`,
`ln(T / ∑_{k ≠ a} E_{ν₂',ρ,ν₂,π}[N_k(T)]) ≥ (1 - c) ln T`.

Differences of form with the paper:
* Arms are a finite type `α` with `[Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α]` and `2 ≤ Fintype.card α` (`[DecidableEq α]` for
  `Finset.univ.erase a`); the paper's exponent `α ∈ (0, 1)` is renamed `c` to avoid clashing with
  the arm type `α`.
* Expectations of counts are Lebesgue integrals `∫⁻` in `ℝ≥0∞`, and the logarithm is Mathlib's
  `ENNReal.log` in `EReal` (matching `change_of_measure`): for `T ≥ 1`, `T / 0 = ⊤` and
  `ENNReal.log ⊤ = ⊤`, matching the paper's convention `ln(T / 0) := ∞`. Any valid `T₀`
  automatically satisfies `1 ≤ T₀` because `ENNReal.log (0 / 0) = ⊥`. -/
theorem consistency_rate_alt {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {I : Set (Kernel α ℝ × Kernel α ℝ)} (hI : I ⊆ unitBandits α ×ˢ unitBandits α)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (a : α) {ν₂ ν₂' : Kernel α ℝ} (h₂ : (ν₂, ν₂') ∈ I)
    (hopt : ∀ k, k ≠ a → (ν₂ k)[id] < bestMean ν₂)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      (((1 - c) * Real.log T : ℝ) : EReal) ≤
        ENNReal.log ((T : ℝ≥0∞) / ∑ k ∈ Finset.univ.erase a,
          ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν₂' (ρ T) ν₂ π T)) := by
  sorry

end Incognita.Statements.P008
