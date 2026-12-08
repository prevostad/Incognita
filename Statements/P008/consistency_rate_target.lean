/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.DriftSets
public import Incognita.TransferBandits.LawDrift

/-! # P008, `lem:rate` (first claim): pull-count rate under the target instance

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped Topology

namespace Incognita.Statements.P008

/-- [INC-P008, Lemma `lem:rate`, first claim] Let `ℐ ⊆ 𝒫^K × 𝒫^K`, `π ∈ 𝒞(ℐ)`, `ρ` a source
strategy, and `a` an arm. If `(ν, ν') ∈ ℐ` and `a` is suboptimal for `ν`, then
`lim_{T → ∞} E_{ν',ρ,ν,π}[N_a(T)] / T = 0`.

Differences of form with the paper:
* Arms are a finite type `α` with `[Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]`
  and `2 ≤ Fintype.card α` (the standing assumption of `def:instance`).
* Source strategies `ρ` are indexed by all `T : ℕ` (the value at `T = 0` plays no role in the
  limit as `T → ∞`), rounds and stacks are 0-based ([INC-P003]), and the expectation
  `E_{ν',ρ,ν,π}[N_a(T)]` is the Bochner integral of `(onlineCount a x.2 : ℝ)` under
  `gameMeasure ν' (ρ T) ν π T`, matching `IsConsistentOn`. -/
theorem consistency_rate_target {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {I : Set (Kernel α ℝ × Kernel α ℝ)} (hI : I ⊆ unitBandits α ×ˢ unitBandits α)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (a : α) {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I) (ha : (ν a)[id] < bestMean ν) :
    Tendsto (fun T : ℕ ↦
      (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / T) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P008
