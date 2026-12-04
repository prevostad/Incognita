/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.DriftSets

/-! # P008, `lem:classes`: inclusions between the drift sets and the consistency classes

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open ProbabilityTheory Incognita.TransferBandits

namespace Incognita.Statements.P008

/-- [INC-P008, Lemma `lem:classes`] Let `K ≥ 2` and `L ∈ (0, ∞)^K`. Then
`𝒫^<_L ⊆ 𝒫_L ⊆ 𝒫^+_L` and `𝒫^<_L ⊆ 𝒫^{+,<}_L ⊆ 𝒫^+_L`, `ℐ₁ ⊆ ℐ₂` implies `𝒞(ℐ₂) ⊆ 𝒞(ℐ₁)` (hence
the reverse inclusions among the four consistency classes), every bandit algorithm `σ` consistent on
`𝒫^K` has source-ignoring learner `π^σ ∈ 𝒞(𝒫^K × 𝒫^K)` (hence in all four classes), and such
algorithms exist.

Differences of form with the paper:
* Arms are a finite type `α` with `[Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α]` and `2 ≤ Fintype.card α` (the standing assumption `K ≥ 2` of
  `def:instance`, which ensures `Nonempty α`).
* The four drift sets are `meanBand L`, `strictMeanBand L`, `oneSidedMeanBand L` and
  `strictOneSidedMeanBand L`; `𝒞(ℐ)` is `IsConsistentOn I`; consistency of a bandit algorithm `σ`
  on `𝒫^K` is `IsConsistentOnUnit σ` of [INC-P003]. -/
theorem drift_classes {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k) :
    (strictMeanBand L ⊆ meanBand L ∧ meanBand L ⊆ oneSidedMeanBand L ∧
      strictMeanBand L ⊆ strictOneSidedMeanBand L ∧
      strictOneSidedMeanBand L ⊆ oneSidedMeanBand L) ∧
    (∀ I₁ I₂ : Set (Kernel α ℝ × Kernel α ℝ), I₁ ⊆ I₂ →
      ∀ π : TransferAlgorithm α, IsConsistentOn I₂ π → IsConsistentOn I₁ π) ∧
    (∀ π : TransferAlgorithm α,
      (IsConsistentOn (oneSidedMeanBand L) π → IsConsistentOn (meanBand L) π) ∧
      (IsConsistentOn (meanBand L) π → IsConsistentOn (strictMeanBand L) π) ∧
      (IsConsistentOn (oneSidedMeanBand L) π → IsConsistentOn (strictOneSidedMeanBand L) π) ∧
      (IsConsistentOn (strictOneSidedMeanBand L) π → IsConsistentOn (strictMeanBand L) π)) ∧
    (∀ σ : Learning.Algorithm Unit α ℝ, IsConsistentOnUnit σ →
      IsConsistentOn (unitBandits α ×ˢ unitBandits α) (TransferAlgorithm.ofAlgorithm σ) ∧
      IsConsistentOn (oneSidedMeanBand L) (TransferAlgorithm.ofAlgorithm σ) ∧
      IsConsistentOn (meanBand L) (TransferAlgorithm.ofAlgorithm σ) ∧
      IsConsistentOn (strictOneSidedMeanBand L) (TransferAlgorithm.ofAlgorithm σ) ∧
      IsConsistentOn (strictMeanBand L) (TransferAlgorithm.ofAlgorithm σ)) ∧
    (∃ σ : Learning.Algorithm Unit α ℝ, IsConsistentOnUnit σ) := by
  sorry

end Incognita.Statements.P008
