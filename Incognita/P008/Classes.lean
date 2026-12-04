/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P003.SourceIgnoring
public import Incognita.TransferBandits.DriftSets
public import Incognita.TransferBandits.Means

/-! # P008, `lem:classes`: inclusions between the drift sets and the consistency classes

Proof of the frozen statement `Incognita.Statements.P008.drift_classes`
[INC-P008, Lemma `lem:classes`].

## Main statements

* `strictMeanBand_subset_meanBand`, `strictMeanBand_subset_strictOneSidedMeanBand`: the two
  inclusions of `𝒫^<_L` not yet in `Incognita/TransferBandits/DriftSets.lean`.
* `isConsistentOn_anti`: `ℐ₁ ⊆ ℐ₂` implies `𝒞(ℐ₂) ⊆ 𝒞(ℐ₁)`.
* `ofAlgorithm_isConsistentOn_unitBandits`: the source-ignoring learner of a bandit algorithm
  consistent on `𝒫^K` is in `𝒞(𝒫^K × 𝒫^K)`, through [INC-P003, Proposition `prop:witness`]
  (`Incognita.P003.ofAlgorithm_isConsistent` with `L = 𝟏`, for which `𝒫_𝟏 = 𝒫^K × 𝒫^K`).
* `drift_classes`: the frozen statement.
-/

@[expose] public section

open ProbabilityTheory Learning Incognita.TransferBandits

namespace Incognita.P008

section Helpers

variable {α : Type*} [MeasurableSpace α]

/-- `𝒫^<_L ⊆ 𝒫_L` [INC-P008, Lemma `lem:classes`]. -/
lemma strictMeanBand_subset_meanBand (L : α → ℝ) : strictMeanBand L ⊆ meanBand L :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, fun a ↦ (hp.2.2 a).le⟩

/-- `𝒫^<_L ⊆ 𝒫^{+,<}_L` [INC-P008, Lemma `lem:classes`]. -/
lemma strictMeanBand_subset_strictOneSidedMeanBand (L : α → ℝ) :
    strictMeanBand L ⊆ strictOneSidedMeanBand L :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, fun a ↦ (le_abs_self _).trans_lt (hp.2.2 a)⟩

/-- `ℐ₁ ⊆ ℐ₂` implies `𝒞(ℐ₂) ⊆ 𝒞(ℐ₁)` [INC-P008, Lemma `lem:classes`]. -/
lemma isConsistentOn_anti {I₁ I₂ : Set (Kernel α ℝ × Kernel α ℝ)} (h : I₁ ⊆ I₂)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I₂ π) : IsConsistentOn I₁ π :=
  fun ν ν' hνν' ↦ hπ ν ν' (h hνν')

/-- The source-ignoring learner `π^σ` of a bandit algorithm `σ` consistent on `𝒫^K` is in
`𝒞(𝒫^K × 𝒫^K)` [INC-P008, Lemma `lem:classes`]: by [INC-P003, Proposition `prop:witness`] it is in
`𝒞_𝟏`, and `𝒫_𝟏 = 𝒫^K × 𝒫^K`. -/
lemma ofAlgorithm_isConsistentOn_unitBandits [Fintype α] [DecidableEq α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {σ : Algorithm Unit α ℝ}
    (hσ : IsConsistentOnUnit σ) :
    IsConsistentOn (unitBandits α ×ˢ unitBandits α) (TransferAlgorithm.ofAlgorithm σ) := by
  have h1 := (Incognita.P003.ofAlgorithm_isConsistent hK hσ).1
  rwa [← isConsistentOn_meanBand_iff, meanBand_eq_of_one_le (fun _ ↦ le_rfl)] at h1

end Helpers

/-- [INC-P008, Lemma `lem:classes`] Inclusions between the four drift sets, the reverse inclusions
between their consistency classes, membership of the source-ignoring learners of algorithms
consistent on `𝒫^K` in every class, and existence of such algorithms (KL-UCB). The hypothesis
`0 < L` is not used. -/
theorem drift_classes {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (_hL : ∀ k, 0 < L k) :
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
  have h1 := strictMeanBand_subset_meanBand L
  have h2 := meanBand_subset_oneSidedMeanBand L
  have h3 := strictMeanBand_subset_strictOneSidedMeanBand L
  have h4 := strictOneSidedMeanBand_subset_oneSidedMeanBand L
  have hU : oneSidedMeanBand L ⊆ unitBandits α ×ˢ unitBandits α := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  refine ⟨⟨h1, h2, h3, h4⟩, fun _ _ h _ ↦ isConsistentOn_anti h,
    fun _ ↦ ⟨isConsistentOn_anti h2, isConsistentOn_anti h1, isConsistentOn_anti h4,
      isConsistentOn_anti h3⟩, fun σ hσ ↦ ?_, ?_⟩
  · have h := ofAlgorithm_isConsistentOn_unitBandits hK hσ
    exact ⟨h, isConsistentOn_anti hU h, isConsistentOn_anti (h2.trans hU) h,
      isConsistentOn_anti (h4.trans hU) h, isConsistentOn_anti (h1.trans (h2.trans hU)) h⟩
  · have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    exact ⟨LMLExplore.Bandits.klucb, Relations.isConsistentOnUnit_klucb⟩

end Incognita.P008
