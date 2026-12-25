/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.DriftSets

/-! # Drift conditions with several sources

The classes of [INC-P016, def:drift] (paper `P016-value-of-source-data`). With sources indexed by
`β` (`β = Fin m` in the paper), the source stacks are indexed by `α × β`: the pair `(k, i)` is the
stack of the source `i` for the arm `k`. The four classes ask one of the four mean-drift conditions
of [INC-P003] and [INC-P008] of every source, with the bounds of that source.

## Main definitions

* `severalSourceClass B L`: every source `i` satisfies the drift condition `B` with the bounds
  `k ↦ L (k, i)`. The classes `Θ_m`, `Θ_m^<`, `Θ_m^+` and `Θ_m^{+,<}` are the cases `B = meanBand`,
  `strictMeanBand`, `oneSidedMeanBand` and `strictOneSidedMeanBand`.

## Main statements

* `mem_severalSourceClass_meanBand`, `mem_severalSourceClass_strictMeanBand`,
  `mem_severalSourceClass_oneSidedMeanBand`, `mem_severalSourceClass_strictOneSidedMeanBand` (known
  cases): the four classes as in the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Incognita.TransferBandits

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **drift class with several sources** [INC-P016, def:drift]: the pairs `(ν, ν')` of target
laws and of source laws indexed by `α × β` such that, for every source `i`, the pair of `ν` and of
the laws `k ↦ ν' (k, i)` of this source (Mathlib's `Kernel.sectL`) is in the drift set `B` of one
source, with the bounds `k ↦ L (k, i)`. -/
def severalSourceClass (B : (α → ℝ) → Set (Kernel α ℝ × Kernel α ℝ)) (L : α × β → ℝ) :
    Set (Kernel α ℝ × Kernel (α × β) ℝ) :=
  {p | ∀ i, (p.1, p.2.sectL i) ∈ B fun k ↦ L (k, i)}

/-- The source laws of `α × β` are laws on `[0, 1]` if and only if those of every source are. -/
lemma mem_unitBandits_prod_iff {ν' : Kernel (α × β) ℝ} :
    ν' ∈ unitBandits (α × β) ↔ ∀ i, ν'.sectL i ∈ unitBandits α := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨⟨fun p ↦ ?_⟩, fun p ↦ ?_⟩⟩
  · have := h.1
    exact ⟨inferInstance, fun k ↦ h.2 (k, i)⟩
  · have := (h p.2).1
    exact this.isProbabilityMeasure p.1
  · exact (h p.2).2 p.1

/-- For at least one source and a drift set `B` of one source given by a condition `R` on the means
and the bound of each arm, the class with several sources asks `R` of every arm and source. -/
lemma mem_severalSourceClass_iff [Nonempty β] {B : (α → ℝ) → Set (Kernel α ℝ × Kernel α ℝ)}
    {R : ℝ → ℝ → ℝ → Prop} (hB : ∀ L p, p ∈ B L ↔
      p.1 ∈ unitBandits α ∧ p.2 ∈ unitBandits α ∧ ∀ k, R (p.1 k)[id] (p.2 k)[id] (L k))
    {L : α × β → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × β) ℝ} :
    (ν, ν') ∈ severalSourceClass B L ↔ ν ∈ unitBandits α ∧ ν' ∈ unitBandits (α × β) ∧
      ∀ k i, R (ν k)[id] (ν' (k, i))[id] (L (k, i)) := by
  simp only [severalSourceClass, Set.mem_ofPred_eq, hB, mem_unitBandits_prod_iff,
    Kernel.sectL_apply]
  exact ⟨fun h ↦ ⟨(h (Classical.arbitrary β)).1, fun i ↦ (h i).2.1, fun k i ↦ (h i).2.2 k⟩,
    fun h i ↦ ⟨h.1, h.2.1 i, fun k ↦ h.2.2 k i⟩⟩

variable [Nonempty β] {L : α × β → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × β) ℝ}

/-- Known case: the class `Θ_m` [INC-P016, def:drift], `|μ_k - m(ν^{(i)}_k)| ≤ L^{(i)}_k`. -/
lemma mem_severalSourceClass_meanBand : (ν, ν') ∈ severalSourceClass meanBand L ↔
    ν ∈ unitBandits α ∧ ν' ∈ unitBandits (α × β) ∧
      ∀ k i, |(ν k)[id] - (ν' (k, i))[id]| ≤ L (k, i) :=
  mem_severalSourceClass_iff (R := fun x y l ↦ |x - y| ≤ l) fun _ _ ↦ Iff.rfl

/-- Known case: the class `Θ_m^<` [INC-P016, def:drift], `|μ_k - m(ν^{(i)}_k)| < L^{(i)}_k`. -/
lemma mem_severalSourceClass_strictMeanBand : (ν, ν') ∈ severalSourceClass strictMeanBand L ↔
    ν ∈ unitBandits α ∧ ν' ∈ unitBandits (α × β) ∧
      ∀ k i, |(ν k)[id] - (ν' (k, i))[id]| < L (k, i) :=
  mem_severalSourceClass_iff (R := fun x y l ↦ |x - y| < l) fun _ _ ↦ Iff.rfl

/-- Known case: the class `Θ_m^+` [INC-P016, def:drift], `μ_k - m(ν^{(i)}_k) ≤ L^{(i)}_k`. -/
lemma mem_severalSourceClass_oneSidedMeanBand :
    (ν, ν') ∈ severalSourceClass oneSidedMeanBand L ↔ ν ∈ unitBandits α ∧
      ν' ∈ unitBandits (α × β) ∧ ∀ k i, (ν k)[id] - (ν' (k, i))[id] ≤ L (k, i) :=
  mem_severalSourceClass_iff (R := fun x y l ↦ x - y ≤ l) fun _ _ ↦ Iff.rfl

/-- Known case: the class `Θ_m^{+,<}` [INC-P016, def:drift], `μ_k - m(ν^{(i)}_k) < L^{(i)}_k`. -/
lemma mem_severalSourceClass_strictOneSidedMeanBand :
    (ν, ν') ∈ severalSourceClass strictOneSidedMeanBand L ↔ ν ∈ unitBandits α ∧
      ν' ∈ unitBandits (α × β) ∧ ∀ k i, (ν k)[id] - (ν' (k, i))[id] < L (k, i) :=
  mem_severalSourceClass_iff (R := fun x y l ↦ x - y < l) fun _ _ ↦ Iff.rfl

end Incognita.TransferBandits
