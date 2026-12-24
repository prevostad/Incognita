/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Checks
public import Incognita.TransferBandits.UnitStacks

/-! # Checks of the notions on the stacks with values in `[0,1]`

Witnesses and exclusions (AGENTS.md section 6.4) for the definitions of
`Incognita/TransferBandits/UnitStacks.lean`.

## Main statements

* `isUnitSizeRule_constSize`, `not_isUnitSizeRule_peekSize`: a constant map is a size rule on the
  stacks with values in `[0,1]`; a map that reads a value and does not keep it is not one.
* `PriorStrategy.isUnitStoppingTime_const`, `PriorStrategy.not_isUnitStoppingTime_peek`: a constant
  time is a stopping time; a time that reads a value before any round is not one.
-/

@[expose] public section

open MeasureTheory

namespace Incognita.TransferBandits

variable {α : Type*}

/-- The point of the source space whose randomisation is `0` and whose stacks are constant equal to
`x ∈ [0,1]` is in `unitSourceSpace α`. -/
lemma const_mem_unitSourceSpace {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ((fun _ ↦ 0, fun _ _ ↦ x) : SourceSpace α) ∈ unitSourceSpace α :=
  fun _ _ ↦ hx

/-- Witness: a constant map is a size rule on the stacks with values in `[0,1]`. -/
lemma isUnitSizeRule_constSize (n : α → ℕ) :
    IsUnitSizeRule fun ω : unitSourceSpace α ↦ constSize n ω :=
  (isSizeRule_constSize n).isUnitSizeRule

/-- Exclusion: `peekSize a₁` is not a size rule on the stacks with values in `[0,1]`: the event
`{N' = 0}` reads the first value of the stack of `a₁`, outside the empty box. -/
lemma not_isUnitSizeRule_peekSize [DecidableEq α] (a₁ : α) :
    ¬ IsUnitSizeRule fun ω : unitSourceSpace α ↦ peekSize a₁ ω := by
  intro h
  obtain ⟨_, ⟨t, -, rfl⟩, ht⟩ := h.measurableSet_eq 0
  let ω₀ : unitSourceSpace α := ⟨_, const_mem_unitSourceSpace (x := 0) (by simp)⟩
  let ω₁ : unitSourceSpace α := ⟨_, const_mem_unitSourceSpace (x := 1) (by simp)⟩
  have h₀ : ω₀ ∈ {ω : unitSourceSpace α | peekSize a₁ ω = 0} := by
    ext a
    simp [peekSize, ω₀]
  have h₁ : ω₁ ∉ {ω : unitSourceSpace α | peekSize a₁ ω = 0} := by
    intro hω
    have := congrFun (Set.mem_ofPred_eq ▸ hω) a₁
    norm_num [peekSize, ω₁] at this
  have hbox : boxRestrict 0 ω₀.val = boxRestrict 0 ω₁.val := by
    simp only [boxRestrict, ω₀, ω₁, Prod.mk.injEq, true_and]
    funext a j
    exact j.elim0
  rw [← ht] at h₀ h₁
  exact h₁ (by simpa [Set.mem_preimage, hbox] using h₀)

namespace PriorStrategy

variable [MeasurableSpace α] [DecidableEq α]

/-- Witness: a constant time `T'` is a stopping time of the game over `T'` rounds. -/
lemma isUnitStoppingTime_const (g : PriorStrategy α) (T' : ℕ) :
    g.IsUnitStoppingTime T' fun _ ↦ T' :=
  (isStoppingTime_const g T').isUnitStoppingTime

/-- Exclusion: a time that reads the first value of the stack of `a₁` before any round is not a
stopping time. -/
lemma not_isUnitStoppingTime_peek (g : PriorStrategy α) (a₁ : α) :
    ¬ g.IsUnitStoppingTime 1
      (fun ω : unitSourceSpace α ↦ if (1 / 2 : ℝ) < ω.val.2 a₁ 0 then 1 else 0) := by
  intro h
  obtain ⟨_, ⟨t, -, rfl⟩, ht⟩ := h.measurableSet_eq 0
  let ω₀ : unitSourceSpace α := ⟨_, const_mem_unitSourceSpace (x := 0) (by simp)⟩
  let ω₁ : unitSourceSpace α := ⟨_, const_mem_unitSourceSpace (x := 1) (by simp)⟩
  have h₀ : ω₀ ∈ {ω : unitSourceSpace α |
      (if (1 / 2 : ℝ) < ω.val.2 a₁ 0 then 1 else 0) = 0} := by
    simp [ω₀]
  have h₁ : ω₁ ∉ {ω : unitSourceSpace α |
      (if (1 / 2 : ℝ) < ω.val.2 a₁ 0 then 1 else 0) = 0} := by
    norm_num [ω₁]
  have hst : (ω₀.val.1, (g.state ω₀.val 0).2) = (ω₁.val.1, (g.state ω₁.val 0).2) := by
    simp only [state, ω₀, ω₁]
  rw [← ht] at h₀ h₁
  exact h₁ (by simpa [Set.mem_preimage, hst] using h₀)

end PriorStrategy

end Incognita.TransferBandits
