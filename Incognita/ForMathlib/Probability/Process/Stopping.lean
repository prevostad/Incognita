/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Stopping times in `WithTop ℝ≥0` plus a constant

* `MeasureTheory.IsStoppingTime.add_nnreal`: `τ + u` is a stopping time for every `u : ℝ≥0`.
  Mathlib's `IsStoppingTime.add_const` needs an additive group of times, and `add_const'`
  countable times.
-/

@[expose] public section

open Set

open scoped NNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {ρ : Ω → WithTop ℝ≥0}

/-- A stopping time plus a constant is a stopping time (times in `WithTop ℝ≥0`). -/
lemma IsStoppingTime.add_nnreal (hρ : IsStoppingTime ℱ ρ) (u : ℝ≥0) :
    IsStoppingTime ℱ fun ω ↦ ρ ω + u := by
  intro t
  by_cases hut : u ≤ t
  · have : {ω | ρ ω + u ≤ t} = {ω | ρ ω ≤ ((t - u : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_ofPred_eq]
      cases ρ ω with
      | top => simp only [WithTop.top_add, top_le_iff, WithTop.coe_ne_top]
      | coe r =>
        rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe, le_tsub_iff_right hut]
    rw [this]
    exact ℱ.mono tsub_le_self _ (hρ _)
  · have : {ω | ρ ω + u ≤ t} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      cases hr : ρ ω with
      | top => rw [hr, WithTop.top_add, top_le_iff] at h; exact WithTop.coe_ne_top h
      | coe r =>
        rw [hr] at h
        rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
        exact hut (le_trans le_add_self h)
    rw [this]
    exact @MeasurableSet.empty _ (ℱ t)

end MeasureTheory
