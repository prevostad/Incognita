/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.GDelta.Basic

/-! # Null sets: sections in one coordinate, and nowhere density -/

@[expose] public section

open MeasureTheory Set Function

namespace Incognita

/-- A null set that is closed in an open set is nowhere dense. -/
lemma isNowhereDense_inter_of_null {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {U Z : Set X} (hU : IsOpen U) (hZ : IsClosed Z)
    (h : μ (U ∩ Z) = 0) : IsNowhereDense (U ∩ Z) := by
  have h1 : interior (closure (U ∩ Z)) ∩ U = ∅ :=
    ((isOpen_interior.inter hU).measure_eq_zero_iff μ).1 (measure_mono_null (t := U ∩ Z)
      (fun x hx ↦ ⟨hx.2, hZ.closure_subset_iff.2 inter_subset_right (interior_subset hx.1)⟩) h)
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (interior_subset hx) _ isOpen_interior hx
  exact h1.subset ⟨hy, hy'.1⟩

/-- Fubini's theorem on `ℝ^K`: a measurable set whose sections in the coordinate `a` are null is
null. -/
lemma volume_eq_zero_of_update {α : Type*} [Fintype α] [DecidableEq α] {s : Set (α → ℝ)}
    (hs : MeasurableSet s) (a : α) (h : ∀ θ, volume {x | update θ a x ∈ s} = 0) :
    volume s = 0 := by
  rw [← lintegral_indicator_one hs, volume_pi, lintegral_eq_lmarginal_univ fun _ ↦ 0,
    lmarginal_erase' _ (measurable_one.indicator hs) (Finset.mem_univ a)]
  have h0 : (fun θ ↦ ∫⁻ x, s.indicator 1 (update θ a x)) = 0 := funext fun θ ↦
    (lintegral_indicator_one (hs.preimage (measurable_update θ))).trans (h θ)
  rw [h0]
  simp [lmarginal]

end Incognita
