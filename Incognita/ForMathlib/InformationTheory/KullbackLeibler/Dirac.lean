/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Relative entropy of a Dirac mass

* `Incognita.klDiv_dirac_left`: `KL(δ_x ‖ P) = log (1 / P{x})` when `P{x} > 0`. -/

@[expose] public section

open MeasureTheory InformationTheory

namespace Incognita

/-- **Relative entropy of a Dirac mass**: `KL(δ_x ‖ P) = log (1 / P{x})` for a probability measure
`P` that charges `x`. -/
lemma klDiv_dirac_left {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {x : α}
    {P : Measure α} [IsProbabilityMeasure P] (hx : P {x} ≠ 0) :
    klDiv (Measure.dirac x) P = ENNReal.ofReal (-Real.log (P.real {x})) := by
  have hac : Measure.dirac x ≪ P := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h ↦ ?_
    rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem]
    exact fun hxs ↦ hx (measure_mono_null (Set.singleton_subset_iff.2 hxs) h)
  have hd : (Measure.dirac x).rnDeriv P x = (P {x})⁻¹ := by
    have h := Measure.setLIntegral_rnDeriv hac {x}
    rw [lintegral_singleton, Measure.dirac_apply_of_mem (Set.mem_singleton x)] at h
    exact ENNReal.eq_inv_of_mul_eq_one_left h
  rw [klDiv_of_ac_of_integrable hac (integrable_dirac (by simp)), integral_dirac, llr, hd,
    ENNReal.toReal_inv, Real.log_inv, probReal_univ, probReal_univ, add_sub_cancel_right]
  rfl

end Incognita
