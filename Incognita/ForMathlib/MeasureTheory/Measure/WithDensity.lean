/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # A density with conditional mean one

If `∫⁻_E R dQ = Q(E)` for every set `E` of a sub-σ-algebra `m` (the density `R` has conditional
mean `1` given `m`), then `∫⁻_E Y R dQ = ∫⁻_E Y dQ` for every `m`-measurable `Y ≥ 0` and `E ∈ m`:
the measures `R · Q` and `Q` agree on `m` (their traces `trim`), and `Y` is `m`-measurable.

## Main statements

* `Incognita.setLIntegral_mul_eq_of_setLIntegral_eq`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace Incognita

/-- If `∫⁻_E R dQ = Q(E)` for every `E` of a sub-σ-algebra `m`, then
`∫⁻_E Y R dQ = ∫⁻_E Y dQ` for every `m`-measurable `Y ≥ 0` and `E ∈ m`. -/
lemma setLIntegral_mul_eq_of_setLIntegral_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {R Y : Ω → ℝ≥0∞} (hR : Measurable[mΩ] R)
    (hY : Measurable[m] Y) (hRE : ∀ E, MeasurableSet[m] E → ∫⁻ ω in E, R ω ∂Q = Q E)
    {E : Set Ω} (hE : MeasurableSet[m] E) :
    ∫⁻ ω in E, Y ω * R ω ∂Q = ∫⁻ ω in E, Y ω ∂Q := by
  have htrim : (Q.withDensity R).trim hm = Q.trim hm := by
    ext F hF
    rw [trim_measurableSet_eq hm hF, trim_measurableSet_eq hm hF, withDensity_apply _ (hm _ hF),
      hRE F hF]
  have h1 := setLIntegral_withDensity_eq_setLIntegral_mul Q hR (hY.mono hm le_rfl) (hm _ hE)
  simp only [Pi.mul_apply] at h1
  simp_rw [mul_comm (Y _)]
  rw [← h1, ← setLIntegral_trim hm hY hE, htrim, setLIntegral_trim hm hY hE]

end Incognita
