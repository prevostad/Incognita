/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake

/-! # The expectation of a variable with an exponential tail

`lintegral_le_one_of_measure_lt_le_exp`: if `μ(Z > t) ≤ e^{-t}` for every `t > 0`, then
`∫⁻ Z dμ ≤ 1`, by the layer cake formula (`lintegral_eq_lintegral_measure_ofReal_le`) and
`∫_0^∞ e^{-t} dt = 1`. Typical use: `Z = sup_n (log M_n)_+` for a nonnegative supermartingale `M`
with `E M_0 ≤ 1`, whose tail is Ville's inequality.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MeasureTheory

/-- **Exponential tail, expectation at most one**: if `Z : Ω → [0, ∞]` is a.e.-measurable and
`μ(Z > t) ≤ e^{-t}` for every `t > 0`, then `∫⁻ Z dμ ≤ 1`. The layer cake formula with the
non-strict level sets, `μ(Z ≥ t) ≤ μ(Z > t')` for `t' < t`, and the continuity of `e^{-t}`. -/
lemma lintegral_le_one_of_measure_lt_le_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ENNReal} (hZ : AEMeasurable Z μ)
    (h : ∀ t : ℝ, 0 < t → μ {ω | ENNReal.ofReal t < Z ω} ≤ ENNReal.ofReal (Real.exp (-t))) :
    ∫⁻ ω, Z ω ∂μ ≤ 1 := by
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hZ]
  calc ∫⁻ t in Ioi 0, μ {x | ENNReal.ofReal t ≤ Z x}
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-t)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        have ht : (0 : ℝ) < t := ht
        have hlim : Tendsto (fun t' : ℝ ↦ ENNReal.ofReal (Real.exp (-t'))) (𝓝[<] t)
            (𝓝 (ENNReal.ofReal (Real.exp (-t)))) :=
          ((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).tendsto
            t).mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT ht] with t' ht'
        refine (measure_mono fun ω hω ↦ ?_).trans (h t' ht'.1)
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ht).2 ht'.2) hω
    _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

end MeasureTheory
