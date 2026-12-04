/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Martingale.Basic

/-! # Increments of a martingale against bounded measurable variables

A martingale `f` for a filtration `ℱ` under a finite measure `μ` has `E[(f t - f u) Z] = 0` for
every `u ≤ t` and every bounded `ℱ u`-measurable `Z` (Mathlib has the case of indicators,
`Martingale.setIntegral_eq`).

## Main statements

* `Incognita.Martingale.integral_sub_mul_eq_zero`.
-/

@[expose] public section

open MeasureTheory

namespace Incognita

variable {Ω ι : Type*} [Preorder ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ι m0} {f : ι → Ω → ℝ}

/-- A martingale has increments orthogonal to the bounded past: for `u ≤ t` and a bounded
`ℱ u`-measurable `Z`, `E[(f t - f u) Z] = 0`. -/
lemma Martingale.integral_sub_mul_eq_zero (hf : Martingale f ℱ μ) {u t : ι} (hut : u ≤ t)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[ℱ u] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) :
    ∫ ω, (f t ω - f u ω) * Z ω ∂μ = 0 := by
  have hint : Integrable (f t - f u) μ := (hf.integrable t).sub (hf.integrable u)
  have h1 : μ[Z * (f t - f u) | ℱ u] =ᵐ[μ] Z * μ[f t - f u | ℱ u] :=
    condExp_stronglyMeasurable_mul_of_bound (ℱ.le u) hZ hint C (Filter.Eventually.of_forall hC)
  have h2 : μ[f t - f u | ℱ u] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (hf.integrable t) (hf.integrable u) (ℱ u),
      hf.condExp_ae_eq hut] with ω h h'
    rw [h, Pi.sub_apply, h', condExp_of_stronglyMeasurable (ℱ.le u) (hf.stronglyAdapted u)
      (hf.integrable u), Pi.zero_apply, sub_self]
  calc ∫ ω, (f t ω - f u ω) * Z ω ∂μ = ∫ ω, (μ[Z * (f t - f u) | ℱ u]) ω ∂μ := by
        rw [integral_condExp (ℱ.le u)]
        simp only [Pi.mul_apply, Pi.sub_apply, mul_comm]
    _ = 0 := by
        have h3 : μ[Z * (f t - f u) | ℱ u] =ᵐ[μ] 0 :=
          h1.trans (h2.mono fun ω h ↦ by simp [Pi.mul_apply, h])
        rw [integral_congr_ae h3]
        simp

end Incognita
