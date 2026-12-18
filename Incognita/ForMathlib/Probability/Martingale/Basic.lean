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

A martingale read through a monotone change of the time index is a martingale for the filtration
read through the same change (`Incognita.Martingale.comp_monotone`): for example a martingale on
`[0, 1]` stopped at `1` and read on `[0, ∞)`, as in Step 1 of the proof of [INC-P001, Lemma
`lem:g-step`].

## Main statements

* `Incognita.Martingale.integral_sub_mul_eq_zero`.
* `Incognita.Martingale.comp_monotone`.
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

omit [IsFiniteMeasure μ] in
/-- **A martingale read through a monotone time change**: if `f` is a martingale for `ℱ` and
`φ : κ → ι` is monotone, then `t ↦ f (φ t)` is a martingale for any filtration `𝒢` with
`𝒢 t = ℱ (φ t)` (for example `φ t = min t 1` from `[0, ∞)` to `[0, 1]`). -/
lemma Martingale.comp_monotone {κ : Type*} [Preorder κ] (hf : Martingale f ℱ μ) {φ : κ → ι}
    (hφ : Monotone φ) (𝒢 : Filtration κ m0) (h𝒢 : ∀ t, 𝒢 t = ℱ (φ t)) :
    Martingale (fun t ↦ f (φ t)) 𝒢 μ := by
  refine ⟨fun t ↦ ?_, fun u t hut ↦ ?_⟩
  · rw [h𝒢 t]
    exact hf.1 (φ t)
  · rw [h𝒢 u]
    exact hf.condExp_ae_eq (hφ hut)

end Incognita
