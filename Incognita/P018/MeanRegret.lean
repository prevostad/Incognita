/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExactUpper

/-! # P018: bounds on the mean regret from bounds on the regret

`cor:noprior` and `cor:budget` are about `E_θ[R_T] / log T`, in `[0, ∞]`; they follow from the
bounds of `thm:main` in probability and in mean.

## Main statements

* `ofReal_integral_onlineRegret_div`: `E_θ[R_T] / log T` as a lower integral.
* `le_liminf_lintegral`: a lower bound in probability gives one on the lower limit of the means.
* `limsup_lintegral_le`: a bound on the positive part gives one on the upper limit of the means. -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P018

/-- The mean regret divided by `l`, in `[0, ∞]`, is the lower integral of `R / l`. -/
lemma ofReal_integral_onlineRegret_div {Θ α ι 𝒵 : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace ι] [MeasurableSpace 𝒵]
    {M : StructuredModel Θ α ι} (θ : Θ) {T : ℕ} (Q : Measure (𝒵 × (Fin T → α × ℝ)))
    [IsProbabilityMeasure Q] {l : ℝ} (hl : 0 ≤ l) :
    ENNReal.ofReal ((∫ x, onlineRegret (M.target θ) x.2 ∂Q) / l) =
      ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / l) ∂Q := by
  have hm : Measurable fun x : 𝒵 × (Fin T → α × ℝ) ↦ onlineRegret (M.target θ) x.2 :=
    (measurable_onlineRegret (M.target θ) T).comp measurable_snd
  rw [← integral_div, ofReal_integral_eq_lintegral_ofReal]
  · refine (Integrable.of_bound (C := T) hm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)).div_const _
    rw [Real.norm_of_nonneg (onlineRegret_nonneg _ _)]
    exact onlineRegret_le_natCast θ _
  · exact ae_of_all _ fun x ↦ div_nonneg (onlineRegret_nonneg _ _) hl

variable {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)] {W : ∀ T, Measure (Ω T)}
  [∀ T, IsProbabilityMeasure (W T)] {Y : ∀ T, Ω T → ℝ} {V : ∀ T, Ω T → ℝ≥0∞} {v : ℝ≥0∞}

/-- [INC-P018, proofs of Corollaries `cor:noprior` and `cor:budget`] If `Y_T ≥ V_T - ε` with
probability tending to `1` for every `ε > 0`, where `V_T ≤ H` has a mean of at least `v` for `T`
large, then the lower limit of the means of `Y_T` is at least `v`. -/
lemma le_liminf_lintegral {H : ℝ≥0∞} (hH : H ≠ ∞) (hV : ∀ T x, V T x ≤ H)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun T ↦ W T {x | Y T x - (V T x).toReal < -ε}) atTop (𝓝 0))
    (hv : ∀ᶠ T in atTop, v ≤ ∫⁻ x, V T x ∂(W T)) :
    v ≤ liminf (fun T ↦ ∫⁻ x, ENNReal.ofReal (Y T x) ∂(W T)) atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : 0 < (ε : ℝ) / 2 := half_pos (by exact_mod_cast hε)
  have hlim : Tendsto (fun T ↦ H * W T {x | Y T x - (V T x).toReal < -((ε : ℝ) / 2)}) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (h _ hε2) (.inr hH)
  rw [← tsub_le_iff_right]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hv, hlim.eventually_le_const (ENNReal.ofReal_pos.2 hε2)] with T hT hT'
  rw [tsub_le_iff_right]
  refine hT.trans ?_
  set s := toMeasurable (W T) {x | Y T x - (V T x).toReal < -((ε : ℝ) / 2)} with hs
  have hsm : MeasurableSet s := measurableSet_toMeasurable _ _
  have hm : Measurable fun x ↦ ENNReal.ofReal ((ε : ℝ) / 2) + s.indicator (fun _ ↦ H) x :=
    (measurable_const.indicator hsm).const_add _
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (Y T x) +
        (ENNReal.ofReal ((ε : ℝ) / 2) + s.indicator (fun _ ↦ H) x)) ∂(W T) := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx]
          exact (hV T x).trans (le_add_self.trans le_add_self)
        · have h1 : -((ε : ℝ) / 2) ≤ Y T x - (V T x).toReal :=
            not_lt.1 fun h ↦ hx (subset_toMeasurable _ _ h)
          rw [Set.indicator_of_notMem hx, add_zero,
            ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hH (hV T x))]
          exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    _ = ∫⁻ x, ENNReal.ofReal (Y T x) ∂(W T) + (ENNReal.ofReal ((ε : ℝ) / 2) +
          H * W T {x | Y T x - (V T x).toReal < -((ε : ℝ) / 2)}) := by
        rw [lintegral_add_right _ hm, lintegral_add_left measurable_const, lintegral_const,
          measure_univ, mul_one, lintegral_indicator_const hsm, hs, measure_toMeasurable]
    _ ≤ ∫⁻ x, ENNReal.ofReal (Y T x) ∂(W T) +
          (ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves, ENNReal.ofReal_coe_nnreal]

omit [∀ T, IsProbabilityMeasure (W T)] in
/-- [INC-P018, proofs of Corollaries `cor:noprior` and `cor:budget`] If the positive part of
`Y_T - V_T` tends to `0` in mean, and if the means of `V_T` tend to `v`, then the upper limit of the
means of `Y_T` is at most `v`. -/
lemma limsup_lintegral_le (hV : ∀ T, Measurable (V T)) (hVt : ∀ T x, V T x ≠ ∞)
    (h : Tendsto (fun T ↦ ∫⁻ x, ENNReal.ofReal (Y T x - (V T x).toReal) ∂(W T)) atTop (𝓝 0))
    (hv : Tendsto (fun T ↦ ∫⁻ x, V T x ∂(W T)) atTop (𝓝 v)) :
    limsup (fun T ↦ ∫⁻ x, ENNReal.ofReal (Y T x) ∂(W T)) atTop ≤ v := by
  have hlim := h.add hv
  rw [zero_add] at hlim
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup (.of_forall fun T ↦ ?_)
  rw [← lintegral_add_right _ (hV T)]
  refine lintegral_mono fun x ↦ ?_
  have hx := ENNReal.ofReal_add_le (p := Y T x - (V T x).toReal) (q := (V T x).toReal)
  rwa [sub_add_cancel, ENNReal.ofReal_toReal (hVt T x)] at hx

end Incognita.P018
