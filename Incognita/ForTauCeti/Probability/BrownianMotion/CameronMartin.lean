/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Girsanov
public import TauCeti.Probability.BrownianMotion.WienerMeasure

/-! # The Cameron–Martin formula for a drift stopped at a fixed time

Under Wiener measure `𝕎` on `C(ℝ≥0, ℝ)`, the law of the path `t ↦ y(t) + θ min(t, T)` has the
density `exp(θ y(T) - θ² T / 2)` with respect to `𝕎`. This is Tau Ceti's Girsanov theorem for a
constant drift (`IsFilteredPreBrownianReal.sub_mul_min_tilted_mul_eval`) read on the path space:
under `𝕎` tilted by `θ y(T)`, the path `t ↦ y(t) - θ min(t, T)` has law `𝕎`.

## Main statements

* `TauCeti.map_add_mul_min_wienerMeasure`: `𝕎 ∘ (y ↦ y + θ (· ∧ T))⁻¹ = exp(θ y(T) - θ² T/2) · 𝕎`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped NNReal ENNReal

namespace TauCeti

/-- **Cameron–Martin formula** for the drift `θ (t ∧ T)`: under Wiener measure, the path
`t ↦ y(t) + θ min(t, T)` has the law `exp(θ y(T) - θ² T / 2) · 𝕎`. -/
lemma map_add_mul_min_wienerMeasure (θ : ℝ) (T : ℝ≥0) :
    wienerMeasure.map (fun y : C(ℝ≥0, ℝ) ↦
        (⟨fun t ↦ y t + θ * ((min t T : ℝ≥0) : ℝ), by fun_prop⟩ : C(ℝ≥0, ℝ))) =
      wienerMeasure.withDensity fun y ↦ ENNReal.ofReal (Real.exp (θ * y T - θ ^ 2 * T / 2)) := by
  have hB := isPreBrownianReal_eval_wienerMeasure
  have hmeas : ∀ t, Measurable fun y : C(ℝ≥0, ℝ) ↦ y t :=
    fun t ↦ (continuous_eval_const t).measurable
  have hF := (hB.isFilteredPreBrownianReal_natural fun t ↦ (hmeas t).stronglyMeasurable)
  have hG := (hF.sub_mul_min_tilted_mul_eval θ T).toIsPreBrownianReal
  set sub : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) :=
    fun y ↦ ⟨fun t ↦ y t - θ * ((min t T : ℝ≥0) : ℝ), by fun_prop⟩ with hsub
  set add : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) :=
    fun y ↦ ⟨fun t ↦ y t + θ * ((min t T : ℝ≥0) : ℝ), by fun_prop⟩ with hadd
  have hsubm : Measurable sub :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (hmeas t).sub_const _
  have haddm : Measurable add :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (hmeas t).add_const _
  have hlaw : (wienerMeasure.tilted fun y ↦ θ * y T).map sub = wienerMeasure :=
    hG.map_eq_wienerMeasure (F := sub)
  have hcomp : add ∘ sub = id := by
    funext y
    ext t
    simp [hsub, hadd]
  conv_lhs => rw [← hlaw]
  rw [Measure.map_map haddm hsubm, hcomp, Measure.map_id, hB.tilted_mul_eval_eq_withDensity θ T]
  congr with y
  rw [exponentialMartingale_def]

end TauCeti
