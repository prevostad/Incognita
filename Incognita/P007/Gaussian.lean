/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Models
public import LMLExplore.InformationTheory.KullbackLeibler.Gaussian

/-! # P007, `lem:kinf-gauss`: `𝒦_inf` on the Gaussian laws

Proof of the frozen statement `Incognita.Statements.P007.kinf_gaussian`
[INC-P007, Lemma `lem:kinf-gauss`]: `𝒦_inf(𝒩(μ₀, v), μ; 𝓖) = ½ log (1 + (μ - μ₀)² / v)` for
`μ ≥ μ₀`. The minimisation over the variance of the competitor is LMLExplore's
`ofReal_log_one_add_div_le_klDiv_gaussianReal` (lower bound for every variance) and
`klDiv_gaussianReal_gaussianReal_add_sq` (equality at the variance `v + (μ₁ - μ₀)²`); the
minimisation over the mean `μ₁ > μ` is the monotonicity of `d ↦ log (1 + d² / v)` on `[0, ∞)` and
its continuity at `μ₁ = μ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore LMLExplore.Bandits Filter
  Topology

open scoped ENNReal NNReal

namespace Incognita.P007

open Incognita.StochasticBandits

/-- [INC-P007, Lemma `lem:kinf-gauss`] For `μ₀ ∈ ℝ`, `v > 0` and `μ ≥ μ₀`,
`𝒦_inf(𝒩(μ₀, v), μ; 𝓖) = ½ log (1 + (μ - μ₀)² / v)`. -/
theorem kinf_gaussian {μ₀ : ℝ} {v : NNReal} (hv : 0 < v) {μ : ℝ}
    (hμ : μ₀ ≤ μ) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.gaussianLaws
        (ProbabilityTheory.gaussianReal μ₀ v) μ =
      ENNReal.ofReal (1 / 2 * Real.log (1 + (μ - μ₀) ^ 2 / (v : ℝ))) := by
  set f : ℝ → ℝ≥0∞ := fun μ₁ ↦ ENNReal.ofReal (Real.log (1 + (μ₀ - μ₁) ^ 2 / v) / 2) with hf
  have hv' : (0 : ℝ) < v := hv
  have hfμ : ENNReal.ofReal (1 / 2 * Real.log (1 + (μ - μ₀) ^ 2 / (v : ℝ))) = f μ := by
    simp only [hf]
    rw [show (μ₀ - μ) ^ 2 = (μ - μ₀) ^ 2 by ring, one_div_mul_eq_div]
  rw [hfμ]
  refine le_antisymm ?_ (le_dInf_iff.2 ?_)
  · -- `≤`: the competitors `𝒩(μ₁, v + (μ₁ - μ₀)²)`, `μ₁ ↓ μ`
    have hc : ContinuousAt f μ := by
      refine ENNReal.continuous_ofReal.continuousAt.comp ?_
      refine ContinuousAt.div_const (ContinuousAt.log ?_ (by positivity)) _
      fun_prop
    refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi μ)))
      (eventually_nhdsWithin_of_forall fun μ₁ (hμ₁ : μ < μ₁) ↦ ?_)
    have hmem : gaussianReal μ₁ (v + ((μ₀ - μ₁) ^ 2).toNNReal) ∈ gaussianLaws :=
      gaussianReal_mem_gaussianLaws μ₁ (add_pos_of_pos_of_nonneg hv (by positivity))
    have hmean : μ < (gaussianReal μ₁ (v + ((μ₀ - μ₁) ^ 2).toNNReal))[id] := by
      simpa [integral_id_gaussianReal] using hμ₁
    exact (dInf_le hmem hmean).trans_eq (klDiv_gaussianReal_gaussianReal_add_sq hv.ne')
  · -- `≥`: every competitor `𝒩(μ₁, v₁)` has `μ₁ > μ ≥ μ₀`, so `KL ≥ f μ₁ ≥ f μ`
    rintro Q ⟨μ₁, v₁, -, rfl⟩ hQμ
    have hμ₁ : μ < μ₁ := by simpa [integral_id_gaussianReal] using hQμ
    refine le_trans ?_ (ofReal_log_one_add_div_le_klDiv_gaussianReal hv.ne' v₁)
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ zero_le_two)
    refine Real.log_le_log (by positivity) ?_
    have hsq : (μ₀ - μ) ^ 2 ≤ (μ₀ - μ₁) ^ 2 := by nlinarith
    have := div_le_div_of_nonneg_right hsq hv'.le
    linarith

end Incognita.P007
