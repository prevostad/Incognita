/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.KInf
public import Incognita.StochasticBandits.Models

/-! # P007, `lem:semi`: the semi-bounded and moment models

Proofs of the four frozen statements of [INC-P007, Lemma `lem:semi`], each with exactly the type of
`Incognita.Statements.P007.<name>`:

* (i) `kinf_semiBounded`: `𝒦_inf(P, μ; 𝒮) = ∞` exactly when `μ ≥ 1`, and the bound
  `log ((1 - m(P)) / (1 - μ))` for `m(P) ≤ μ < 1`. The values `0` and `∞` are P004's
  `kinf_eq_zero_or_top`; the bound is the limit `μ' ↑ m(P)` of P004's `kinf_shift`
  (`𝒦_inf(P, μ) ≤ 𝒦_inf(P, μ') + log ((1 - μ') / (1 - μ))`, with `𝒦_inf(P, μ') = 0` for
  `μ' < m(P)`), instead of the paper's direct mixture with `δ_1`, which is how `kinf_shift` is
  proved.
* (ii) `semiBounded_bestMean_lt_one_iff`: `m⋆ < 1` iff no arm has the law `δ_1` (P004's
  `integral_id_lt_one_of_ne_dirac`).
* (iii) `kinf_semiBounded_le_unit`: `𝒫[0, 1] ⊆ 𝒮` and LMLExplore's `dInf_anti`.
* (iv) `momentLaws_basic`: Jensen's inequality in the form of the monotonicity of the `L^p` norms on
  a probability space (Mathlib's `eLpNorm'_le_eLpNorm'_of_exponent_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore LMLExplore.Bandits Filter
  Topology

open scoped ENNReal NNReal

namespace Incognita.P007

open Incognita.StochasticBandits

/-- [INC-P007, Lemma `lem:semi`(i)] For `P ∈ 𝒮`, `𝒦_inf(P, μ; 𝒮) = ∞` if and only if `μ ≥ 1`;
and `𝒦_inf(P, μ; 𝒮) ≤ log ((1 - m(P)) / (1 - μ))` when `m(P) ≤ μ < 1`. -/
theorem kinf_semiBounded {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws) (μ : ℝ) :
    (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ = ⊤ ↔ 1 ≤ μ) ∧
      (∫ x, id x ∂P ≤ μ → μ < 1 →
        LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ ≤
          ENNReal.ofReal (Real.log ((1 - ∫ x, id x ∂P) / (1 - μ)))) := by
  have hbound : ∀ μ : ℝ, ∫ x, id x ∂P ≤ μ → μ < 1 →
      dInf semiBoundedLaws P μ ≤ ENNReal.ofReal (Real.log ((1 - ∫ x, id x ∂P) / (1 - μ))) := by
    intro μ hpμ hμ
    -- for `μ' < m(P)`, `𝒦_inf(P, μ') = 0` and `kinf_shift` gives the bound at `μ'`
    have hle : ∀ μ' < ∫ x, id x ∂P,
        dInf semiBoundedLaws P μ ≤ ENNReal.ofReal (Real.log ((1 - μ') / (1 - μ))) := by
      intro μ' hμ'
      have h0 := (P004.kinf_eq_zero_or_top hP).1 (Or.inl hμ')
      simpa [h0] using (P004.kinf_shift hP (hμ'.trans_le hpμ) hμ).1
    -- the limit `μ' ↑ m(P)`
    have hc : ContinuousAt (fun μ' ↦ ENNReal.ofReal (Real.log ((1 - μ') / (1 - μ))))
        (∫ x, id x ∂P) := by
      refine ENNReal.continuous_ofReal.continuousAt.comp ?_
      refine ContinuousAt.log ?_ (div_pos (by linarith) (by linarith)).ne'
      exact ((continuous_const.sub continuous_id).div_const _).continuousAt
    exact ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio _)))
      (eventually_nhdsWithin_of_forall fun μ' (hμ' : μ' < _) ↦ hle μ' hμ')
  refine ⟨⟨fun htop ↦ ?_, (P004.kinf_eq_zero_or_top hP).2⟩, hbound μ⟩
  by_contra hμ1
  rw [not_le] at hμ1
  rcases lt_or_ge μ (∫ x, id x ∂P) with hlt | hge
  · rw [(P004.kinf_eq_zero_or_top hP).1 (Or.inl hlt)] at htop
    exact ENNReal.zero_ne_top htop
  · exact ENNReal.ofReal_ne_top (top_le_iff.1 (htop ▸ hbound μ hge hμ1))

/-- [INC-P007, Lemma `lem:semi`(ii)] For an instance `ν` of `𝒮^α`, `m⋆ < 1` if and only if no arm
has the law `δ_1`: every law of `𝒮` has a mean at most `1`, equal to `1` only for `δ_1`. -/
theorem semiBounded_bestMean_lt_one_iff {α : Type*} [Finite α]
    [Nontrivial α] [MeasurableSpace α] {ν : ProbabilityTheory.Kernel α ℝ}
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws) :
    (⨆ a, ∫ x, id x ∂(ν a)) < 1 ↔ ∀ a, ν a ≠ MeasureTheory.Measure.dirac 1 := by
  refine ⟨fun h a ha ↦ ?_, fun h ↦ ?_⟩
  · have hle : ∫ x, id x ∂(ν a) ≤ ⨆ b, ∫ x, id x ∂(ν b) :=
      le_ciSup (Finite.bddAbove_range fun b ↦ ∫ x, id x ∂(ν b)) a
    rw [ha, integral_dirac, id] at hle
    exact absurd h (not_lt.2 hle)
  · obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun b ↦ ∫ x, id x ∂(ν b))
    rw [← ha]
    exact P004.integral_id_lt_one_of_ne_dirac (hν a) (h a)

/-- [INC-P007, Lemma `lem:semi`(iii)] For `P ∈ 𝒫[0, 1]`, `𝒦_inf(P, μ; 𝒮) ≤ 𝒦_inf(P, μ; 𝒫[0, 1])`:
`𝒫[0, 1] ⊆ 𝒮`. The hypothesis `P ∈ 𝒫[0, 1]` is not used. -/
@[nolint unusedArguments]
theorem kinf_semiBounded_le_unit {P : MeasureTheory.Measure ℝ}
    (_hP : P ∈ Incognita.BatchedBandits.unitLaws) (μ : ℝ) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ ≤
      LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws P μ :=
  dInf_anti unitLaws_subset_semiBoundedLaws

/-- [INC-P007, Lemma `lem:semi`(iv)] For `ε, B > 0`, every `Q ∈ 𝓛_{ε, B}` is a law with
`∫ |x| dQ ≤ B^{1/(1 + ε)}`, hence `Q ∈ 𝒫_1` (Jensen: the `L¹` norm is at most the `L^{1+ε}`
norm on a probability space); `δ_0 ∈ 𝓛_{ε, B}`, and `δ_x ∉ 𝓛_{ε, B}` when `|x|^{1+ε} > B`. -/
theorem momentLaws_basic {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    (∀ Q ∈ Incognita.StochasticBandits.momentLaws ε B,
      MeasureTheory.IsProbabilityMeasure Q ∧ MeasureTheory.Integrable id Q ∧
        ∫ x, |x| ∂Q ≤ B ^ (1 / (1 + ε))) ∧
      MeasureTheory.Measure.dirac (0 : ℝ) ∈ Incognita.StochasticBandits.momentLaws ε B ∧
      ∀ x : ℝ, B < |x| ^ (1 + ε) →
        MeasureTheory.Measure.dirac x ∉ Incognita.StochasticBandits.momentLaws ε B := by
  refine ⟨fun Q hQ ↦ ?_, dirac_zero_mem_momentLaws hε,
    fun x hx ↦ dirac_not_mem_momentLaws hB.le hx⟩
  obtain ⟨hprob, hmom⟩ := hQ
  have hε1 : (0 : ℝ) < 1 + ε := by linarith
  -- `∫⁻ |x| ≤ (∫⁻ |x|^(1+ε))^(1/(1+ε)) ≤ B^(1/(1+ε))`
  have hL1 : ∫⁻ x, ‖id x‖ₑ ∂Q ≤ ENNReal.ofReal (B ^ (1 / (1 + ε))) := by
    have h := eLpNorm'_le_eLpNorm'_of_exponent_le one_pos (by linarith : (1 : ℝ) ≤ 1 + ε) Q
      (measurable_id.aestronglyMeasurable (f := (id : ℝ → ℝ)))
    have hrpow : ∀ x : ℝ, ‖id x‖ₑ ^ (1 + ε) = ENNReal.ofReal (|x| ^ (1 + ε)) := fun x ↦ by
      rw [id, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) hε1.le]
    simp only [eLpNorm', ENNReal.rpow_one, div_one, hrpow] at h
    calc _ ≤ _ := h
      _ ≤ ENNReal.ofReal B ^ (1 / (1 + ε)) := by gcongr
      _ = _ := ENNReal.ofReal_rpow_of_nonneg hB.le (by positivity)
  have hint : Integrable id Q :=
    ⟨measurable_id.aestronglyMeasurable, hL1.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hprob, hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ abs_nonneg x)
    continuous_abs.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  simpa [Real.eNorm_eq_ofReal_abs] using hL1

end Incognita.P007
