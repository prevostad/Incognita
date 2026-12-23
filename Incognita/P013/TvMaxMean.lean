/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.DistanceLSC
public import TauCeti.Probability.Quantile

/-! # P013: the largest mean in a total-variation ball

[INC-P013, Lemma `lem:tv-max-mean`]. For a law `Q'` on `[0, 1]` and `L ∈ [0, 1]`, the largest mean
of a law `Q` on `[0, 1]` with `TV(Q, Q') ≤ L` is `inf_t {(1 - t) L + ∫ max(y, t) dQ'(y)}`, and it
is attained.

The maximiser moves to `1` the lowest mass `L` of `Q'`. The moved mass is described by a function
`h : ℝ → [0, 1]`, the fraction moved at each point (`exists_lowest_fraction`), instead of the
measure `μ_move` of the paper: then `Q = (1 - h) Q' + L δ_1`. The function `h` is `1` below a
quantile `t` of `Q'` (Tau Ceti's `Measure.quantile`) and `0` above it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

variable {Q Q' : ProbabilityMeasure ℝ} {L : ℝ}

/-- [INC-P013, proof of Lemma `lem:tv-max-mean`] A quantile of a law on `[0, 1]`: a level
`t ∈ [0, 1]` with `Q'([0, t)) ≤ L ≤ Q'([0, t])`. -/
lemma exists_quantile (hQ' : Q' ∈ unitIntervalLaws) (hL : L ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (Q' : Measure ℝ).real (Set.Iio t) ≤ L ∧
      L ≤ (Q' : Measure ℝ).real (Set.Iic t) := by
  have hae := mem_unitIntervalLaws_iff.1 hQ'
  have hneg : ∀ s ≤ 0, (Q' : Measure ℝ).real (Set.Iio s) = 0 := fun s hs ↦ by
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.2
      (hae.mono fun x hx h ↦ (h.trans_le hs).not_ge hx.1), ENNReal.toReal_zero]
  have hone : (Q' : Measure ℝ).real (Set.Iic 1) = 1 := by
    rw [measureReal_def, (mem_ae_iff_prob_eq_one measurableSet_Iic).1
      (hae.mono fun x hx ↦ hx.2), ENNReal.toReal_one]
  rcases hL.1.eq_or_lt with rfl | h0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (hneg 0 le_rfl).le, measureReal_nonneg⟩
  rcases hL.2.eq_or_lt with rfl | h1
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, measureReal_le_one, hone.ge⟩
  have hle := Measure.le_cdf_quantile (Q' : Measure ℝ) h1
  refine ⟨(Q' : Measure ℝ).quantile L, ⟨?_, ?_⟩, Measure.measureReal_Iio_quantile_le _ h0,
    cdf_eq_real (Q' : Measure ℝ) _ ▸ hle⟩
  · by_contra! h
    refine (h0.trans_le (hle.trans ?_)).ne' (hneg 0 le_rfl)
    rw [cdf_eq_real]
    exact measureReal_mono (Set.Iic_subset_Iio.2 h)
  · rw [Measure.quantile_le_iff _ h0 h1, cdf_eq_real, hone]
    exact h1.le

/-- [INC-P013, proof of Lemma `lem:tv-max-mean`] The lowest mass `L` of `Q'`, as the fraction `h(y)`
of the mass taken at each point `y`: `1` below a level `t`, `0` above it. -/
lemma exists_lowest_fraction (hQ' : Q' ∈ unitIntervalLaws) (hL : L ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ h : ℝ → ℝ, Measurable h ∧ (∀ y, h y ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ y, h y ∂(Q' : Measure ℝ) = L ∧ ∀ y, max y t - (1 - h y) * y = t * h y := by
  obtain ⟨t, ht, h1, h2⟩ := exists_quantile hQ' hL
  set b := (Q' : Measure ℝ).real (Set.Iio t)
  set q := (Q' : Measure ℝ).real {t} with hq
  have hsum : (Q' : Measure ℝ).real (Set.Iic t) = b + q := by
    rw [← Set.Iio_union_right, measureReal_union (by simp) (measurableSet_singleton t)]
  have ha : (L - b) / q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 h1) measureReal_nonneg,
      div_le_one_of_le₀ (by linarith) measureReal_nonneg⟩
  have haq : (L - b) / q * q = L - b := by
    rcases eq_or_ne q 0 with h0 | h0
    · rw [h0] at hsum ⊢
      linarith
    · exact div_mul_cancel₀ _ h0
  set a := (L - b) / q
  refine ⟨t, ht, fun y ↦ (Set.Iio t).indicator 1 y + a * ({t} : Set ℝ).indicator 1 y,
    (measurable_one.indicator measurableSet_Iio).add
      ((measurable_one.indicator (measurableSet_singleton t)).const_mul a), fun y ↦ ?_, ?_,
    fun y ↦ ?_⟩
  · rcases lt_trichotomy y t with hy | rfl | hy
    · simp [hy, hy.ne]
    · simpa using ha
    · simp [hy.le, hy.ne']
  · have hi : ∀ {s : Set ℝ}, MeasurableSet s →
        Integrable (s.indicator (1 : ℝ → ℝ)) (Q' : Measure ℝ) := fun hs ↦
      (integrable_const (1 : ℝ)).indicator hs
    rw [integral_add (hi measurableSet_Iio) ((hi (measurableSet_singleton t)).const_mul a),
      integral_const_mul, integral_indicator_one measurableSet_Iio,
      integral_indicator_one (measurableSet_singleton t), haq]
    exact add_sub_cancel _ _
  · rcases lt_trichotomy y t with hy | rfl | hy
    · simp [hy, hy.ne, hy.le]
    · simp
      ring
    · simp [hy.le, hy.ne', hy.not_gt]

/-- [INC-P013, proof of Lemma `lem:tv-max-mean`], upper bound: clipping at `t` bounds the mean of
the laws within total variation `L` of `Q'`. -/
lemma integral_id_le_of_unitIpm_le (hQ : Q ∈ unitIntervalLaws) (hQ' : Q' ∈ unitIntervalLaws)
    (hd : unitIpm unitTvClass Q Q' ≤ L) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Q : Measure ℝ)[id] ≤ (1 - t) * L + ∫ y, max y t ∂(Q' : Measure ℝ) := by
  have hint : ∀ {R : ProbabilityMeasure ℝ}, R ∈ unitIntervalLaws →
      Integrable (fun y ↦ max y t) (R : Measure ℝ) := fun hR ↦
    .of_mem_Icc 0 1 (by fun_prop) ((mem_unitIntervalLaws_iff.1 hR).mono fun y hy ↦
      ⟨le_max_of_le_left hy.1, max_le hy.2 ht.2⟩)
  have hid : Integrable id (Q : Measure ℝ) :=
    .of_mem_Icc 0 1 measurable_id.aemeasurable (mem_unitIntervalLaws_iff.1 hQ)
  have hle : (Q : Measure ℝ)[id] ≤ ∫ y, max y t ∂(Q : Measure ℝ) :=
    integral_mono hid (hint hQ) fun y ↦ le_max_left y t
  rcases ht.2.eq_or_lt with rfl | ht1
  · -- at `t = 1`, both sides are integrals of the constant `1`
    have hone : ∀ {R : ProbabilityMeasure ℝ}, R ∈ unitIntervalLaws →
        ∫ y, max y 1 ∂(R : Measure ℝ) = 1 := fun {R} hR ↦ by
      rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ))
        ((mem_unitIntervalLaws_iff.1 hR).mono fun y hy ↦ max_eq_right hy.2)]
      simp
    rw [hone hQ] at hle
    rw [hone hQ', sub_self, zero_mul, zero_add]
    exact hle
  have h1 : 0 < 1 - t := sub_pos.2 ht1
  have hf : (fun y ↦ (max y t - t) / (1 - t)) ∈ unitTvClass :=
    ⟨by fun_prop, fun y hy ↦ ⟨div_nonneg (sub_nonneg.2 (le_max_right y t)) h1.le,
      (div_le_one h1).2 (sub_le_sub_right (max_le hy.2 ht.2) t)⟩⟩
  have h := (le_abs_self _).trans ((abs_integral_sub_le_unitIpm subset_rfl hQ hQ' hf).trans hd)
  have heq : ∀ {R : ProbabilityMeasure ℝ}, R ∈ unitIntervalLaws →
      ∫ y, (max y t - t) / (1 - t) ∂(R : Measure ℝ) =
        (∫ y, max y t ∂(R : Measure ℝ) - t) / (1 - t) := fun hR ↦ by
    rw [integral_div, integral_sub (hint hR) (integrable_const t)]
    simp
  rw [heq hQ, heq hQ', ← sub_div, div_le_iff₀ h1] at h
  linarith

/-- [INC-P013, proof of Lemma `lem:tv-max-mean`], attainment: moving to `1` the lowest mass `L` of
`Q'` gives a law within total variation `L` of `Q'`, whose mean is the bound at the level `t`. -/
lemma exists_integral_id_eq (hQ' : Q' ∈ unitIntervalLaws) (hL : L ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ Q ∈ unitIntervalLaws, unitIpm unitTvClass Q Q' ≤ L ∧
      (Q : Measure ℝ)[id] = (1 - t) * L + ∫ y, max y t ∂(Q' : Measure ℝ) := by
  obtain ⟨t, ht, h, hm, h01, hint, hmax⟩ := exists_lowest_fraction hQ' hL
  have hae := mem_unitIntervalLaws_iff.1 hQ'
  have hh : Integrable h (Q' : Measure ℝ) :=
    .of_mem_Icc 0 1 hm.aemeasurable (.of_forall h01)
  have hdm : Measurable fun y ↦ (1 - h y).toNNReal := (measurable_const.sub hm).real_toNNReal
  set ρ : Measure ℝ := (Q' : Measure ℝ).withDensity fun y ↦ ((1 - h y).toNNReal : ℝ≥0∞) with hρ
  have hac : ρ ≪ (Q' : Measure ℝ) := withDensity_absolutelyContinuous _ _
  have hρuniv : ρ Set.univ = ENNReal.ofReal (1 - L) := by
    rw [hρ, withDensity_apply _ .univ, Measure.restrict_univ]
    change ∫⁻ y, ENNReal.ofReal (1 - h y) ∂(Q' : Measure ℝ) = _
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ 1 - h y)
      ((integrable_const 1).sub hh) (.of_forall fun y ↦ sub_nonneg.2 (h01 y).2),
      integral_sub (integrable_const 1) hh, hint]
    simp
  have hfin : IsFiniteMeasure ρ := ⟨by rw [hρuniv]; exact ENNReal.ofReal_lt_top⟩
  -- the law `Q = (1 - h) Q' + L δ_1`, and its integrals
  set S : Measure ℝ := ρ + ENNReal.ofReal L • Measure.dirac 1 with hS
  have hprob : IsProbabilityMeasure S := ⟨by
    rw [hS, add_apply, hρuniv, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.2 hL.2) hL.1, sub_add_cancel, ENNReal.ofReal_one]⟩
  have hSmem : (⟨S, hprob⟩ : ProbabilityMeasure ℝ) ∈ unitIntervalLaws := by
    refine mem_unitIntervalLaws_iff.2 (ae_add_measure_iff.2 ⟨hac.ae_le hae, ?_⟩)
    exact Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 ⟨zero_le_one, le_rfl⟩) _
  have hSint : ∀ f ∈ unitTvClass,
      ∫ y, f y ∂S = ∫ y, (1 - h y) * f y ∂(Q' : Measure ℝ) + L * f 1 := fun f hf ↦ by
    have hfi : Integrable f ρ := .of_mem_Icc 0 1 hf.1.aemeasurable (hac.ae_le (hae.mono hf.2))
    rw [hS, integral_add_measure hfi
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal hL.1, smul_eq_mul, hρ,
      integral_withDensity_eq_integral_smul hdm]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (sub_nonneg.2 (h01 y).2)]
  have hi : ∀ f ∈ unitTvClass, Integrable f (Q' : Measure ℝ) ∧
      Integrable (fun y ↦ h y * f y) (Q' : Measure ℝ) := fun f hf ↦
    ⟨.of_mem_Icc 0 1 hf.1.aemeasurable (hae.mono hf.2),
      .of_mem_Icc 0 1 (hm.mul hf.1).aemeasurable (hae.mono fun y hy ↦
        ⟨mul_nonneg (h01 y).1 (hf.2 y hy).1,
          (mul_le_of_le_one_right (h01 y).1 (hf.2 y hy).2).trans (h01 y).2⟩)⟩
  refine ⟨t, ht, ⟨S, hprob⟩, hSmem, Real.iSup_le (fun f ↦ ?_) hL.1, ?_⟩
  · -- `∫ f dQ - ∫ f dQ' = L f(1) - ∫ h f dQ'`, a difference of two numbers of `[0, L]`
    obtain ⟨f, hf⟩ := f
    obtain ⟨hf1, hf2⟩ := hi f hf
    have h0 : 0 ≤ ∫ y, h y * f y ∂(Q' : Measure ℝ) :=
      integral_nonneg_of_ae (hae.mono fun y hy ↦ mul_nonneg (h01 y).1 (hf.2 y hy).1)
    have h1 : ∫ y, h y * f y ∂(Q' : Measure ℝ) ≤ L := hint ▸ integral_mono_ae hf2 hh
      (hae.mono fun y hy ↦ mul_le_of_le_one_right (h01 y).1 (hf.2 y hy).2)
    have h2 : ∫ y, (1 - h y) * f y ∂(Q' : Measure ℝ) =
        ∫ y, f y ∂(Q' : Measure ℝ) - ∫ y, h y * f y ∂(Q' : Measure ℝ) := by
      rw [← integral_sub hf1 hf2]
      simp only [sub_mul, one_mul]
    have h3 := hf.2 1 ⟨zero_le_one, le_rfl⟩
    have h4 := mul_nonneg hL.1 h3.1
    have h5 := mul_le_of_le_one_right hL.1 h3.2
    change |∫ y, f y ∂S - _| ≤ L
    rw [hSint f hf, h2, abs_le]
    constructor <;> linarith
  · obtain ⟨hid, hid'⟩ := hi id id_mem_unitTvClass
    have hmi : Integrable (fun y ↦ (1 - h y) * y) (Q' : Measure ℝ) := by
      refine (hid.sub hid').congr (.of_forall fun y ↦ ?_)
      simp only [Pi.sub_apply, id]
      ring
    have hmaxi : Integrable (fun y ↦ max y t) (Q' : Measure ℝ) :=
      .of_mem_Icc 0 1 (by fun_prop) (hae.mono fun y hy ↦
        ⟨le_max_of_le_left hy.1, max_le hy.2 ht.2⟩)
    have h1 : ∫ y, max y t ∂(Q' : Measure ℝ) - ∫ y, (1 - h y) * y ∂(Q' : Measure ℝ) = t * L := by
      rw [← integral_sub hmaxi hmi, ← hint, ← integral_const_mul]
      exact integral_congr_ae (.of_forall hmax)
    have h2 := hSint id id_mem_unitTvClass
    simp only [id] at h2
    change ∫ y, y ∂S = _
    linarith

/-- [INC-P013, Lemma `lem:tv-max-mean`] The largest mean of a law within total variation `L` of `Q'`
is attained, and is an infimum over the clipping levels `t ∈ [0, 1]`. -/
theorem tv_max_mean {Q' : ProbabilityMeasure ℝ} (hQ' : Q' ∈ unitIntervalLaws) {L : ℝ}
    (hL : L ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest ((fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ)[id]) ''
        {Q ∈ unitIntervalLaws | unitIpm unitTvClass Q Q' ≤ L})
      (⨅ t : Set.Icc (0 : ℝ) 1, ((1 - (t : ℝ)) * L + ∫ y, max y (t : ℝ) ∂(Q' : Measure ℝ))) := by
  have hle : ∀ Q ∈ unitIntervalLaws, unitIpm unitTvClass Q Q' ≤ L → (Q : Measure ℝ)[id] ≤
      ⨅ t : Set.Icc (0 : ℝ) 1, ((1 - (t : ℝ)) * L + ∫ y, max y (t : ℝ) ∂(Q' : Measure ℝ)) :=
    fun Q hQ hd ↦ le_ciInf fun t ↦ integral_id_le_of_unitIpm_le hQ hQ' hd t.property
  obtain ⟨t, ht, Q, hQ, hd, hm⟩ := exists_integral_id_eq hQ' hL
  refine ⟨⟨Q, ⟨hQ, hd⟩, le_antisymm (hle Q hQ hd) ?_⟩, ?_⟩
  · refine (ciInf_le ⟨(Q : Measure ℝ)[id], ?_⟩ (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1)).trans_eq hm.symm
    rintro _ ⟨s, rfl⟩
    exact integral_id_le_of_unitIpm_le hQ hQ' hd s.property
  · rintro _ ⟨R, ⟨hR, hRd⟩, rfl⟩
    exact hle R hR hRd

end Incognita.P013
