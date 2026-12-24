/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitRelations
public import LMLExplore.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Probability.CDF

/-! # P013: weak lower semicontinuity of the four distances

[INC-P013, Lemma `lem:lsc-d`]. If `P_n → P` and `Q_n → Q` weakly among the laws of `[0, 1]`, then
`d(P, Q) ≤ liminf_n d(P_n, Q_n)` for the total variation, the Kolmogorov distance, `W₁` and the mean
gap.

The main step is `eventually_lt_unitIpm`: every `b < d(P, Q)` is eventually below `d(P_n, Q_n)`,
along any filter. For `W₁` and the mean gap the test functions are continuous on `[0, 1]`; for the
total variation, a test function is approximated in `L¹(P + Q)` by a continuous one; for the
Kolmogorov distance, `P_n([0, u))` and `Q_n([0, u])` are controlled at some `u` slightly larger than
`s` by the portmanteau theorem, and `u ↓ s` by right-continuity of the distribution function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-- The test functions of each of the four distances have values in `[0, 1]` on `[0, 1]`. -/
lemma subset_unitTvClass {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) : 𝓕 ⊆ unitTvClass := by
  rcases h𝓕 with rfl | rfl | rfl | rfl
  · exact subset_rfl
  · rintro _ ⟨s, rfl⟩
    exact ⟨measurable_one.indicator measurableSet_Iic, fun x _ ↦
      ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x,
        Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x⟩⟩
  · exact fun f hf ↦ ⟨hf.1, hf.2.1⟩
  · rintro _ rfl
    exact id_mem_unitTvClass

/-- A test function bounds the distance from below. -/
lemma abs_integral_sub_le_unitIpm {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ⊆ unitTvClass)
    {P Q : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hQ : Q ∈ unitIntervalLaws)
    {f : ℝ → ℝ} (hf : f ∈ 𝓕) :
    |∫ x, f x ∂(P : Measure ℝ) - ∫ x, f x ∂(Q : Measure ℝ)| ≤ unitIpm 𝓕 P Q :=
  le_ciSup (bddAbove_range_abs_integral_sub (mem_unitIntervalLaws_iff.1 hP)
    (mem_unitIntervalLaws_iff.1 hQ) h𝓕) (⟨f, hf⟩ : 𝓕)

section Eventually

variable {ι : Type*} {L : Filter ι} {Pn Qn : ι → ProbabilityMeasure ℝ} {P Q : ProbabilityMeasure ℝ}

/-- On the laws of `[0, 1]`, the integral of a function continuous on `[0, 1]` is weakly
continuous. -/
lemma tendsto_integral_of_continuousOn (hPn : ∀ᶠ n in L, Pn n ∈ unitIntervalLaws)
    (hP : P ∈ unitIntervalLaws) (hPlim : Tendsto Pn L (𝓝 P)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    Tendsto (fun n ↦ ∫ x, f x ∂(Pn n : Measure ℝ)) L (𝓝 (∫ x, f x ∂(P : Measure ℝ))) := by
  have h := FiniteMeasure.continuousOn_integral_of_continuousOn isClosed_Icc hf
    (isCompact_Icc.image_of_continuousOn hf).isBounded P.toFiniteMeasure
    (mem_unitIntervalLaws_iff.1 hP)
  exact h.tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨(ProbabilityMeasure.toFiniteMeasure_continuous.tendsto P).comp hPlim,
      hPn.mono fun _ h ↦ mem_unitIntervalLaws_iff.1 h⟩)

/-- [INC-P013, Lemma `lem:lsc-d`], for a test function continuous on `[0, 1]`. -/
lemma eventually_lt_unitIpm_of_continuousOn {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ⊆ unitTvClass)
    (hPn : ∀ᶠ n in L, Pn n ∈ unitIntervalLaws) (hQn : ∀ᶠ n in L, Qn n ∈ unitIntervalLaws)
    (hP : P ∈ unitIntervalLaws) (hQ : Q ∈ unitIntervalLaws)
    (hPlim : Tendsto Pn L (𝓝 P)) (hQlim : Tendsto Qn L (𝓝 Q))
    {f : ℝ → ℝ} (hf : f ∈ 𝓕) (hfc : ContinuousOn f (Set.Icc 0 1)) {b : ℝ}
    (hb : b < |∫ x, f x ∂(P : Measure ℝ) - ∫ x, f x ∂(Q : Measure ℝ)|) :
    ∀ᶠ n in L, b < unitIpm 𝓕 (Pn n) (Qn n) := by
  have h := ((tendsto_integral_of_continuousOn hPn hP hPlim hfc).sub
    (tendsto_integral_of_continuousOn hQn hQ hQlim hfc)).abs
  filter_upwards [h.eventually_const_lt hb, hPn, hQn] with n hn h1 h2
  exact hn.trans_le (abs_integral_sub_le_unitIpm h𝓕 h1 h2 hf)

/-- A test function of the total variation is approximated in `L¹(P)` and `L¹(Q)` by a continuous
one. -/
lemma exists_continuous_mem_unitTvClass (hP : P ∈ unitIntervalLaws) (hQ : Q ∈ unitIntervalLaws)
    {f : ℝ → ℝ} (hf : f ∈ unitTvClass) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ unitTvClass, Continuous g ∧
      |∫ x, f x ∂(P : Measure ℝ) - ∫ x, g x ∂(P : Measure ℝ)| ≤ ε ∧
      |∫ x, f x ∂(Q : Measure ℝ) - ∫ x, g x ∂(Q : Measure ℝ)| ≤ ε := by
  have hint : ∀ {R : ProbabilityMeasure ℝ}, R ∈ unitIntervalLaws → ∀ {h : ℝ → ℝ},
      h ∈ unitTvClass → Integrable h (R : Measure ℝ) := fun hR _ hh ↦
    .of_mem_Icc 0 1 hh.1.aemeasurable ((mem_unitIntervalLaws_iff.1 hR).mono hh.2)
  obtain ⟨g, hg, hgi⟩ :=
    ((hint hP hf).add_measure (hint hQ hf)).exists_boundedContinuous_integral_sub_le hε
  have hgm : (fun x ↦ max 0 (min 1 (g x))) ∈ unitTvClass :=
    ⟨by fun_prop, fun x _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hfg : Integrable (fun x ↦ ‖f x - g x‖) ((P : Measure ℝ) + (Q : Measure ℝ)) :=
    (((hint hP hf).add_measure (hint hQ hf)).sub hgi).norm
  have key : ∀ {R : ProbabilityMeasure ℝ}, R ∈ unitIntervalLaws →
      (R : Measure ℝ) ≤ (P : Measure ℝ) + (Q : Measure ℝ) →
      |∫ x, f x ∂(R : Measure ℝ) - ∫ x, max 0 (min 1 (g x)) ∂(R : Measure ℝ)| ≤ ε := by
    intro R hR hle
    rw [← integral_sub (hint hR hf) (hint hR hgm)]
    refine (abs_integral_le_integral_abs).trans (le_trans ?_ hg)
    refine (integral_mono_ae ((hint hR hf).sub (hint hR hgm)).abs (hfg.mono_measure hle)
      ((mem_unitIntervalLaws_iff.1 hR).mono fun x hx ↦ ?_)).trans
      (integral_mono_measure hle (ae_of_all _ fun _ ↦ norm_nonneg _) hfg)
    have h1 := hf.2 x hx
    have h2 := abs_max_sub_max_le_abs (min 1 (f x)) (min 1 (g x)) 0
    have h3 := abs_min_sub_min_le_max 1 (f x) 1 (g x)
    rw [min_eq_right h1.2, max_eq_left h1.1] at h2
    rw [min_eq_right h1.2, sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h3
    simpa only [Pi.sub_apply, max_comm, Real.norm_eq_abs] using h2.trans h3
  exact ⟨_, hgm, by fun_prop, key hP (Measure.le_add_right le_rfl),
    key hQ (Measure.le_add_left le_rfl)⟩

/-- [INC-P013, Lemma `lem:lsc-d`], one side of the Kolmogorov distance. -/
lemma eventually_lt_unitIpm_unitKsClass
    (hPn : ∀ᶠ n in L, Pn n ∈ unitIntervalLaws) (hQn : ∀ᶠ n in L, Qn n ∈ unitIntervalLaws)
    (hQ : Q ∈ unitIntervalLaws)
    (hPlim : Tendsto Pn L (𝓝 P)) (hQlim : Tendsto Qn L (𝓝 Q)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {b : ℝ} (hb : b < (P : Measure ℝ).real (Set.Iic s) - (Q : Measure ℝ).real (Set.Iic s)) :
    ∀ᶠ n in L, b < unitIpm unitKsClass (Pn n) (Qn n) := by
  rcases lt_or_ge b 0 with hb0 | hb0
  · exact .of_forall fun n ↦ hb0.trans_le (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
  have hs1 : s < 1 := by
    refine hs.2.lt_of_ne ?_
    rintro rfl
    have h1 : (Q : Measure ℝ).real (Set.Iic 1) = 1 := by
      rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1, ENNReal.toReal_one]
      exact ae_iff.1 ((mem_unitIntervalLaws_iff.1 hQ).mono fun x hx ↦ hx.2)
    linarith [measureReal_le_one (μ := (P : Measure ℝ)) (s := Set.Iic (1 : ℝ))]
  -- a point `u > s` at which the gap is still larger than `b`
  have hrc : Tendsto (fun u ↦ (Q : Measure ℝ).real (Set.Iic u)) (𝓝[>] s)
      (𝓝 ((Q : Measure ℝ).real (Set.Iic s))) := by
    have h := ((cdf (Q : Measure ℝ)).right_continuous s).mono_left
      (nhdsWithin_mono s Set.Ioi_subset_Ici_self)
    simpa only [← cdf_eq_real] using h
  obtain ⟨u, hu, hsu⟩ := ((hrc.eventually_lt_const
    (show _ < (P : Measure ℝ).real (Set.Iic s) - b by linarith)).and
    (Ioo_mem_nhdsGT hs1)).exists
  obtain ⟨t, ht1, ht2⟩ := exists_between hu
  have ht0 : 0 ≤ t := measureReal_nonneg.trans ht1.le
  have hP' : ENNReal.ofReal (t + b) < (P : Measure ℝ) (Set.Iio u) := by
    refine lt_of_lt_of_le ?_ (measure_mono (Set.Iic_subset_Iio.2 hsu.1))
    rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).2 (by linarith)
  have hQ' : (Q : Measure ℝ) (Set.Iic u) < ENNReal.ofReal t := by
    rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg measureReal_nonneg).2 ht1
  filter_upwards [hPn, hQn, eventually_lt_of_lt_liminf (hP'.trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hPlim isOpen_Iio)),
    eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQlim
    isClosed_Iic).trans_lt hQ')] with n h1 h2 h3 h4
  have h5 := abs_integral_sub_le_unitIpm (subset_unitTvClass (𝓕 := unitKsClass) (by
    simp [unitDistanceClasses])) h1 h2 ⟨⟨u, hs.1.trans hsu.1.le, hsu.2.le⟩, rfl⟩
  simp only [integral_indicator_one measurableSet_Iic] at h5
  have h6 : t + b < (Pn n : Measure ℝ).real (Set.Iic u) := by
    refine (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)).1
      (h3.trans_le (measure_mono Set.Iio_subset_Iic_self))
  have h7 : (Qn n : Measure ℝ).real (Set.Iic u) < t :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 h4
  linarith [le_abs_self ((Pn n : Measure ℝ).real (Set.Iic u) - (Qn n : Measure ℝ).real (Set.Iic u))]

/-- [INC-P013, Lemma `lem:lsc-d`], along any filter: a value below `d(P, Q)` is eventually below
`d(P_n, Q_n)`. -/
lemma eventually_lt_unitIpm {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (hPn : ∀ᶠ n in L, Pn n ∈ unitIntervalLaws) (hQn : ∀ᶠ n in L, Qn n ∈ unitIntervalLaws)
    (hP : P ∈ unitIntervalLaws) (hQ : Q ∈ unitIntervalLaws)
    (hPlim : Tendsto Pn L (𝓝 P)) (hQlim : Tendsto Qn L (𝓝 Q)) {b : ℝ} (hb : b < unitIpm 𝓕 P Q) :
    ∀ᶠ n in L, b < unitIpm 𝓕 (Pn n) (Qn n) := by
  have hsub := subset_unitTvClass h𝓕
  have hne : Nonempty 𝓕 := by
    rcases h𝓕 with rfl | rfl | rfl | rfl
    exacts [⟨⟨_, id_mem_unitTvClass⟩⟩, ⟨⟨_, ⟨0, by simp⟩, rfl⟩⟩, ⟨⟨_, id_mem_unitW1Class⟩⟩,
      ⟨⟨id, rfl⟩⟩]
  obtain ⟨⟨f, hf⟩, hfb⟩ := exists_lt_of_lt_ciSup hb
  have hcont := fun hfc ↦
    eventually_lt_unitIpm_of_continuousOn hsub hPn hQn hP hQ hPlim hQlim hf hfc hfb
  rcases h𝓕 with rfl | rfl | rfl | rfl
  · obtain ⟨g, hg, hgc, h1, h2⟩ := exists_continuous_mem_unitTvClass hP hQ hf
      (ε := (|∫ x, f x ∂(P : Measure ℝ) - ∫ x, f x ∂(Q : Measure ℝ)| - b) / 3)
      (by dsimp only at hfb; linarith)
    refine eventually_lt_unitIpm_of_continuousOn hsub hPn hQn hP hQ hPlim hQlim hg
      hgc.continuousOn ?_
    dsimp only at hfb
    grind
  · obtain ⟨s, rfl⟩ := hf
    simp only [integral_indicator_one measurableSet_Iic] at hfb
    rcases lt_abs.1 hfb with h | h
    · exact eventually_lt_unitIpm_unitKsClass hPn hQn hQ hPlim hQlim s.property h
    · have h' := eventually_lt_unitIpm_unitKsClass hQn hPn hP hQlim hPlim s.property
        (h.trans_eq (neg_sub _ _))
      simpa only [unitIpm, abs_sub_comm] using h'
  · exact hcont hf.2.2.continuousOn
  · exact hcont (by obtain rfl := hf; exact continuousOn_id)

end Eventually

/-- [INC-P013, Lemma `lem:lsc-d`] Each of the four distances is weakly lower semicontinuous on the
laws of `[0, 1]`. -/
theorem distance_lsc {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {Pn Qn : ℕ → ProbabilityMeasure ℝ} {P Q : ProbabilityMeasure ℝ}
    (hPn : ∀ n, Pn n ∈ unitIntervalLaws) (hQn : ∀ n, Qn n ∈ unitIntervalLaws)
    (hP : P ∈ unitIntervalLaws) (hQ : Q ∈ unitIntervalLaws)
    (hPlim : Tendsto Pn atTop (𝓝 P)) (hQlim : Tendsto Qn atTop (𝓝 Q)) :
    unitIpm 𝓕 P Q ≤ liminf (fun n ↦ unitIpm 𝓕 (Pn n) (Qn n)) atTop := by
  have hle1 : ∀ n, unitIpm 𝓕 (Pn n) (Qn n) ≤ 1 := fun n ↦ Real.iSup_le (fun f ↦ by
    have h1 := integral_mem_Icc_of_mem_unitTvClass (mem_unitIntervalLaws_iff.1 (hPn n))
      (subset_unitTvClass h𝓕 f.property)
    have h2 := integral_mem_Icc_of_mem_unitTvClass (mem_unitIntervalLaws_iff.1 (hQn n))
      (subset_unitTvClass h𝓕 f.property)
    exact abs_sub_le_iff.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩) zero_le_one
  refine le_of_forall_lt fun b hb ↦ ?_
  obtain ⟨b', hbb', hb'⟩ := exists_between hb
  refine hbb'.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hle1) ?_)
  exact (eventually_lt_unitIpm h𝓕 (.of_forall hPn) (.of_forall hQn) hP hQ hPlim hQlim hb').mono
    fun _ h ↦ h.le

end Incognita.P013
