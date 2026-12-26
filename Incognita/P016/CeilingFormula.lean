/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.Gain
public import Incognita.P013.StrictAlternatives
public import Incognita.P013.TvMaxMean
public import Incognita.TransferBandits.CriticalArm
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

/-! # P016, lem:ceiling: the ceiling in closed form

Proof of `Incognita.Statements.P016.ceiling_formula` [INC-P016, Lemma `lem:ceiling`]. Write
`F_P(u) = P([0, u])`.

* `integral_max_eq`: `∫ max(y, t) dP = 1 - ∫_t^1 F_P(u) du` for `t ∈ [0, 1]`; at `t = 0`, the mean.
* `integral_abs_sub_le_unitIpm` (eq:w1-cdf): `∫_0^1 |F_P - F_{P'}| ≤ W₁(P, P')`, from Tau Ceti's
  formula for `W₁` on the line.
* `unitCeiling_eq_min`: the ceiling for the mean gap and `W₁`, attained by `(1 - s) P + s δ_1`.
* `unitCeiling_eq_one_sub_integral`: the ceiling for the total variation and the Kolmogorov
  distance. The law that attains it is that of [INC-P013, Lemma `lem:tv-max-mean`]
  (`Incognita.P013.exists_integral_id_eq`), which moves the lowest mass `l` of `P` to `1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P016

variable {P P' : ProbabilityMeasure ℝ}

/-- The distribution function `u ↦ P([0, u])` is monotone. -/
lemma monotone_measureReal_Icc_zero (P : ProbabilityMeasure ℝ) :
    Monotone fun u : ℝ ↦ (P : Measure ℝ).real (Set.Icc 0 u) :=
  fun _ _ h ↦ measureReal_mono (Set.Icc_subset_Icc_right h)

/-- The function `u ↦ (P([0, u]) - l)_+` is monotone. -/
lemma monotone_max_measureReal_Icc_zero_sub (P : ProbabilityMeasure ℝ) (l : ℝ) :
    Monotone fun u : ℝ ↦ max ((P : Measure ℝ).real (Set.Icc 0 u) - l) 0 :=
  fun _ _ h ↦ max_le_max_right _ (sub_le_sub_right (monotone_measureReal_Icc_zero P h) l)

/-- For a law on `[0, 1]`, `P([0, u]) = P((-∞, u])`. -/
lemma measureReal_Icc_zero_eq_Iic (hP : P ∈ unitIntervalLaws) (u : ℝ) :
    (P : Measure ℝ).real (Set.Icc 0 u) = (P : Measure ℝ).real (Set.Iic u) :=
  measureReal_congr (Filter.eventuallyEqSet_iff.2 ((mem_unitIntervalLaws_iff.1 hP).mono fun _ hx ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨hx.1, h⟩⟩))

/-- [INC-P016, proof of Lemma `lem:ceiling`] By Fubini, the mean of a law on `[0, 1]` clipped at the
level `t ∈ [0, 1]` is `1 - ∫_t^1 P([0, u]) du`. -/
lemma integral_max_eq (hP : P ∈ unitIntervalLaws) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, max y t ∂(P : Measure ℝ) =
      1 - ∫ u in t..1, (P : Measure ℝ).real (Set.Icc 0 u) := by
  have hae := mem_unitIntervalLaws_iff.1 hP
  have hint : Integrable (fun y ↦ max y t) (P : Measure ℝ) :=
    .of_mem_Icc 0 1 (by fun_prop) (hae.mono fun y hy ↦
      ⟨le_max_of_le_left hy.1, max_le hy.2 ht.2⟩)
  have h := Integrable.integral_eq_integral_Ioc_meas_le (M := 1 - t)
    ((integrable_const (1 : ℝ)).sub hint)
    (hae.mono fun y hy ↦ sub_nonneg.2 (max_le hy.2 ht.2))
    (ae_of_all _ fun y ↦ sub_le_sub_left (le_max_right y t) 1)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul] at h
  have h1 : ∫ v in Set.Ioc 0 (1 - t), (P : Measure ℝ).real {y | v ≤ 1 - max y t} =
      ∫ v in (0 : ℝ)..(1 - t), (P : Measure ℝ).real (Set.Icc 0 (1 - v)) := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.2 ht.2)]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    rw [measureReal_Icc_zero_eq_Iic hP]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · intro hy
      linarith [le_max_left y t]
    · intro hy
      linarith [max_le hy (by linarith [hv.2] : t ≤ 1 - v)]
  rw [h1, intervalIntegral.integral_comp_sub_left
    (fun u ↦ (P : Measure ℝ).real (Set.Icc 0 u)) 1, sub_sub_cancel, sub_zero] at h
  linarith

/-- [INC-P016, proof of Lemma `lem:ceiling`] The mean of a law on `[0, 1]` is
`1 - ∫_0^1 P([0, u]) du`. -/
lemma integral_id_eq_one_sub (hP : P ∈ unitIntervalLaws) :
    (P : Measure ℝ)[id] = 1 - ∫ u in (0 : ℝ)..1, (P : Measure ℝ).real (Set.Icc 0 u) := by
  rw [← integral_max_eq hP ⟨le_rfl, zero_le_one⟩]
  exact integral_congr_ae ((mem_unitIntervalLaws_iff.1 hP).mono fun y hy ↦ (max_eq_left hy.1).symm)

/-- [INC-P016, proof of Lemma `lem:ceiling`, eq:w1-cdf] The area between the distribution functions
of two laws on `[0, 1]` is at most `W₁`. -/
lemma integral_abs_sub_le_unitIpm (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws) :
    ∫ u in (0 : ℝ)..1, |(P : Measure ℝ).real (Set.Icc 0 u) - (P' : Measure ℝ).real (Set.Icc 0 u)| ≤
      unitIpm unitW1Class P P' := by
  have hae := mem_unitIntervalLaws_iff.1 hP
  have hae' := mem_unitIntervalLaws_iff.1 hP'
  have htop : TauCeti.wassersteinEDist 1 (P : Measure ℝ) P' ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (Metric.isBounded_Icc 0 1) hae)).1
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (Metric.isBounded_Icc 0 1) hae')
  have hm : Measurable fun u : ℝ ↦
      |(P : Measure ℝ).real (Set.Icc 0 u) - (P' : Measure ℝ).real (Set.Icc 0 u)| :=
    ((monotone_measureReal_Icc_zero P).measurable.sub
      (monotone_measureReal_Icc_zero P').measurable).abs
  rw [unitIpm_unitW1Class_eq_toReal_wassersteinEDist hae hae',
    intervalIntegral.integral_of_le zero_le_one,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      hm.aestronglyMeasurable]
  refine ENNReal.toReal_mono htop ?_
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
  refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun u ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs, cdf_eq_real, cdf_eq_real, measureReal_Icc_zero_eq_Iic hP,
    measureReal_Icc_zero_eq_Iic hP']

/-- A bound on the means of the laws within `l` of `P` bounds the ceiling. -/
lemma unitCeiling_le {𝓕 : Set (ℝ → ℝ)} {l b : ℝ} (hl : 0 ≤ l) (hP : P ∈ unitIntervalLaws)
    (h : ∀ Q ∈ unitIntervalLaws, unitIpm 𝓕 Q P ≤ l → (Q : Measure ℝ)[id] ≤ b) :
    unitCeiling 𝓕 l P ≤ b := by
  refine csSup_le ⟨_, P, ⟨hP, (unitIpm_self 𝓕 _).trans_le hl⟩, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact h Q hQ.1 hQ.2

/-- A law within `l` of `P` bounds the ceiling from below by its mean. -/
lemma le_unitCeiling {𝓕 : Set (ℝ → ℝ)} {l : ℝ} {Q : ProbabilityMeasure ℝ}
    (hQ : Q ∈ unitIntervalLaws) (hd : unitIpm 𝓕 Q P ≤ l) :
    (Q : Measure ℝ)[id] ≤ unitCeiling 𝓕 l P :=
  le_csSup ⟨1, mem_upperBounds_unitCeiling 𝓕 l P⟩ ⟨Q, ⟨hQ, hd⟩, rfl⟩

/-- [INC-P016, Lemma `lem:ceiling`, eq:ceiling] For the mean gap and `W₁`, the ceiling is
`min (m(P) + l, 1)`. -/
lemma unitCeiling_eq_min {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 = unitMeanClass ∨ 𝓕 = unitW1Class)
    (hP : P ∈ unitIntervalLaws) {l : ℝ} (hl : 0 ≤ l) :
    unitCeiling 𝓕 l P = min ((P : Measure ℝ)[id] + l) 1 := by
  have hae := mem_unitIntervalLaws_iff.1 hP
  have hm := integral_id_mem_Icc_of_ae_mem_Icc hae
  have h𝓕' : 𝓕 ∈ unitDistanceClasses := by
    rcases h𝓕 with rfl | rfl <;> simp [unitDistanceClasses]
  have hsub : 𝓕 ⊆ unitW1Class := by
    rcases h𝓕 with rfl | rfl
    · rintro _ rfl
      exact id_mem_unitW1Class
    · exact subset_rfl
  refine le_antisymm (unitCeiling_le hl hP fun Q hQ hd ↦ le_min ?_
    (integral_id_mem_Icc_of_ae_mem_Icc (mem_unitIntervalLaws_iff.1 hQ)).2) ?_
  · linarith [(abs_le.1 ((P013.abs_integral_id_sub_le_unitIpm h𝓕' hQ hP).trans hd)).2]
  -- the law `(1 - s) P + s δ_1`, with `s (1 - m(P)) = min l (1 - m(P))`
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = (P : Measure ℝ)[id] := ⟨_, rfl⟩
  rw [← hmdef] at hm ⊢
  have hm1 : 0 ≤ 1 - m := sub_nonneg.2 hm.2
  obtain ⟨s, hs, hsm⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, s * (1 - m) = min l (1 - m) := by
    refine ⟨min l (1 - m) / (1 - m), ⟨div_nonneg (le_min hl hm1) hm1,
      div_le_one_of_le₀ (min_le_right _ _) hm1⟩, div_mul_cancel_of_imp fun h ↦ ?_⟩
    rw [h, min_eq_right hl]
  obtain ⟨S, hS⟩ : ∃ S : Measure ℝ, S = ENNReal.ofReal (1 - s) • (P : Measure ℝ) +
      ENNReal.ofReal 0 • (P : Measure ℝ) + ENNReal.ofReal s • Measure.dirac 1 := ⟨_, rfl⟩
  obtain ⟨hp, hsupp, hint⟩ := P013.mix_dirac_one hP hP (sub_nonneg.2 hs.2) le_rfl hs.1
    (by ring) hS
  have hmean : ∫ x, id x ∂S = m + s * (1 - m) := by
    rw [hint id id_mem_unitTvClass, ← hmdef, id]
    ring
  have hle := le_unitCeiling (𝓕 := 𝓕) (P := P) (l := l) (Q := ⟨S, hp⟩)
    (mem_unitIntervalLaws_iff.2 hsupp) (Real.iSup_le (fun f ↦ ?_) hl)
  · refine le_trans (le_of_eq ?_) (hmean.symm.trans_le hle)
    rw [hsm, ← min_add_add_left, add_sub_cancel]
  · -- `|∫ f dS - ∫ f dP| = s |f(1) - ∫ f dP| ≤ s ∫ (1 - x) dP ≤ l`
    obtain ⟨f, hf⟩ := f
    have hf1 := hsub hf
    have hfi : Integrable f (P : Measure ℝ) := .of_mem_Icc 0 1 hf1.1.aemeasurable (hae.mono hf1.2.1)
    have hid : Integrable id (P : Measure ℝ) := .of_mem_Icc 0 1 measurable_id.aemeasurable hae
    have h1 : |f 1 - ∫ x, f x ∂(P : Measure ℝ)| ≤ 1 - m := by
      have h2 : f 1 - ∫ x, f x ∂(P : Measure ℝ) = ∫ x, (f 1 - f x) ∂(P : Measure ℝ) := by
        rw [integral_sub (integrable_const _) hfi]
        simp
      have h3 : 1 - m = ∫ x, (1 - id x) ∂(P : Measure ℝ) := by
        rw [integral_sub (integrable_const _) hid, hmdef]
        simp
      rw [h2, h3]
      refine (abs_integral_le_integral_abs).trans (integral_mono_ae
        ((integrable_const _).sub hfi).abs ((integrable_const _).sub hid) (hae.mono fun x hx ↦ ?_))
      have h := hf1.2.2.dist_le_mul 1 ⟨zero_le_one, le_rfl⟩ x hx
      rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
        abs_of_nonneg (sub_nonneg.2 hx.2)] at h
    change |∫ x, f x ∂S - ∫ x, f x ∂(P : Measure ℝ)| ≤ l
    rw [hint f ⟨hf1.1, hf1.2.1⟩]
    calc |(1 - s) * ∫ x, f x ∂(P : Measure ℝ) + 0 * ∫ x, f x ∂(P : Measure ℝ) + s * f 1 -
          ∫ x, f x ∂(P : Measure ℝ)| = s * |f 1 - ∫ x, f x ∂(P : Measure ℝ)| := by
          rw [← abs_of_nonneg hs.1, ← abs_mul, abs_of_nonneg hs.1]
          congr 1
          ring
      _ ≤ s * (1 - m) := mul_le_mul_of_nonneg_left h1 hs.1
      _ ≤ l := hsm.trans_le (min_le_left _ _)

/-- [INC-P016, Lemma `lem:ceiling`, eq:ceiling] For the total variation and the Kolmogorov distance,
the ceiling is `1 - ∫_0^1 (P([0, u]) - l)_+ du`. -/
lemma unitCeiling_eq_one_sub_integral {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 = unitTvClass ∨ 𝓕 = unitKsClass) (hP : P ∈ unitIntervalLaws) {l : ℝ} (hl : 0 ≤ l) :
    unitCeiling 𝓕 l P =
      1 - ∫ u in (0 : ℝ)..1, max ((P : Measure ℝ).real (Set.Icc 0 u) - l) 0 := by
  have h𝓕' : 𝓕 ∈ unitDistanceClasses := by
    rcases h𝓕 with rfl | rfl <;> simp [unitDistanceClasses]
  have hks : unitKsClass ⊆ 𝓕 := by
    rcases h𝓕 with rfl | rfl
    exacts [P013.subset_unitTvClass (by simp [unitDistanceClasses]), subset_rfl]
  have hsub := P013.subset_unitTvClass h𝓕'
  have hFi (a : ℝ) := (monotone_max_measureReal_Icc_zero_sub P l).intervalIntegrable
    (μ := volume) (a := a) (b := 1)
  have hpos (u : ℝ) : 0 ≤ max ((P : Measure ℝ).real (Set.Icc 0 u) - l) 0 := le_max_right _ _
  refine le_antisymm (unitCeiling_le hl hP fun Q hQ hd ↦ ?_) ?_
  · -- `F_Q ≥ (F_P - l)_+`
    rw [integral_id_eq_one_sub hQ]
    refine sub_le_sub_left (intervalIntegral.integral_mono_on zero_le_one (hFi 0)
      (monotone_measureReal_Icc_zero Q).intervalIntegrable fun u hu ↦
        max_le ?_ measureReal_nonneg) 1
    have h := (abs_le.1 ((P013.abs_integral_sub_le_unitIpm hsub hQ hP (hks ⟨⟨u, hu⟩, rfl⟩)).trans
      hd)).1
    rw [integral_indicator_one measurableSet_Iic, integral_indicator_one measurableSet_Iic] at h
    rw [measureReal_Icc_zero_eq_Iic hP, measureReal_Icc_zero_eq_Iic hQ]
    linarith
  -- a law within `l` in total variation is within `l` for `𝓕`
  have hmono {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws)
      (hd : unitIpm unitTvClass Q P ≤ l) : unitIpm 𝓕 Q P ≤ l :=
    Real.iSup_le (fun f ↦ (P013.abs_integral_sub_le_unitIpm subset_rfl hQ hP
      (hsub f.property)).trans hd) hl
  rcases le_total l 1 with hl1 | hl1
  · -- the lowest mass `l` of `P` is moved to `1`
    obtain ⟨t, ht, Q, hQ, hd, hm⟩ := P013.exists_integral_id_eq hP ⟨hl, hl1⟩
    refine le_trans ?_ (hm.symm.trans_le (le_unitCeiling hQ (hmono hQ hd)))
    have hF := (monotone_measureReal_Icc_zero P).intervalIntegrable (μ := volume) (a := t) (b := 1)
    have h1 : ∫ u in t..1, ((P : Measure ℝ).real (Set.Icc 0 u) - l) ≤
        ∫ u in (0 : ℝ)..1, max ((P : Measure ℝ).real (Set.Icc 0 u) - l) 0 :=
      (intervalIntegral.integral_mono_on ht.2 (hF.sub intervalIntegrable_const) (hFi t)
        fun u _ ↦ le_max_left _ _).trans (intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
          (ae_of_all _ hpos) (hFi 0))
    rw [intervalIntegral.integral_sub hF intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul] at h1
    rw [integral_max_eq hP ht]
    linarith
  · -- `δ_1`, for `l ≥ 1`
    have h1 : diracProba (1 : ℝ) ∈ unitIntervalLaws :=
      mem_unitIntervalLaws_iff.2 ((ae_dirac_iff measurableSet_Icc).2 ⟨zero_le_one, le_rfl⟩)
    have hle := le_unitCeiling (𝓕 := 𝓕) (P := P) (l := l) h1 (hmono h1 (Real.iSup_le (fun f ↦ by
      have h2 := integral_mem_Icc_of_mem_unitTvClass (mem_unitIntervalLaws_iff.1 h1) f.property
      have h3 := integral_mem_Icc_of_mem_unitTvClass (mem_unitIntervalLaws_iff.1 hP) f.property
      exact (abs_sub_le_iff.2 ⟨by linarith [h2.2, h3.1], by linarith [h2.1, h3.2]⟩).trans hl1) hl))
    have h4 : ((diracProba (1 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ)[id] = 1 :=
      integral_dirac id 1
    rw [h4] at hle
    exact (sub_le_self _ (intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ hpos u)).trans hle

/-- [INC-P016, Lemma `lem:ceiling`] The ceiling `β(P, l)` is `min (m(P) + l, 1)` for the mean gap
and `W₁`, and `1 - ∫_0^1 (P([0, u]) - l)_+ du` for the total variation and the Kolmogorov distance;
for the four distances it is `1`-Lipschitz in `P` for `W₁`. -/
theorem ceiling_formula :
    (∀ 𝓕 : Set (ℝ → ℝ), 𝓕 = unitMeanClass ∨ 𝓕 = unitW1Class →
      ∀ P : ProbabilityMeasure ℝ, P ∈ unitIntervalLaws → ∀ l : ℝ, 0 ≤ l →
        unitCeiling 𝓕 l P = min ((P : Measure ℝ)[id] + l) 1) ∧
    (∀ 𝓕 : Set (ℝ → ℝ), 𝓕 = unitTvClass ∨ 𝓕 = unitKsClass →
      ∀ P : ProbabilityMeasure ℝ, P ∈ unitIntervalLaws → ∀ l : ℝ, 0 ≤ l →
        unitCeiling 𝓕 l P =
          1 - ∫ u in (0 : ℝ)..1, max ((P : Measure ℝ).real (Set.Icc 0 u) - l) 0) ∧
    (∀ 𝓕 ∈ unitDistanceClasses, ∀ P P' : ProbabilityMeasure ℝ, P ∈ unitIntervalLaws →
      P' ∈ unitIntervalLaws → ∀ l : ℝ, 0 ≤ l →
        |unitCeiling 𝓕 l P - unitCeiling 𝓕 l P'| ≤ unitIpm unitW1Class P P') := by
  refine ⟨fun 𝓕 h𝓕 P hP l hl ↦ unitCeiling_eq_min h𝓕 hP hl,
    fun 𝓕 h𝓕 P hP l hl ↦ unitCeiling_eq_one_sub_integral h𝓕 hP hl, fun 𝓕 h𝓕 P P' hP hP' l hl ↦ ?_⟩
  have h : (𝓕 = unitMeanClass ∨ 𝓕 = unitW1Class) ∨ (𝓕 = unitTvClass ∨ 𝓕 = unitKsClass) := by
    rcases h𝓕 with h | h | h | h
    exacts [.inr (.inl h), .inr (.inr h), .inl (.inr h), .inl (.inl h)]
  rcases h with h | h
  · rw [unitCeiling_eq_min h hP hl, unitCeiling_eq_min h hP' hl]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [add_sub_add_right_eq_sub]
      exact P013.abs_integral_id_sub_le_unitIpm (by simp [unitDistanceClasses]) hP hP'
    · rw [sub_self, abs_zero]
      exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
  · rw [unitCeiling_eq_one_sub_integral h hP hl, unitCeiling_eq_one_sub_integral h hP' hl,
      sub_sub_sub_cancel_left, abs_sub_comm]
    have hi (R : ProbabilityMeasure ℝ) := (monotone_max_measureReal_Icc_zero_sub R l)
      |>.intervalIntegrable (μ := volume) (a := 0) (b := 1)
    rw [← intervalIntegral.integral_sub (hi P) (hi P')]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one ((hi P).sub (hi P')).abs
        ((monotone_measureReal_Icc_zero P).intervalIntegrable.sub
          (monotone_measureReal_Icc_zero P').intervalIntegrable).abs fun u _ ↦ ?_).trans
        (integral_abs_sub_le_unitIpm hP hP'))
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_right]

end Incognita.P016
