/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureNhds
public import Incognita.ForMathlib.Probability.Moments.Hoeffding
public import Incognita.P000.Deviations
public import Incognita.P005.NormalisedCompact
public import Incognita.P005.WellDefined
public import Incognita.P019.MomentDuality
public import Incognita.StochasticBandits.FirstOrderIndices
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # P019, `cor:families`(d): compactness, measurability, and lower deviation for heavy tails

* `dInf_momentLaws_mean_lt_eq`: restricting to mean `< D^{1/(1+γ)}` does not change `dInf`.
* `isClosed_and_isCompact_momentLaws`: `momentLaws γ D` is weakly closed and compact.
* `tendsto_integral_id_of_mem_momentLaws`: weak continuity of the mean on `momentLaws γ D`.
* `dInf_momentLaws_lsc_and_pos`: joint weak lower semicontinuity and positivity of `dInf`.
* `measurable_dInf_momentLaws_empirical`, `measurable_kinfIndex_momentLaws`: measurability from
  lower semicontinuity.
* `momentLaws_lower_deviation`: exponential lower deviation [AJK21, Lemma 6]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Finset Learning
  Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal NNReal

namespace Incognita.P019

variable {γ D : ℝ}

/-- Restricting `momentLaws γ D` to mean `< D^{1/(1+γ)}` does not change `dInf P u` when
`u < D^{1/(1+γ)}`. -/
lemma dInf_momentLaws_mean_lt_eq (hγ : 0 < γ) (hD : 0 < D) {P : Measure ℝ}
    [IsProbabilityMeasure P] {u : ℝ} (hu : u < D ^ (1 / (1 + γ))) :
    LMLExplore.Bandits.dInf {R ∈ momentLaws γ D | R[id] < D ^ (1 / (1 + γ))} P u =
      LMLExplore.Bandits.dInf (momentLaws γ D) P u :=
  le_antisymm (LMLExplore.Bandits.le_dInf_iff.2 fun _ hQ hQu ↦
      dInf_momentLaws_mean_lt_le_klDiv hγ hD hu hQ hQu.le)
    (LMLExplore.Bandits.dInf_anti fun _ h ↦ h.1)

/-- `momentLaws γ D` is weakly closed and weakly compact in `ProbabilityMeasure ℝ`. -/
lemma isClosed_and_isCompact_momentLaws (hγ : 0 < γ) (hD : 0 < D) :
    IsClosed {Q : ProbabilityMeasure ℝ | (Q : Measure ℝ) ∈ momentLaws γ D} ∧
      IsCompact {Q : ProbabilityMeasure ℝ | (Q : Measure ℝ) ∈ momentLaws γ D} := by
  have hp : 0 < 1 + γ := by linarith
  have heq : {Q : ProbabilityMeasure ℝ | (Q : Measure ℝ) ∈ momentLaws γ D} =
      ⋂ N : ℕ, {Q : ProbabilityMeasure ℝ |
        ∫ y, min (|y| ^ (1 + γ)) N ∂(Q : Measure ℝ) ≤ D} := by
    ext Q; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    have hgi (N : ℕ) : Integrable (fun y : ℝ ↦ min (|y| ^ (1 + γ)) N) (Q : Measure ℝ) :=
      Integrable.of_bound (by fun_prop) N (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (le_min (Real.rpow_nonneg (abs_nonneg y) _) (Nat.cast_nonneg N))]
        exact min_le_right _ _)
    refine ⟨fun hQ N ↦ (integral_mono (hgi N) (integrable_moment hD hQ).1
      fun y ↦ min_le_left _ _).trans (integrable_moment hD hQ).2, fun hN ↦ ⟨inferInstance, ?_⟩⟩
    calc ∫⁻ y, ENNReal.ofReal (|y| ^ (1 + γ)) ∂(Q : Measure ℝ)
        = ∫⁻ y, ⨆ N : ℕ, ENNReal.ofReal (min (|y| ^ (1 + γ)) N) ∂(Q : Measure ℝ) := by
          congr 1; funext y
          rw [P005.ofReal_eq_iSup_min, max_eq_left (Real.rpow_nonneg (abs_nonneg y) _)]
      _ = ⨆ N : ℕ, ∫⁻ y, ENNReal.ofReal (min (|y| ^ (1 + γ)) N) ∂(Q : Measure ℝ) :=
          lintegral_iSup (fun N ↦ (by fun_prop : Continuous fun y : ℝ ↦
            min (|y| ^ (1 + γ)) N).measurable.ennreal_ofReal)
            fun _ _ hnm y ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hnm))
      _ ≤ ENNReal.ofReal D := iSup_le fun N ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hgi N) (.of_forall fun y ↦
            le_min (Real.rpow_nonneg (abs_nonneg y) _) (Nat.cast_nonneg N))]
          exact ENNReal.ofReal_le_ofReal (hN N)
  have hclosed : IsClosed {Q : ProbabilityMeasure ℝ | (Q : Measure ℝ) ∈ momentLaws γ D} := by
    rw [heq]
    refine isClosed_iInter fun N ↦ isClosed_le (P005.continuous_integral_of_dist_le (by fun_prop)
      (C := N) fun x y ↦ ?_) continuous_const
    rw [Real.dist_eq, abs_le]
    have h1 := le_min (Real.rpow_nonneg (abs_nonneg x) (1 + γ)) (Nat.cast_nonneg (α := ℝ) N)
    have h2 := le_min (Real.rpow_nonneg (abs_nonneg y) (1 + γ)) (Nat.cast_nonneg (α := ℝ) N)
    constructor <;> linarith [min_le_right (|x| ^ (1 + γ)) N, min_le_right (|y| ^ (1 + γ)) N]
  have htight : IsTightMeasureSet (momentLaws γ D) := by
    refine isTightMeasureSet_of_tendsto_measure_compl_closedBall (x := (0 : ℝ))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
          (tendsto_const_nhds (x := D).div_atTop (tendsto_rpow_atTop hp)))
        (.of_forall fun _ ↦ zero_le) ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine iSup₂_le fun Q hQ ↦ ?_
    have hmark := mul_meas_ge_le_lintegral₀ (μ := Q)
      (show Continuous fun y : ℝ ↦ |y| ^ (1 + γ) by fun_prop).measurable.ennreal_ofReal.aemeasurable
      (ENNReal.ofReal (r ^ (1 + γ)))
    have hsub : (Metric.closedBall (0 : ℝ) r)ᶜ ⊆ {y : ℝ | ENNReal.ofReal (r ^ (1 + γ)) ≤
        ENNReal.ofReal (|y| ^ (1 + γ))} := fun y hy ↦ by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hy
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.le hy.le hp.le)
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact (mul_le_mul_right (measure_mono hsub) _).trans (hmark.trans hQ.2)
  exact ⟨hclosed, hclosed.closure_eq ▸
    isCompact_closure_of_isTightMeasureSet (htight.subset fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hQ)⟩

/-- Weak convergence inside `momentLaws γ D` implies convergence of the means. -/
lemma tendsto_integral_id_of_mem_momentLaws (hγ : 0 < γ) (hD : 0 < D)
    {Qseq : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hQseq : ∀ n, (Qseq n : Measure ℝ) ∈ momentLaws γ D) (hlim : Tendsto Qseq atTop (𝓝 Q)) :
    (Q : Measure ℝ) ∈ momentLaws γ D ∧
      Tendsto (fun n ↦ (Qseq n : Measure ℝ)[id]) atTop (𝓝 (Q : Measure ℝ)[id]) := by
  have hQ := (isClosed_and_isCompact_momentLaws hγ hD).1.mem_of_tendsto hlim (.of_forall hQseq)
  refine ⟨hQ, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨t, ht0, ht⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_const_nhds (x := D).div_atTop (tendsto_rpow_atTop hγ)).eventually_lt_const
      (show 0 < ε / 3 by positivity))).exists
  have hcont : Continuous fun R : ProbabilityMeasure ℝ ↦
      ∫ y, max (-t) (min y t) ∂(R : Measure ℝ) :=
    P005.continuous_integral_of_dist_le (by fun_prop) (C := 2 * t) fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [le_max_left (-t) (min x t), le_max_left (-t) (min y t),
        max_le (show -t ≤ t by linarith) (min_le_right x t),
        max_le (show -t ≤ t by linarith) (min_le_right y t)]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ((hcont.tendsto Q).comp hlim) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := abs_integral_sub_clamp_le hγ hD (hQseq n) ht0
  have h2 := abs_integral_sub_clamp_le hγ hD hQ ht0
  have h3 : |∫ y, max (-t) (min y t) ∂(Qseq n : Measure ℝ) -
      ∫ y, max (-t) (min y t) ∂(Q : Measure ℝ)| < ε / 3 := by simpa [Real.dist_eq] using hN n hn
  rw [Real.dist_eq]
  have htri := abs_add_three
    ((Qseq n : Measure ℝ)[id] - ∫ y, max (-t) (min y t) ∂(Qseq n : Measure ℝ))
    (∫ y, max (-t) (min y t) ∂(Qseq n : Measure ℝ) - ∫ y, max (-t) (min y t) ∂(Q : Measure ℝ))
    (∫ y, max (-t) (min y t) ∂(Q : Measure ℝ) - (Q : Measure ℝ)[id])
  rw [show ((Qseq n : Measure ℝ)[id] - ∫ y, max (-t) (min y t) ∂(Qseq n : Measure ℝ)) +
        (∫ y, max (-t) (min y t) ∂(Qseq n : Measure ℝ) - ∫ y, max (-t) (min y t) ∂(Q : Measure ℝ)) +
        (∫ y, max (-t) (min y t) ∂(Q : Measure ℝ) - (Q : Measure ℝ)[id]) =
      (Qseq n : Measure ℝ)[id] - (Q : Measure ℝ)[id] by ring,
    abs_sub_comm (∫ y, max (-t) (min y t) ∂(Q : Measure ℝ))] at htri
  linarith

/-- Joint weak lower semicontinuity of `dInf (momentLaws γ D)` at `(P, μ)` with
`μ < D^{1/(1+γ)}`, and positivity when `m(P) < μ < D^{1/(1+γ)}`. -/
lemma dInf_momentLaws_lsc_and_pos (hγ : 0 < γ) (hD : 0 < D) {P : ProbabilityMeasure ℝ}
    {μ : ℝ} (hμ : μ < D ^ (1 / (1 + γ))) :
    (∀ {Pseq : ℕ → ProbabilityMeasure ℝ} {μseq : ℕ → ℝ},
      Tendsto Pseq atTop (𝓝 P) → Tendsto μseq atTop (𝓝 μ) →
        LMLExplore.Bandits.dInf (momentLaws γ D) (P : Measure ℝ) μ ≤
          liminf (fun n ↦ LMLExplore.Bandits.dInf (momentLaws γ D) (Pseq n : Measure ℝ) (μseq n))
            atTop) ∧
    ((P : Measure ℝ)[id] < μ → 0 < LMLExplore.Bandits.dInf (momentLaws γ D) (P : Measure ℝ) μ) := by
  have hK := (isClosed_and_isCompact_momentLaws hγ hD).2
  have hattain {Pseq : ℕ → ProbabilityMeasure ℝ} {μseq : ℕ → ℝ} {bseq : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
      (hPseq : Tendsto Pseq atTop (𝓝 P)) (hμseq : Tendsto μseq atTop (𝓝 μ))
      (hb : Tendsto bseq atTop (𝓝 b))
      (hlt : ∀ n, LMLExplore.Bandits.dInf (momentLaws γ D) (Pseq n : Measure ℝ) (μseq n) < bseq n) :
      ∃ Q : ProbabilityMeasure ℝ, (Q : Measure ℝ) ∈ momentLaws γ D ∧ μ ≤ (Q : Measure ℝ)[id] ∧
        klDiv (P : Measure ℝ) (Q : Measure ℝ) ≤ b := by
    have hex (n : ℕ) : ∃ Q : ProbabilityMeasure ℝ, (Q : Measure ℝ) ∈ momentLaws γ D ∧
        μseq n < (Q : Measure ℝ)[id] ∧ klDiv (Pseq n : Measure ℝ) (Q : Measure ℝ) < bseq n := by
      by_contra! hall
      exact (hlt n).not_ge (LMLExplore.Bandits.le_dInf_iff.2 fun Q hQ hQm ↦ hall ⟨Q, hQ.1⟩ hQ hQm)
    choose Qseq hQmem hQm hQkl using hex
    obtain ⟨Q, -, φ, hφ, hQlim⟩ := hK.tendsto_subseq hQmem
    obtain ⟨hQ, hmean⟩ := tendsto_integral_id_of_mem_momentLaws hγ hD (fun n ↦ hQmem (φ n)) hQlim
    refine ⟨Q, hQ, le_of_tendsto_of_tendsto' (hμseq.comp hφ.tendsto_atTop) hmean
      fun n ↦ (hQm (φ n)).le, ?_⟩
    by_contra! hgt
    obtain ⟨c, hc1, hc2⟩ := exists_between hgt
    have hpair := (hPseq.comp hφ.tendsto_atTop).prodMk_nhds hQlim
    obtain ⟨n, hn1, hn2⟩ := ((hpair.eventually
      (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (P, Q) c hc2)).and
        ((hb.comp hφ.tendsto_atTop).eventually_lt_const hc1)).exists
    exact (hn1.trans (hQkl (φ n))).not_gt hn2
  refine ⟨fun {Pseq μseq} hPseq hμseq ↦ ?_, fun hPm ↦ pos_iff_ne_zero.2 fun h0 ↦ ?_⟩
  · by_contra! hlt
    obtain ⟨b, hb1, hb2⟩ := exists_between hlt
    obtain ⟨ψ, hψ, hψb⟩ :=
      extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hb1)
    obtain ⟨Q, hQ, hμQ, hkl⟩ := hattain (hPseq.comp hψ.tendsto_atTop) (hμseq.comp hψ.tendsto_atTop)
      tendsto_const_nhds hψb
    exact hb2.not_ge (((LMLExplore.Bandits.dInf_anti (M := {R ∈ momentLaws γ D |
        R[id] < D ^ (1 / (1 + γ))}) (fun _ h ↦ h.1)).trans
      (dInf_momentLaws_mean_lt_le_klDiv hγ hD hμ hQ hμQ)).trans hkl)
  · obtain ⟨Q, -, hμQ, hkl⟩ := hattain (Pseq := fun _ ↦ P) (μseq := fun _ ↦ μ)
      (bseq := fun n ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) tendsto_const_nhds tendsto_const_nhds
      (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      fun n ↦ h0.symm ▸ ENNReal.ofReal_pos.2 (by positivity)
    rw [nonpos_iff_eq_zero, klDiv_eq_zero_iff] at hkl
    linarith [congrArg (fun ν : Measure ℝ ↦ ν[id]) hkl]

/-- `z ↦ 𝒦(P̂_z, μ)` is Borel measurable on `ℝⁿ` for `n ≥ 1` and every `μ ∈ ℝ`. -/
lemma measurable_dInf_momentLaws_empirical (hγ : 0 < γ) (hD : 0 < D) {n : ℕ} (hn : 1 ≤ n)
    (μ : ℝ) :
    Measurable fun z : Fin n → ℝ ↦ LMLExplore.Bandits.dInf (momentLaws γ D)
      ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i)) μ := by
  by_cases hμ : μ < D ^ (1 / (1 + γ))
  · let emp : (Fin n → ℝ) → ProbabilityMeasure ℝ := fun z ↦
      ⟨(n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i), P005.isProbabilityMeasure_empirical hn z⟩
    have hcont : Continuous emp := continuous_iff_continuousAt.2 fun z ↦
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ by
        have heq (y : Fin n → ℝ) : ∫ x, f x ∂(emp y : Measure ℝ) = (n : ℝ)⁻¹ * ∑ i, f (y i) := by
          simp only [emp, ProbabilityMeasure.coe_mk]
          rw [integral_smul_measure,
            integral_finsetSum_measure fun i _ ↦ integrable_dirac (by simp)]
          simp [ENNReal.toReal_inv, smul_eq_mul]
        simpa only [heq] using (show Continuous fun y : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, f (y i) from
          continuous_const.mul (continuous_finsetSum _ fun i _ ↦
            f.continuous.comp (continuous_apply i))).continuousAt.tendsto
    refine LowerSemicontinuous.measurable fun z b hb ↦ Filter.eventually_iff_seq_eventually.2
      fun seq hseq ↦ Filter.eventually_lt_of_lt_liminf (hb.trans_le
        ((dInf_momentLaws_lsc_and_pos (P := emp z) hγ hD hμ).1
          ((hcont.tendsto z).comp hseq) tendsto_const_nhds))
  · have htop (z : Fin n → ℝ) : LMLExplore.Bandits.dInf (momentLaws γ D)
        ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i)) μ = ⊤ :=
      top_le_iff.1 (LMLExplore.Bandits.le_dInf_iff.2 fun Q hQ hQm ↦ by
        have h1 : Q[id] ≤ D ^ (1 / (1 + γ)) :=
          (integral_mono ((isLawClass_momentLaws hγ hD).integrable Q hQ)
            ((isLawClass_momentLaws hγ hD).integrable Q hQ).abs fun y ↦ le_abs_self y).trans
            ((P007.momentLaws_basic hγ hD).1 Q hQ).2.2
        linarith)
    simp_rw [htop]; exact measurable_const

/-- The index `kinfIndex (momentLaws γ D) g` is a measurable function of the history. -/
lemma measurable_kinfIndex_momentLaws {α : Type*} [DecidableEq α] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hγ : 0 < γ) (hD : 0 < D) (g : ℕ → ℕ → ℝ) (n : ℕ) :
    Measurable (kinfIndex (α := α) (momentLaws γ D) g n) := by
  classical
  have hhist (a : α) (μ : ℝ) : Measurable fun h : Hist Unit α ℝ n ↦
      LMLExplore.Bandits.dInf (momentLaws γ D) (LMLExplore.empiricalLaw Finset.univ
        (fun s ↦ (h s).action) (fun s ↦ (h s).feedback) a) μ := by
    have hG : Measurable fun p : (Fin n → ℝ) × (Fin n → Bool) ↦
        LMLExplore.Bandits.dInf (momentLaws γ D)
          (LMLExplore.empiricalLaw Finset.univ p.2 p.1 true) μ :=
      measurable_from_prod_countable_left fun v ↦ by
        by_cases h : ((Finset.univ : Finset (Fin n)).filter fun i ↦ v i = true).card = 0
        · simp_rw [LMLExplore.empiricalLaw_of_card_eq_zero h]; exact measurable_const
        · set A := ((Finset.univ : Finset (Fin n)).filter fun i ↦ v i = true)
          set e := A.equivFin.symm
          have heq : (fun y : Fin n → ℝ ↦ LMLExplore.Bandits.dInf (momentLaws γ D)
              (LMLExplore.empiricalLaw Finset.univ v y true) μ) =
              (fun z : Fin A.card → ℝ ↦ LMLExplore.Bandits.dInf (momentLaws γ D)
                ((A.card : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (z j)) μ) ∘ (fun y j ↦ y (e j)) := by
            funext y; simp only [Function.comp_apply]
            rw [LMLExplore.empiricalLaw_eq_smul_sum h,
              (Finset.sum_coe_sort A fun i ↦ Measure.dirac (y i)).symm.trans
                (e.sum_comp fun i : A ↦ Measure.dirac (y i)).symm]
          exact heq ▸ (measurable_dInf_momentLaws_empirical hγ hD (Nat.one_le_iff_ne_zero.2 h)
            μ).comp (by fun_prop)
    simp_rw [P005.empiricalLaw_eq_decide Finset.univ _ _ a]
    refine hG.comp (f := fun h : Hist Unit α ℝ n ↦
      ((fun s ↦ (h s).feedback), (fun s ↦ decide ((h s).action = a)))) ?_
    exact Measurable.prod (Measurable.of_eval fun s ↦ measurable_snd.snd.comp
      (measurable_pi_apply s)) (Measurable.of_eval fun s ↦
        (measurable_of_countable fun c : α ↦ decide (c = a)).comp
          (measurable_snd.fst.comp (measurable_pi_apply s)))
  refine Measurable.of_eval fun a ↦ ?_
  set N : Hist Unit α ℝ n → ℕ := fun h ↦ pullCount' n h a
  set S : Hist Unit α ℝ n → Set ℝ := fun h ↦ {μ : ℝ | (N h : ℝ≥0∞) *
    LMLExplore.Bandits.dInf (momentLaws γ D) (LMLExplore.empiricalLaw Finset.univ
      (fun s ↦ (h s).action) (fun s ↦ (h s).feedback) a) μ ≤ ENNReal.ofReal (g n (N h))}
  have heq : (fun h ↦ kinfIndex (momentLaws γ D) g n h a) = fun h ↦ if N h = 0 then ⊤ else
      ⨆ q : ℚ, if (q : ℝ) ∈ S h then ((q : ℝ) : EReal) else ⊥ := by
    funext h; unfold kinfIndex; split_ifs with h0
    · rfl
    · refine le_antisymm (sSup_le ?_) (iSup_le fun q ↦ by
        split_ifs with hq
        · exact le_sSup ⟨q, hq, rfl⟩
        · exact bot_le)
      rintro _ ⟨μ, hμ, rfl⟩; by_contra hlt
      obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 (not_le.1 hlt)
      have hqS : (q : ℝ) ∈ S h :=
        le_trans (mul_le_mul_right (dInf_mono _ _ (EReal.coe_lt_coe_iff.1 hq2).le) _) hμ
      have hle := le_iSup (fun q : ℚ ↦ if (q : ℝ) ∈ S h then ((q : ℝ) : EReal) else ⊥) q
      simp only [hqS, ite_true] at hle; exact absurd hle (not_le.2 hq1)
  rw [heq]; have hNm : Measurable N := measurable_pullCount' n a
  exact Measurable.ite (hNm (measurableSet_singleton 0)) measurable_const
    (Measurable.iSup fun q ↦ Measurable.ite (measurableSet_le
      (((measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ≥0∞))).comp hNm).mul (hhist a q))
      ((measurable_from_nat (f := fun k : ℕ ↦ ENNReal.ofReal (g n k))).comp hNm))
      measurable_const measurable_const)

/-- **Lower deviation for heavy tails** [AJK21, Lemma 6]: for `P ∈ momentLaws γ D`,
`m(P) < μ < D^{1/(1+γ)}` and `ε > 0`, there are `δ > 0`, `J : ℕ` and `η > 0` such that
`P₀(𝒦(P̂_n, μ - δ) + ε ≤ 𝒦(P, μ)) ≤ 2 J e^{-2 n η²}`. -/
lemma momentLaws_lower_deviation (hγ : 0 < γ) (hD : 0 < D) {P : Measure ℝ}
    (hP : P ∈ momentLaws γ D) {μ ε : ℝ} (hPm : P[id] < μ) (hμ : μ < D ^ (1 / (1 + γ)))
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P0 : Measure Ω} [IsProbabilityMeasure P0]
        {X : ℕ → Ω → ℝ}, (∀ n, HasLaw (X n) P P0) → iIndepFun X P0 → ∀ n : ℕ, 1 ≤ n →
          P0 {ω | LMLExplore.Bandits.dInf (momentLaws γ D)
              ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (X l ω)) (μ - δ) + ENNReal.ofReal ε ≤
            LMLExplore.Bandits.dInf (momentLaws γ D) P μ} ≤
          ENNReal.ofReal (2 * J * Real.exp (-(2 * n * η ^ 2))) := by
  classical
  have := hP.1
  set K := LMLExplore.Bandits.dInf (momentLaws γ D) P μ
  by_cases hKε : K < ENNReal.ofReal ε
  · exact ⟨1, one_pos, 0, 1, one_pos, fun {Ω} _ {P0} _ {X} _ _ n _ ↦
      (measure_mono (t := (∅ : Set Ω)) fun ω hω ↦
        ((le_add_self.trans hω).not_gt hKε).elim).trans (by simp)⟩
  rw [not_lt] at hKε
  have hKtop : K ≠ ⊤ := ((LMLExplore.Bandits.dInf_anti (M := {P ∈ momentLaws γ D |
      P[id] < D ^ (1 / (1 + γ))}) (fun _ h ↦ h.1)).trans_lt (dInf_mean_lt_lt
        (isLawClass_momentLaws hγ hD) convex_momentLaws (dirac_mem_momentLaws hγ hD)
        hP hPm hμ (lt_add_one _))).ne_top
  have hbK : K - ENNReal.ofReal ε < K := ENNReal.sub_lt_self hKtop
    ((ENNReal.ofReal_pos.2 hε).trans_le hKε).ne' (ENNReal.ofReal_pos.2 hε).ne'
  let Pprob : ProbabilityMeasure ℝ := ⟨P, inferInstance⟩
  have hnhds : {x : ProbabilityMeasure ℝ × ℝ |
      K - ENNReal.ofReal ε < LMLExplore.Bandits.dInf (momentLaws γ D) (x.1 : Measure ℝ) x.2} ∈
      𝓝 (Pprob, μ) := Filter.eventually_iff_seq_eventually.2 fun x hx ↦
    Filter.eventually_lt_of_lt_liminf (hbK.trans_le ((dInf_momentLaws_lsc_and_pos hγ hD hμ).1
      ((continuous_fst.tendsto _).comp hx) ((continuous_snd.tendsto _).comp hx)))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hnhds
  obtain ⟨δ', hδ', hδV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨s, hs1, η, hη, hsU⟩ := Incognita.ProbabilityMeasure.exists_finset_of_mem_nhds hU
  refine ⟨δ' / 2, half_pos hδ', s.card, η, hη, fun {Ω} _ {P0} _ {X} hX hind n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsub : {ω | LMLExplore.Bandits.dInf (momentLaws γ D)
      ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (X l ω)) (μ - δ' / 2) +
        ENNReal.ofReal ε ≤ K} ⊆
      ⋃ f ∈ s, {ω | n * η ≤ |∑ i ∈ range n, ((f (X i ω) : ℝ) - ∫ x, (f x : ℝ) ∂P)|} := by
    intro ω hω; by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have := P005.isProbabilityMeasure_empirical hn fun i : Fin n ↦ X i ω
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ Measure.dirac (X l ω)) n] at this
    have hQ := hsU ⟨(n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (X l ω), inferInstance⟩
      fun f hf ↦ by
        have h := hcon f hf
        rw [ProbabilityMeasure.coe_mk, Incognita.P000.integral_empirical, ProbabilityMeasure.coe_mk]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
        calc |(n : ℝ)⁻¹ * ∑ i ∈ range n, (f (X i ω) : ℝ) - ∫ x, (f x : ℝ) ∂P|
            = (n : ℝ)⁻¹ * |∑ i ∈ range n, (f (X i ω) : ℝ) - n * ∫ x, (f x : ℝ) ∂P| := by
              rw [← abs_of_pos (inv_pos.2 hn0), ← abs_mul, abs_of_pos (inv_pos.2 hn0), mul_sub,
                ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
          _ < (n : ℝ)⁻¹ * (n * η) := mul_lt_mul_of_pos_left h (inv_pos.2 hn0)
          _ = η := by field_simp
    have hmem : μ - δ' / 2 ∈ V := hδV (by
      rw [Metric.mem_ball, Real.dist_eq, show μ - δ' / 2 - μ = -(δ' / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ')]; exact half_lt_self hδ')
    have hKlt : K < LMLExplore.Bandits.dInf (momentLaws γ D)
        ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (X l ω)) (μ - δ' / 2) + ENNReal.ofReal ε :=
      (tsub_add_cancel_of_le hKε).symm ▸
        ENNReal.add_lt_add_right ENNReal.ofReal_ne_top (hUV (Set.mk_mem_prod hQ hmem))
    exact hKlt.not_ge hω
  calc _ ≤ P0 (⋃ f ∈ s,
        {ω | n * η ≤ |∑ i ∈ range n, ((f (X i ω) : ℝ) - ∫ x, (f x : ℝ) ∂P)|}) := measure_mono hsub
    _ ≤ ∑ f ∈ s, P0 {ω | n * η ≤ |∑ i ∈ range n, ((f (X i ω) : ℝ) - ∫ x, (f x : ℝ) ∂P)|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _f ∈ s, ENNReal.ofReal (2 * Real.exp (-(2 * η ^ 2)) ^ n) := Finset.sum_le_sum fun f hf ↦
        Incognita.measure_mul_le_abs_sum_range_sub_le (Z := fun i ω ↦ (f (X i ω) : ℝ))
          (hind.comp (fun _ x ↦ (f x : ℝ)) fun _ ↦ f.continuous.measurable.coe_nnreal_real)
          (fun i ↦ f.continuous.measurable.coe_nnreal_real.comp_aemeasurable (hX i).aemeasurable)
          (fun i ↦ ae_of_all _ fun ω ↦ ⟨NNReal.coe_nonneg _, by exact_mod_cast hs1 f hf _⟩)
          (fun i ↦ (hX i).integral_comp
            f.continuous.measurable.coe_nnreal_real.aestronglyMeasurable) hn hη.le
    _ = ENNReal.ofReal (2 * s.card * Real.exp (-(2 * n * η ^ 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← Real.exp_natCast_mul]
        congr 1; ring_nf

end Incognita.P019
