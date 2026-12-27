/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.P012.LastBatch

/-! # P015: the change of measure for a path of means

The tools of the lower bounds of [INC-P015, Appendix `sec:pf-lower`].

* Regularity of the family (the parts of [INC-P015, Lemma `lem:family`] that the proofs use): on the
  compact interval `J` of means the natural parameter is Lipschitz (`exists_natParam_regularity`),
  and so is the divergence in its second argument (`expFamilyDiv_sub_le`).
* The change of measure [INC-P015, Lemma `lem:llr`], in one inequality. Let `P` and `P'` be the laws
  of a run when the arm `a` has the means `r n`, respectively `m n`, at the round `n`. If an event
  `E`, seen by the learner before the round `M`, implies that the path costs at most `G`, then
  `P(E) ≤ e^{-s z} + e^{G + z} P'(E)` (`exists_measureReal_le_exp_add`). Its first half is
  `P(E, log-likelihood ratio ≤ y) ≤ e^y P'(E)` (`measureReal_inter_sum_le_le_exp_mul`).

The paper bounds the log-likelihood ratio by Chebyshev's inequality for a martingale stopped after
`n` pulls. Only its upper tail is used, so the Lean proof takes Chernoff's inequality along the run
(`Incognita.P000.lintegral_prod_map_hist_le_one`), which needs no stopping.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits
open Incognita.BatchedBandits Incognita.P012

open scoped ENNReal

namespace Incognita.P015

/-! ### Regularity of the family -/

section Family

variable {ρ : Measure ℝ} {j₀ j₁ : ℝ}

/-- The divergence in its second argument: `kl(r, m) - kl(r, m') ≤ (m - r) (θ(m) - θ(m'))`, by
convexity of the log-partition function. -/
lemma expFamilyDiv_sub_le {r m m' : ℝ} (hm : m ∈ ρ.expFamilyMeans id)
    (hm' : m' ∈ ρ.expFamilyMeans id) :
    ρ.expFamilyDiv id r m - ρ.expFamilyDiv id r m' ≤
      (m - r) * (ρ.natParam id m - ρ.natParam id m') := by
  have h := Measure.cgf_natParam_add_mul_sub_le_cgf hm
    (interior_subset (Measure.natParam_mem_interior_integrableExpSet hm'))
  rw [Measure.expFamilyDiv_sub_expFamilyDiv]
  linarith

/-- A measure whose family has two distinct means is not a point mass. -/
lemma not_ae_eq_const_of_Icc_subset (hj : j₀ < j₁)
    (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id) (c : ℝ) : ¬ id =ᵐ[ρ] fun _ ↦ c :=
  Measure.not_ae_eq_const_of_mem_expFamilyMeans (hJ (Set.left_mem_Icc.2 hj.le))
    (hJ (Set.right_mem_Icc.2 hj.le)) hj.ne c

lemma neZero_of_Icc_subset (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id) : NeZero ρ :=
  ⟨fun h ↦ not_ae_eq_const_of_Icc_subset hj hJ 0 (by simp [h, Filter.EventuallyEq])⟩

/-- **Regularity of the family on `J`** [INC-P015, Lemma `lem:family`, in part]: the natural
parameter is Lipschitz on `J`, and the log-partition function is, near the natural parameters of the
means in `J`, below its tangent plus a quadratic term. -/
lemma exists_natParam_regularity (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id) :
    ∃ C ≥ (1 : ℝ), ∃ δ > (0 : ℝ),
      (∀ m ∈ Set.Icc j₀ j₁, ∀ m' ∈ Set.Icc j₀ j₁,
        |ρ.natParam id m - ρ.natParam id m'| ≤ C * |m - m'|) ∧
      ∀ m ∈ Set.Icc j₀ j₁, ∀ h : ℝ, |h| ≤ δ →
        ρ.natParam id m + h ∈ integrableExpSet id ρ ∧
        cgf id ρ (ρ.natParam id m + h) ≤ cgf id ρ (ρ.natParam id m) + m * h + C * h ^ 2 := by
  have hT := not_ae_eq_const_of_Icc_subset hj hJ
  have h0 := hJ (Set.left_mem_Icc.2 hj.le)
  have h1 := hJ (Set.right_mem_Icc.2 hj.le)
  set I := interior (integrableExpSet id ρ) with hI
  -- the natural parameter is Lipschitz on `J`
  have hψ2 : ContinuousOn (iteratedDeriv 2 (cgf id ρ)) I := by
    rw [iteratedDeriv_eq_iterate]
    exact (analyticOnNhd_cgf.iterated_deriv 2).continuousOn
  have hθI : ∀ m ∈ Set.Icc j₀ j₁, ρ.natParam id m ∈ I := fun m hm ↦
    Measure.natParam_mem_interior_integrableExpSet (hJ hm)
  have hcont : ContinuousOn (fun m ↦ (iteratedDeriv 2 (cgf id ρ) (ρ.natParam id m))⁻¹)
      (Set.Icc j₀ j₁) :=
    (hψ2.comp ((Measure.continuousOn_natParam hT).mono hJ) hθI).inv₀ fun m hm ↦
      (iteratedDeriv_two_cgf_pos hT (hθI m hm)).ne'
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hlip : ∀ m ∈ Set.Icc j₀ j₁, ∀ m' ∈ Set.Icc j₀ j₁,
      |ρ.natParam id m - ρ.natParam id m'| ≤ C₁ * |m - m'| := fun m hm m' hm' ↦
    (convex_Icc j₀ j₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (Measure.hasDerivAt_natParam hT (hJ hx)).hasDerivWithinAt) hC₁ hm' hm
  -- a compact interval of natural parameters around those of `J`
  obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.isOpen_iff.1 isOpen_interior _ (hθI j₀ (Set.left_mem_Icc.2 hj.le))
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 isOpen_interior _
    (hθI j₁ (Set.right_mem_Icc.2 hj.le))
  set δ := min ε₀ ε₁ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ₀ : δ < ε₀ := (half_lt_self (lt_min hε₀ hε₁)).trans_le (min_le_left _ _)
  have hδ₁ : δ < ε₁ := (half_lt_self (lt_min hε₀ hε₁)).trans_le (min_le_right _ _)
  set S := Set.Icc (ρ.natParam id j₀ - δ) (ρ.natParam id j₁ + δ) with hS
  have hSI : S ⊆ I := by
    refine convex_integrableExpSet.interior.ordConnected.out (hb₀ ?_) (hb₁ ?_)
    · simp [abs_of_pos hδ0, hδ₀]
    · simp [abs_of_pos hδ0, hδ₁]
  have hmon := Measure.monotoneOn_natParam (ρ := ρ) (T := id)
  have hne : ρ.natParam id j₀ - δ < ρ.natParam id j₁ + δ := by
    linarith [hmon h0 h1 hj.le]
  obtain ⟨C₂, hC₂⟩ := ContDiffOn.exists_lipschitzOnWith (n := 1)
    (((analyticOnNhd_cgf (X := id) (μ := ρ)).deriv.mono hSI).contDiffOn
      (uniqueDiffOn_Icc hne)) one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨max 1 (max C₁ C₂), le_max_left _ _, δ, hδ0, fun m hm m' hm' ↦
    (hlip m hm m' hm').trans ?_, fun m hm h hh ↦ ?_⟩
  · gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hm₀ := hmon h0 (hJ hm) hm.1
  have hm₁ := hmon (hJ hm) h1 hm.2
  obtain ⟨hh1, hh2⟩ := abs_le.1 hh
  have hyS : ρ.natParam id m + h ∈ S := ⟨by linarith, by linarith⟩
  have hxS : ρ.natParam id m ∈ S := ⟨by linarith, by linarith⟩
  refine ⟨interior_subset (hSI hyS), ?_⟩
  have hconv := Measure.cgf_add_deriv_cgf_mul_sub_le_cgf (hSI hyS) (interior_subset (hSI hxS))
  have hd := hC₂.dist_le_mul _ hyS _ hxS
  rw [Measure.deriv_cgf_natParam (hJ hm), Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at hd
  have h3 : (deriv (cgf id ρ) (ρ.natParam id m + h) - m) * h ≤ C₂ * h ^ 2 := by
    calc _ ≤ |deriv (cgf id ρ) (ρ.natParam id m + h) - m| * |h| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ C₂ * |h| * |h| := by gcongr
      _ = C₂ * h ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]
  have h4 : (C₂ : ℝ) * h ^ 2 ≤ max 1 (max C₁ C₂) * h ^ 2 := by
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)
  linarith

end Family

/-! ### The change of measure along a run -/

section Run

variable {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The event that a sum over the first `R` rounds is at most `y` is seen by a learner that has the
rewards of the rounds `< R`. -/
lemma measurableSet_sum_le {R M : ℕ} {L : ℕ → α → ℝ → ℝ} (hL : ∀ n c, Measurable (L n c)) (y : ℝ) :
    MeasurableSet[MeasurableSpace.comap
      (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback R M) inferInstance]
      {ω | ∑ n ∈ Finset.range R, L n (IT.action n ω) (IT.feedback n ω) ≤ y} := by
  refine measurableSet_le (Finset.measurable_fun_sum _ fun u hu ↦ ?_) measurable_const
  have hLu : Measurable fun p : α × ℝ ↦ L u p.1 p.2 := measurable_from_prod_countable_right (hL u)
  have h : Measurable fun o : (Fin R → α × ℝ) × (Fin (M - R) → α) ↦
      L u (o.1 ⟨u, Finset.mem_range.1 hu⟩).1 (o.1 ⟨u, Finset.mem_range.1 hu⟩).2 :=
    hLu.comp ((measurable_pi_apply _).comp measurable_fst)
  exact h.comp (comap_measurable (batchObs IT.action IT.feedback R M))

/-- **The change of measure where the log-likelihood ratio is bounded** [INC-P015, Lemma
`lem:llr`(ii)]. Let `P` and `P'` be the laws of the run with the reward laws `ν n`, respectively
`ν' n`, at the round `n`, for a learner that sees before the round `M` only the rewards of the
rounds `< R`, and let `L n c` be a log-density of `ν n c` with respect to `ν' n c`. For an event
`E` of the observations, `P(E, ∑_{n < R} L_n ≤ y) ≤ e^y P'(E)`. -/
lemma measureReal_inter_sum_le_le_exp_mul (alg : Algorithm Unit α ℝ) {ν ν' : ℕ → Kernel α ℝ}
    [∀ n, IsMarkovKernel (ν n)] [∀ n, IsMarkovKernel (ν' n)] {R M : ℕ} (hRM : R ≤ M)
    (halg : ∀ n < M, SeesRewardsUpTo alg n R) {L : ℕ → α → ℝ → ℝ} (hL : ∀ n c, Measurable (L n c))
    (hdens : ∀ n < R, ∀ c,
      (ν n c).withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-L n c y))) ≤ ν' n c)
    {E : Set (ℕ → Round Unit α ℝ)}
    (hE : MeasurableSet[MeasurableSpace.comap (batchObs IT.action IT.feedback R M) inferInstance] E)
    (y : ℝ) :
    (trajMeasure alg (Environment.banditSeq ν)).real
        (E ∩ {ω | ∑ n ∈ Finset.range R, L n (IT.action n ω) (IT.feedback n ω) ≤ y}) ≤
      Real.exp y * (trajMeasure alg (Environment.banditSeq ν')).real E := by
  set P := trajMeasure alg (Environment.banditSeq ν)
  have hO : Measurable (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback R M) := by
    unfold batchObs
    fun_prop
  have hLm : ∀ n, Measurable fun p : α × ℝ ↦ L n p.1 p.2 := fun n ↦
    measurable_from_prod_countable_right (hL n)
  set T := {ω : ℕ → Round Unit α ℝ |
    ∑ n ∈ Finset.range R, L n (IT.action n ω) (IT.feedback n ω) ≤ y}
  have hTm : MeasurableSet[MeasurableSpace.comap
      (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback R M) inferInstance] T :=
    measurableSet_sum_le hL y
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (measureReal_mono (Set.inter_subset_left (t := T))) (Real.exp_pos y).le)
  let e : Environment Unit α ℝ := Environment.banditSeq fun n ↦ if n < R then ν' n else ν n
  let w : ℕ → α → ℝ → ℝ≥0∞ := fun n c y ↦
    if n < R then ENNReal.ofReal (Real.exp (-L n c y)) else 1
  have hw : ∀ n, Measurable fun p : α × ℝ ↦ w n p.1 p.2 := fun n ↦ by
    by_cases h : n < R
    · simp only [w, h, ↓reduceIte]
      exact (hLm n).neg.exp.ennreal_ofReal
    · simpa only [w, h, ↓reduceIte] using measurable_const
  have hfb : ∀ n z, ((Environment.banditSeq ν).feedback n z).withDensity (w n z.2) ≤
      e.feedback n z := fun n z ↦ by
    by_cases h : n < R
    · simpa only [e, w, h, feedback_banditSeq, Kernel.prodMkLeft_apply, ↓reduceIte] using
        hdens n h z.2
    · simp only [e, w, h, feedback_banditSeq, Kernel.prodMkLeft_apply, ↓reduceIte]
      exact withDensity_one.le
  obtain ⟨B, hB, hBE⟩ := hE.inter hTm
  have hlaw := map_batchObs_eq alg (env := Environment.banditSeq ν') (env' := e) hRM
    (fun n hn ↦ by simp [e, hn]) halg
  set B' : Set (Hist Unit α ℝ M) := (fun h ↦
    ((fun i : Fin R ↦ ((h (i.castLE hRM)).action, (h (i.castLE hRM)).feedback),
      fun j : Fin (M - R) ↦ (h ⟨R + j, by omega⟩).action) :
        (Fin R → α × ℝ) × (Fin (M - R) → α))) ⁻¹' B
  have hB' : MeasurableSet B' := measurableSet_preimage (by fun_prop) hB
  have hpre : batchObs IT.action IT.feedback R M ⁻¹' B = IT.hist M ⁻¹' B' := rfl
  have hwm : Measurable fun h : Hist Unit α ℝ M ↦
      ∏ i : Fin M, w i (h i).action (h i).feedback :=
    Finset.measurable_prod _ fun i _ ↦
      (hw i).comp (LMLExplore.measurable_round_action_feedback i)
  have hprod : ∀ ω : ℕ → Round Unit α ℝ,
      ∏ i : Fin M, w i (IT.hist M ω i).action (IT.hist M ω i).feedback =
        ENNReal.ofReal (Real.exp
          (-∑ n ∈ Finset.range R, L n (IT.action n ω) (IT.feedback n ω))) := fun ω ↦ by
    change ∏ i : Fin M, w i (IT.action i ω) (IT.feedback i ω) = _
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ w i (IT.action i ω) (IT.feedback i ω)) M,
      ← Finset.prod_range_mul_prod_Ico _ hRM, Finset.prod_eq_one (s := Finset.Ico R M), mul_one,
      ← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
        (Real.exp_pos _).le]
    · exact Finset.prod_congr rfl fun u hu ↦ by simp [w, Finset.mem_range.1 hu]
    · exact fun u hu ↦ by simp [w, (Finset.mem_Ico.1 hu).1.not_gt]
  have hle : ENNReal.ofReal (Real.exp (-y)) * P (E ∩ T) ≤
      trajMeasure alg (Environment.banditSeq ν') (E ∩ T) := by
    have h := P000.withDensity_map_hist_le_of_withDensity alg hw hfb M B'
    rw [withDensity_apply _ hB', setLIntegral_map hB' hwm (IT.measurable_hist M),
      Measure.map_apply (IT.measurable_hist M) hB', ← hpre, ← Measure.map_apply hO hB, ← hlaw,
      Measure.map_apply hO hB, hBE] at h
    refine le_trans ?_ h
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (hO.comap_le _ (hE.inter hTm)) fun ω hω ↦ ?_
    rw [hprod]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hω.2))
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)] at h2

/-- **The change of measure along a run** [INC-P015, Lemma `lem:llr`]. Let `P` and `P'` be the laws
of the run with the reward laws `ν n`, respectively `ν' n`, at the round `n`, for a learner that
sees before the round `M` only the rewards of the rounds `< R`. Let `L n c` be a log-density of
`ν n c` with respect to `ν' n c` whose exponential moment of order `s` is at most `e^{s v}`. If the
sum of the `v n (A_n)`, `n < R`, is at most `G` on the event `E` of the observations, then
`P(E) ≤ e^{-s z} + e^{G + z} P'(E)`. -/
lemma measureReal_le_exp_add_exp_mul (alg : Algorithm Unit α ℝ) {ν ν' : ℕ → Kernel α ℝ}
    [∀ n, IsMarkovKernel (ν n)] [∀ n, IsMarkovKernel (ν' n)] {R M : ℕ} (hRM : R ≤ M)
    (halg : ∀ n < M, SeesRewardsUpTo alg n R) {L : ℕ → α → ℝ → ℝ} (hL : ∀ n c, Measurable (L n c))
    {v : ℕ → α → ℝ} {s : ℝ} (hs : 0 < s)
    (hdens : ∀ n < R, ∀ c,
      (ν n c).withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-L n c y))) ≤ ν' n c)
    (hmgf : ∀ n < R, ∀ c, ∫⁻ y, ENNReal.ofReal (Real.exp (s * (L n c y - v n c))) ∂(ν n c) ≤ 1)
    {E : Set (ℕ → Round Unit α ℝ)}
    (hE : MeasurableSet[MeasurableSpace.comap (batchObs IT.action IT.feedback R M) inferInstance] E)
    {G : ℝ} (hG : ∀ ω ∈ E, ∑ n ∈ Finset.range R, v n (IT.action n ω) ≤ G) (z : ℝ) :
    (trajMeasure alg (Environment.banditSeq ν)).real E ≤ Real.exp (-(s * z)) +
      Real.exp (G + z) * (trajMeasure alg (Environment.banditSeq ν')).real E := by
  set P := trajMeasure alg (Environment.banditSeq ν)
  have hO : Measurable (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback R M) := by
    unfold batchObs
    fun_prop
  -- the event where the log-likelihood ratio is at most `G + z`
  set T := {ω : ℕ → Round Unit α ℝ |
    ∑ n ∈ Finset.range R, L n (IT.action n ω) (IT.feedback n ω) ≤ G + z}
  have hTm : MeasurableSet[MeasurableSpace.comap
      (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback R M) inferInstance] T :=
    measurableSet_sum_le hL _
  -- the change of measure on `E ∩ T`
  have h1 : P.real (E ∩ T) ≤
      Real.exp (G + z) * (trajMeasure alg (Environment.banditSeq ν')).real E :=
    measureReal_inter_sum_le_le_exp_mul alg hRM halg hL hdens hE (G + z)
  -- Chernoff's inequality on `E \ T`
  have h2 : P.real (E \ T) ≤ Real.exp (-(s * z)) := by
    let w : ℕ → α → ℝ → ℝ≥0∞ := fun n c y ↦
      if n < R then ENNReal.ofReal (Real.exp (s * (L n c y - v n c))) else 1
    have hw : ∀ n, Measurable fun p : α × ℝ ↦ w n p.1 p.2 := fun n ↦
      measurable_from_prod_countable_right fun c ↦ by
        by_cases h : n < R
        · simpa only [w, h, ↓reduceIte] using
            (((hL n c).sub_const (v n c)).const_mul s).exp.ennreal_ofReal
        · simpa only [w, h, ↓reduceIte] using measurable_const
    have hint : ∀ n z, ∫⁻ y, w n z.2 y ∂((Environment.banditSeq ν).feedback n z) ≤ 1 :=
      fun n z ↦ by
        by_cases h : n < R
        · simpa only [w, h, feedback_banditSeq, Kernel.prodMkLeft_apply, ↓reduceIte] using
            hmgf n h z.2
        · simp [w, h]
    have hwm : Measurable fun h : Hist Unit α ℝ R ↦
        ∏ i : Fin R, w i (h i).action (h i).feedback :=
      Finset.measurable_prod _ fun i _ ↦
        (hw i).comp (LMLExplore.measurable_round_action_feedback i)
    have h := P000.lintegral_prod_map_hist_le_one alg (Environment.banditSeq ν) hw hint R
    rw [lintegral_map hwm (IT.measurable_hist R)] at h
    have hEm : MeasurableSet (E \ T) := hO.comap_le _ (hE.diff hTm)
    have hle : ENNReal.ofReal (Real.exp (s * z)) * P (E \ T) ≤ 1 := by
      refine le_trans ?_ h
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' hEm fun ω hω ↦ ?_).trans (setLIntegral_le_lintegral _ _)
      change _ ≤ ∏ i : Fin R, w i (IT.action i ω) (IT.feedback i ω)
      rw [Fin.prod_univ_eq_prod_range (fun i ↦ w i (IT.action i ω) (IT.feedback i ω)) R,
        Finset.prod_congr rfl fun u hu ↦ show w u (IT.action u ω) (IT.feedback u ω) =
          ENNReal.ofReal (Real.exp (s * (L u (IT.action u ω) (IT.feedback u ω) -
            v u (IT.action u ω)))) by simp [w, Finset.mem_range.1 hu],
        ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
        ← Finset.mul_sum, Finset.sum_sub_distrib]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h3 := hG ω hω.1
      have h4 : G + z < ∑ n ∈ Finset.range R, L n (IT.action n ω) (IT.feedback n ω) :=
        not_le.1 hω.2
      gcongr
      linarith
    have h5 := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one,
      ← le_div_iff₀' (Real.exp_pos _), one_div, ← Real.exp_neg] at h5
  have h3 : P.real E = P.real (E ∩ T) + P.real (E \ T) :=
    (measureReal_inter_add_sdiff (hO.comap_le _ hTm)).symm
  linarith

/-- **The change of measure for a path of means** [INC-P015, Lemmas `lem:family` and `lem:llr`]. Let
`P` and `P'` be the laws of the run when the arm `a` has the means `r n`, respectively `m n`, at the
round `n`, and the other arms have the same means `μ`. If on the event `E` the pulls of `a` before
`R` cost at most `G`, where a pull at the round `n` costs `kl(r n, m n) + C s (r n - m n)²`, then
`P(E) ≤ e^{-s z} + e^{G + z} P'(E)`. The constants depend on the family and on `J` only. -/
lemma exists_measureReal_le_exp_add [DecidableEq α] {ρ : Measure ℝ} {j₀ j₁ : ℝ} (hj : j₀ < j₁)
    (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id) :
    ∃ C ≥ (1 : ℝ), ∃ s₀ > (0 : ℝ),
      (∀ r ∈ Set.Icc j₀ j₁, ∀ m ∈ Set.Icc j₀ j₁, ∀ m' ∈ Set.Icc j₀ j₁,
        ρ.expFamilyDiv id r m ≤ ρ.expFamilyDiv id r m' + C * |m - m'| ∧
        ρ.expFamilyDiv id r m ≤ C * (r - m) ^ 2) ∧
      ∀ (alg : Algorithm Unit α ℝ) (μ : α → ℝ) (a : α) (r m : ℕ → ℝ)
        [∀ n, IsMarkovKernel (meanBandit ρ (Function.update μ a (r n)))]
        [∀ n, IsMarkovKernel (meanBandit ρ (Function.update μ a (m n)))],
        (∀ n, r n ∈ Set.Icc j₀ j₁) → (∀ n, m n ∈ Set.Icc j₀ j₁) →
        ∀ {R M : ℕ}, R ≤ M → (∀ n < M, SeesRewardsUpTo alg n R) → ∀ {s : ℝ}, 0 < s → s ≤ s₀ →
        ∀ {E : Set (ℕ → Round Unit α ℝ)}, MeasurableSet[MeasurableSpace.comap
          (batchObs IT.action IT.feedback R M) inferInstance] E →
        ∀ {G : ℝ}, (∀ ω ∈ E, ∑ n ∈ Finset.range R, (if IT.action n ω = a then
          ρ.expFamilyDiv id (r n) (m n) + C * s * (r n - m n) ^ 2 else 0) ≤ G) → ∀ z : ℝ,
        (trajMeasure alg (Environment.banditSeq fun n ↦
            meanBandit ρ (Function.update μ a (r n)))).real E ≤
          Real.exp (-(s * z)) + Real.exp (G + z) * (trajMeasure alg (Environment.banditSeq fun n ↦
            meanBandit ρ (Function.update μ a (m n)))).real E := by
  obtain ⟨C, hC, δ, hδ, hlip, hcgf⟩ := exists_natParam_regularity hj hJ
  have hC0 : 0 < C := by linarith
  have hD : 0 < j₁ - j₀ := sub_pos.2 hj
  have hCC : C ≤ C ^ 3 := by nlinarith [mul_nonneg hC0.le (sq_nonneg C), sq_nonneg (C - 1)]
  have hdist : ∀ x ∈ Set.Icc j₀ j₁, ∀ y ∈ Set.Icc j₀ j₁, |x - y| ≤ j₁ - j₀ := fun x hx y hy ↦
    abs_sub_le_iff.2 ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
  set K := max (C ^ 3) (C * (j₁ - j₀)) with hK
  refine ⟨K, (hC.le.trans hCC).trans (le_max_left _ _), δ / (C * (j₁ - j₀)), by positivity,
    fun r hr m hm m' hm' ↦ ?_, ?_⟩
  · have key : ∀ m' ∈ Set.Icc j₀ j₁, ρ.expFamilyDiv id r m - ρ.expFamilyDiv id r m' ≤
        |m - r| * (C * |m - m'|) := fun m' hm' ↦ by
      refine (expFamilyDiv_sub_le (hJ hm) (hJ hm')).trans ((le_abs_self _).trans ?_)
      rw [abs_mul]
      gcongr
      exact hlip m hm m' hm'
    constructor
    · have h1 : |m - r| * (C * |m - m'|) ≤ K * |m - m'| := by
        calc |m - r| * (C * |m - m'|) ≤ (j₁ - j₀) * (C * |m - m'|) := by
              gcongr
              exact hdist m hm r hr
          _ = C * (j₁ - j₀) * |m - m'| := by ring
          _ ≤ K * |m - m'| := by
              gcongr
              exact le_max_right _ _
      linarith [key m' hm']
    · have h1 := key r hr
      rw [Measure.expFamilyDiv_self, sub_zero] at h1
      calc ρ.expFamilyDiv id r m ≤ |m - r| * (C * |m - r|) := h1
        _ = C * (r - m) ^ 2 := by
            rw [mul_left_comm, abs_mul_abs_self]
            ring
        _ ≤ K * (r - m) ^ 2 := by
            gcongr
            exact hCC.trans (le_max_left _ _)
  intro alg μ a r m _ _ hr hm R M hRM halg s hs hs₀ E hE G hG z
  set θ := ρ.natParam id with hθ
  have hθm : ∀ x ∈ Set.Icc j₀ j₁, θ x ∈ integrableExpSet id ρ := fun x hx ↦
    interior_subset (Measure.natParam_mem_interior_integrableExpSet (hJ hx))
  -- the log-density of a reward
  let L : ℕ → α → ℝ → ℝ := fun n c y ↦
    if c = a then (θ (r n) - θ (m n)) * y + cgf id ρ (θ (m n)) - cgf id ρ (θ (r n)) else 0
  refine measureReal_le_exp_add_exp_mul alg hRM halg (L := L) (v := fun n c ↦ if c = a then
    ρ.expFamilyDiv id (r n) (m n) + K * s * (r n - m n) ^ 2 else 0) (fun n c ↦ ?_) hs
    (fun n _ c ↦ ?_) (fun n _ c ↦ ?_) hE hG z
  · by_cases hc : c = a
    · simp only [L, hc, ↓reduceIte]
      fun_prop
    · simp only [L, hc, ↓reduceIte]
      exact measurable_const
  · -- the density
    rw [meanBandit_apply, meanBandit_apply]
    by_cases hc : c = a
    · subst hc
      simp only [L, Function.update_self, ↓reduceIte]
      rw [← Measure.withDensity_expFamily (hθm _ (hr n)) (hθm _ (hm n)), ← withDensity_mul]
      · refine (withDensity_mono (ae_of_all _ fun y ↦ ?_)).trans withDensity_one.le
        simp only [Pi.mul_apply, id_eq, Pi.one_apply]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp
      · fun_prop
      · fun_prop
    · simp only [L, hc, ↓reduceIte, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
        Function.update_of_ne hc]
      exact withDensity_one.le
  · -- the exponential moment
    rw [meanBandit_apply]
    by_cases hc : c = a
    · subst hc
      simp only [L, Function.update_self, ↓reduceIte]
      set t := s * (θ (r n) - θ (m n)) with ht
      have hθd : |θ (r n) - θ (m n)| ≤ C * |r n - m n| := hlip _ (hr n) _ (hm n)
      have htδ : |t| ≤ δ := by
        rw [ht, abs_mul, abs_of_pos hs]
        calc s * |θ (r n) - θ (m n)| ≤ δ / (C * (j₁ - j₀)) * (C * (j₁ - j₀)) := by
              gcongr
              exact hθd.trans (by gcongr; exact hdist _ (hr n) _ (hm n))
          _ = δ := div_mul_cancel₀ _ (by positivity)
      obtain ⟨hmem, hquad⟩ := hcgf _ (hr n) t htδ
      set b := s * (cgf id ρ (θ (m n)) - cgf id ρ (θ (r n)) -
        (ρ.expFamilyDiv id (r n) (m n) + K * s * (r n - m n) ^ 2)) with hb
      have hf : ∀ y : ℝ, Real.exp (s * ((θ (r n) - θ (m n)) * y + cgf id ρ (θ (m n)) -
          cgf id ρ (θ (r n)) - (ρ.expFamilyDiv id (r n) (m n) + K * s * (r n - m n) ^ 2))) =
          Real.exp b * Real.exp (t * id y) := fun y ↦ by
        rw [← Real.exp_add, hb, ht, id]
        ring_nf
      have hint := (Measure.integrable_exp_mul_expFamily_iff (t := t) (hθm _ (hr n))).2 hmem
      simp_rw [hf]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
        (ae_of_all _ fun _ ↦ by positivity), integral_const_mul, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmgf : ∫ y, Real.exp (t * id y) ∂(ρ.expFamily id (θ (r n))) ≤ _ :=
        Measure.mgf_expFamily_le_exp_cgf_sub (T := id) (ρ := ρ) (η := θ (r n)) (t := t)
      refine (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_zero]
      refine Real.exp_le_exp.2 ?_
      have h1 : C * t ^ 2 ≤ s * (K * s * (r n - m n) ^ 2) := by
        have h2 : (θ (r n) - θ (m n)) ^ 2 ≤ C ^ 2 * (r n - m n) ^ 2 := by
          rw [← sq_abs, ← sq_abs (r n - m n), ← mul_pow]
          gcongr
        calc C * t ^ 2 = C * s ^ 2 * (θ (r n) - θ (m n)) ^ 2 := by rw [ht]; ring
          _ ≤ C * s ^ 2 * (C ^ 2 * (r n - m n) ^ 2) := by gcongr
          _ = C ^ 3 * (s ^ 2 * (r n - m n) ^ 2) := by ring
          _ ≤ K * (s ^ 2 * (r n - m n) ^ 2) := by
              gcongr
              exact le_max_left _ _
          _ = _ := by ring
      have h3 : s * ρ.expFamilyDiv id (r n) (m n) =
          s * (cgf id ρ (θ (m n)) - cgf id ρ (θ (r n))) + r n * t := by
        rw [Measure.expFamilyDiv_def, ht]
        ring
      rw [hb]
      linarith
    · simp only [L, hc, ↓reduceIte, sub_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      have := (‹∀ n, IsMarkovKernel (meanBandit ρ (Function.update μ a (r n)))› n)
        |>.isProbabilityMeasure c
      rw [meanBandit_apply] at this
      simp

end Run

/-! ### Counts and maxima -/

section Counts

variable {α : Type*} [DecidableEq α]

/-- The sum of a constant over the pulls of `a` in the rounds `r, …, t - 1`. -/
lemma sum_Ico_ite_action {Ω : Type*} (A : ℕ → Ω → α) (a : α) {r t : ℕ} (h : r ≤ t) (x : ℝ) (ω : Ω) :
    ∑ n ∈ Finset.Ico r t, (if A n ω = a then x else 0) =
      x * ((pullCount A a t ω : ℝ) - pullCount A a r ω) := by
  have key : ∀ t, x * (pullCount A a t ω : ℝ) =
      ∑ n ∈ Finset.range t, if A n ω = a then x else 0 := fun t ↦ by
    rw [pullCount_eq_sum, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
  rw [mul_sub, key, key, Finset.sum_Ico_eq_sub _ h]

/-- The expected number of pulls of the arms other than `a` is the number of rounds minus the
expected number of pulls of `a`. -/
lemma sum_erase_integral_pullCount [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure (ℕ → Round Unit α ℝ)) [IsProbabilityMeasure P] (a : α) (t : ℕ) :
    ∑ c ∈ Finset.univ.erase a, ∫ ω, (pullCount IT.action c t ω : ℝ) ∂P =
      t - ∫ ω, (pullCount IT.action a t ω : ℝ) ∂P := by
  rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  exact LMLExplore.sum_integral_pullCount IT.measurable_action t

/-- The value at a maximal point is the supremum. -/
lemma iSup_eq_of_forall_le {ι : Type*} {f : ι → ℝ} {b : ι} (h : ∀ c, f c ≤ f b) :
    ⨆ c, f c = f b :=
  IsGreatest.csSup_eq ⟨⟨b, rfl⟩, by rintro _ ⟨c, rfl⟩; exact h c⟩

/-- If `a` is below the supremum, the supremum is attained at another point. -/
lemma exists_ne_eq_iSup {ι : Type*} [Finite ι] {f : ι → ℝ} {a : ι} (ha : f a < ⨆ c, f c) :
    ∃ b ≠ a, f b = ⨆ c, f c := by
  have : Nonempty ι := ⟨a⟩
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := f)
  exact ⟨b, fun h ↦ ha.ne (h ▸ hb), hb⟩

end Counts

end Incognita.P015
