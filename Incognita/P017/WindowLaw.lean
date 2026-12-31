/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.LimitPoliciesCompact
public import Incognita.P017.Flat
public import Incognita.P017.LikelihoodClock
public import Incognita.P017.LinearReward
public import Incognita.P017.Pulled
public import Incognita.P017.ScalingRescale
public import Incognita.StochasticBandits.TieWindowsChecks
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # A limit policy on a short window

Let `Q ∈ 𝒲` and let `F ∈ 𝓕_u` have a positive probability. The rewards and the clocks on the window
`[u, u + ζ]`, in the units of the window, have under `Q(· | F)` the law of a limit policy
(`isLimitPolicy_windowLaw`), as said after [INC-P017, Definition `def:windows`].

* `exists_lintegral_norm_sq_le`: the second moment of the largest reward is bounded, uniformly over
  the limit policies.
* `exists_setLIntegral_window_le`: the second moments, on `F`, of the largest increment of the
  rewards on the window and of `X̄(u)`.
* `setIntegral_clockMeasure_windowMap`: the integrals against the clocks in the units of the window.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Time

variable {u : I} {ζ : ℝ}

/-- The time `u + ζ r` of a window contained in `[0, 1]`. -/
lemma coe_windowTime (hζ : 0 ≤ ζ) (huζ : (u : ℝ) + ζ ≤ 1) (r : I) :
    (windowTime u ζ r : ℝ) = u + ζ * r := by
  have h1 : 0 ≤ ζ * (r : ℝ) := mul_nonneg hζ r.property.1
  have h2 : ζ * (r : ℝ) ≤ ζ := mul_le_of_le_one_right hζ r.property.2
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
    ⟨add_nonneg u.property.1 h1, by linarith⟩)

lemma monotone_windowTime (hζ : 0 ≤ ζ) (huζ : (u : ℝ) + ζ ≤ 1) : Monotone (windowTime u ζ) :=
  fun r s hrs ↦ by
    rw [← Subtype.coe_le_coe, coe_windowTime hζ huζ, coe_windowTime hζ huζ]
    have : (r : ℝ) ≤ s := hrs
    gcongr

lemma windowTime_zero (u : I) (ζ : ℝ) : windowTime u ζ 0 = u := by simp [windowTime]

lemma le_windowTime (hζ : 0 ≤ ζ) (huζ : (u : ℝ) + ζ ≤ 1) (r : I) : u ≤ windowTime u ζ r := by
  conv_lhs => rw [← windowTime_zero u ζ]
  exact monotone_windowTime hζ huζ unitInterval.nonneg'

end Time

variable {α : Type*} [Fintype α] [DecidableEq α] {Q : Measure (Omega α)}

/-- The rewards of a limit policy are in `L²`. -/
lemma memLp_reward (hQ : IsLimitPolicy α Q) (k : α) (r : I) :
    MemLp (fun ω : Omega α ↦ ω.1 r k) 2 Q :=
  (memLp_two_iff_integrable_sq ((hQ.martingale k).integrable r).aestronglyMeasurable).2
    (integrable_sq_reward hQ k r)

/-- The product of an `𝓕_u`-measurable reward and of a reward after `u` is a martingale after
`u`. -/
lemma setIntegral_mul_reward (hQ : IsLimitPolicy α Q) (k j : α) {u s t : I} (hus : u ≤ s)
    (hst : s ≤ t) {A : Set (Omega α)} (hA : MeasurableSet[filtration α s] A) :
    ∫ ω in A, ω.1 u k * ω.1 t j ∂Q = ∫ ω in A, ω.1 u k * ω.1 s j ∂Q := by
  have := hQ.isProbabilityMeasure
  have hA' := (filtration α).le s A hA
  have hi : ∀ r, Integrable (fun ω : Omega α ↦ ω.1 u k * ω.1 r j) Q := fun r ↦
    (memLp_reward hQ k u).integrable_mul (memLp_reward hQ j r)
  have hm : StronglyMeasurable[filtration α s] fun ω : Omega α ↦ ω.1 u k :=
    (stronglyMeasurable_comp_coord (g := fun p ↦ p.1 k) (by fun_prop) u).mono
      ((filtration α).mono hus)
  have h := integral_sub_mul_eq_zero_of_memLp (hQ.martingale j) (memLp_reward hQ j) hst
    (hm.indicator hA) ((memLp_reward hQ k u).indicator hA'.nullMeasurableSet)
  rw [← sub_eq_zero, ← integral_sub (hi t).integrableOn (hi s).integrableOn,
    ← integral_indicator hA', ← h]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ A <;> simp [hω]
  ring

/-- **The law on a window is a limit policy.** For `Q ∈ 𝒲`, `F ∈ 𝓕_u` with `Q(F) > 0` and
`0 < ζ ≤ 1 - u`, the pair `(χ, ω)` of the rewards and of the clocks on `[u, u + ζ]`, in the units of
the window, has under `Q(· | F)` the law of a limit policy. -/
lemma isLimitPolicy_windowLaw (hQ : IsLimitPolicy α Q) {u : I} {ζ : ℝ} (hζ : 0 < ζ)
    (huζ : (u : ℝ) + ζ ≤ 1) {F : Set (Omega α)} (hF : MeasurableSet[filtration α u] F)
    (hF0 : Q F ≠ 0) : IsLimitPolicy α (windowLaw Q u ζ F) := by
  have := hQ.isProbabilityMeasure
  have hP : IsProbabilityMeasure (cond Q F) := cond_isProbabilityMeasure hF0
  have hΦ := measurable_windowMap (α := α) u ζ
  have hw := monotone_windowTime (u := u) hζ.le huζ
  have hle := le_windowTime (u := u) hζ.le huζ
  have hac : cond Q F ≪ Q := cond_absolutelyContinuous
  -- the integrals under the conditional law
  have hset : ∀ {f g : Omega α → ℝ} {B : Set (Omega α)}, MeasurableSet B →
      ∫ ω in B ∩ F, f ω ∂Q = ∫ ω in B ∩ F, g ω ∂Q →
      ∫ ω in B, f ω ∂cond Q F = ∫ ω in B, g ω ∂cond Q F := fun {f g B} hB h ↦ by
    simp only [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      Measure.restrict_restrict hB, h]
  have hint : ∀ {f : Omega α → ℝ}, Integrable f Q → Integrable f (cond Q F) := fun {f} hf ↦
    (hf.integrableOn (s := F)).smul_measure (ENNReal.inv_ne_top.2 hF0)
  have hpre : ∀ s A, MeasurableSet[filtration α s] A →
      MeasurableSet[filtration α (windowTime u ζ s)] (windowMap u ζ ⁻¹' A) := fun s A hA ↦ by
    refine measurableSet_preimage_of_coord (fun q hq ↦ ?_) hA
    have hg : Measurable fun p : ((α → ℝ) × (α → ℝ)) × ((α → ℝ) × (α → ℝ)) ↦
        ((√ζ)⁻¹ • (p.1.1 - p.2.1), ζ⁻¹ • (p.1.2 - p.2.2)) := by fun_prop
    exact hg.comp
      (((measurable_coord_filtration _).mono ((filtration α).mono (hw hq)) le_rfl).prodMk
        ((measurable_coord_filtration u).mono ((filtration α).mono (hle s)) le_rfl))
  have hBF : ∀ s A, MeasurableSet[filtration α s] A →
      MeasurableSet[filtration α (windowTime u ζ s)] (windowMap u ζ ⁻¹' A ∩ F) := fun s A hA ↦
    @MeasurableSet.inter _ (filtration α (windowTime u ζ s)) _ _ (hpre s A hA)
      ((filtration α).mono (hle s) _ hF)
  unfold windowLaw
  refine ⟨inferInstance, (ae_map_iff hΦ.aemeasurable (measurableSet_setOf_mem_allocations α)).2 ?_,
    fun k ↦ ?_, fun k j ↦ ?_⟩
  · filter_upwards [hac.ae_le hQ.ae_mem] with ω hω
    refine ⟨by ext k; simp [windowMap, rescaleMap, windowTime_zero], fun k r s hrs ↦ ?_,
      by ext k; simp [windowMap, rescaleMap, windowTime_zero], fun r ↦ ?_⟩
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hω.2.1 k (hw hrs)) (ω.2 u k))
        (inv_nonneg.2 hζ.le)
    · change ∑ k, ζ⁻¹ * (ω.2 (windowTime u ζ r) k - ω.2 u k) = r
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hω.2.2.2, hω.2.2.2,
        coe_windowTime hζ.le huζ]
      field_simp
      ring
  · refine martingale_map hΦ (stronglyMeasurable_comp_coord (g := fun p ↦ p.1 k) (by fun_prop))
      (fun t ↦ hint ((((hQ.martingale k).integrable _).sub
        ((hQ.martingale k).integrable u)).const_mul (√ζ)⁻¹)) fun s t hst A hA ↦ ?_
    refine hset ((filtration α).le _ _ (hpre s A hA)) ?_
    change ∫ ω in _, (√ζ)⁻¹ * (ω.1 (windowTime u ζ t) k - ω.1 u k) ∂Q =
      ∫ ω in _, (√ζ)⁻¹ * (ω.1 (windowTime u ζ s) k - ω.1 u k) ∂Q
    have hi := fun r ↦ ((hQ.martingale k).integrable r).integrableOn
      (s := windowMap u ζ ⁻¹' A ∩ F)
    rw [integral_const_mul, integral_const_mul, integral_sub (hi _) (hi _),
      integral_sub (hi _) (hi _), (hQ.martingale k).setIntegral_eq (hw hst) (hBF s A hA)]
  · -- the bracket of the increments, from the brackets of the path
    let M : I → Omega α → ℝ := fun r ω ↦ ω.1 r k * ω.1 r j - if k = j then ω.2 r k else 0
    let N : Omega α → ℝ := fun ω ↦ ω.1 u k * ω.1 u j + if k = j then ω.2 u k else 0
    have hprod : ∀ (r r' : I) (i i' : α), Integrable (fun ω : Omega α ↦ ω.1 r i * ω.1 r' i') Q :=
      fun r r' i i' ↦ (memLp_reward hQ i r).integrable_mul (memLp_reward hQ i' r')
    have hMi : ∀ r, Integrable (M r) Q := (hQ.martingale_mul k j).integrable
    have hNi : Integrable N Q := by
      refine (((hprod u u k j).add (hprod u u k j)).sub (hMi u)).congr (ae_of_all _ fun ω ↦ ?_)
      simp only [N, M, Pi.sub_apply, Pi.add_apply]
      ring
    have hb : ∀ r ω, (windowMap u ζ ω).1 r k * (windowMap u ζ ω).1 r j -
        (if k = j then (windowMap u ζ ω).2 r k else 0) = ζ⁻¹ * (M (windowTime u ζ r) ω -
          ω.1 u k * ω.1 (windowTime u ζ r) j - ω.1 u j * ω.1 (windowTime u ζ r) k + N ω) :=
      fun r ω ↦ by
        refine (bracket_smul hζ k j
          (ω.1 (windowTime u ζ r) - ω.1 u, ω.2 (windowTime u ζ r) - ω.2 u)).trans ?_
        simp only [M, N, Pi.sub_apply]
        split_ifs <;> ring
    refine martingale_map hΦ (stronglyMeasurable_comp_coord (continuous_bracket k j))
      (fun t ↦ ?_) fun s t hst A hA ↦ ?_
    · simp only [hb]
      exact hint (((((hMi _).sub (hprod _ _ _ _)).sub (hprod _ _ _ _)).add hNi).const_mul _)
    · refine hset ((filtration α).le _ _ (hpre s A hA)) ?_
      simp only [hb, integral_const_mul]
      congr 1
      have hsplit : ∀ r : I, ∫ ω in windowMap u ζ ⁻¹' A ∩ F, (M r ω - ω.1 u k * ω.1 r j -
          ω.1 u j * ω.1 r k + N ω) ∂Q = ∫ ω in windowMap u ζ ⁻¹' A ∩ F, M r ω ∂Q -
            ∫ ω in windowMap u ζ ⁻¹' A ∩ F, ω.1 u k * ω.1 r j ∂Q -
            ∫ ω in windowMap u ζ ⁻¹' A ∩ F, ω.1 u j * ω.1 r k ∂Q +
            ∫ ω in windowMap u ζ ⁻¹' A ∩ F, N ω ∂Q := fun r ↦ by
        have h1 : IntegrableOn (fun ω ↦ M r ω - ω.1 u k * ω.1 r j) (windowMap u ζ ⁻¹' A ∩ F) Q :=
          ((hMi r).sub (hprod _ _ _ _)).integrableOn
        have h2 : IntegrableOn (fun ω ↦ M r ω - ω.1 u k * ω.1 r j - ω.1 u j * ω.1 r k)
          (windowMap u ζ ⁻¹' A ∩ F) Q := h1.sub (hprod _ _ _ _).integrableOn
        rw [integral_add h2 hNi.integrableOn, integral_sub h1 (hprod _ _ _ _).integrableOn,
          integral_sub (hMi r).integrableOn (hprod _ _ _ _).integrableOn]
      rw [hsplit, hsplit, setIntegral_mul_reward hQ k j (hle s) (hw hst) (hBF s A hA),
        setIntegral_mul_reward hQ j k (hle s) (hw hst) (hBF s A hA),
        ← (hQ.martingale_mul k j).setIntegral_eq (hw hst) (hBF s A hA)]

/-- The second moment of the largest reward is bounded, uniformly over the limit policies. -/
lemma exists_lintegral_norm_sq_le (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ C : ℝ≥0, ∀ R : Measure (Omega α), IsLimitPolicy α R →
      ∫⁻ p, ENNReal.ofReal (‖p.1‖ ^ 2) ∂R ≤ C := by
  set J : ℝ≥0∞ :=
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ (1 : ℝ) * Real.exp (-(1 / 2) * x ^ 2))
  have hJ : J ≠ ⊤ :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by norm_num)).lintegral_lt_top.ne
  refine ⟨(2 * (Fintype.card α * 2 * J)).toNNReal, fun R hR ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness)]
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul R (f := fun p : Omega α ↦ ‖p.1‖)
    (ae_of_all _ fun _ ↦ norm_nonneg _) measurable_fst.norm.aemeasurable (p := 2) (by norm_num)
  simp only [Real.rpow_two] at h
  rw [h, ENNReal.ofReal_ofNat]
  gcongr
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun x (hx : 0 < x) ↦ ?_)
  have h1 : R {p | x < ‖p.1‖} ≤
      Fintype.card α * (2 * ENNReal.ofReal (Real.exp (-(x ^ 2 / 2)))) := by
    refine (measure_mono fun p hp ↦ ?_).trans (Incognita.P001.measure_exists_lt_norm_le hR hx)
    by_contra hcon
    simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hcon hp
    exact hp.not_ge ((ContinuousMap.norm_le _ hx.le).2 hcon)
  refine (mul_le_mul_left h1 _).trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), show -(x ^ 2 / 2) = -(1 / 2) * x ^ 2 by ring,
    show (2 : ℝ) - 1 = 1 by norm_num]
  ring

/-- The second moments, on an event `F ∈ 𝒥_u`, of the largest increment of the rewards on a window,
in the units of the window, and of `X̄(u)` [INC-P017, Lemma `lem:flat`(ii)]. -/
lemma exists_setLIntegral_window_le (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] :
    ∃ C : ℝ≥0, ∀ Q : Measure (Omega α), IsInvariantPolicy α Q → ∀ (u : I) (ζ : ℝ), 0 < u → 0 < ζ →
      (u : ℝ) + ζ ≤ 1 → ∀ F, MeasurableSet[invariantFiltration α u] F →
        ∫⁻ ω in F, ENNReal.ofReal (‖(windowMap u ζ ω).1‖ ^ 2) ∂Q ≤ C * Q F ∧
        ∫⁻ ω in F, ENNReal.ofReal (empiricalMean u ω ^ 2) ∂Q =
          ENNReal.ofReal (1 / (u : ℝ)) * Q F := by
  obtain ⟨C, hC⟩ := exists_lintegral_norm_sq_le α
  refine ⟨C, fun Q hQ u ζ hu hζ huζ F hF ↦ ⟨?_, ?_⟩⟩
  · have := hQ.isLimitPolicy.isProbabilityMeasure
    rcases eq_or_ne (Q F) 0 with hF0 | hF0
    · rw [Measure.restrict_eq_zero.2 hF0, lintegral_zero_measure]
      exact zero_le
    have h := hC _ (isLimitPolicy_windowLaw hQ.isLimitPolicy hζ huζ hF.1 hF0)
    have hm : Measurable fun p : Omega α ↦ ENNReal.ofReal (‖p.1‖ ^ 2) :=
      (measurable_fst.norm.pow_const 2).ennreal_ofReal
    rw [windowLaw, lintegral_map hm (measurable_windowMap u ζ), ProbabilityTheory.cond,
      lintegral_smul_measure, smul_eq_mul, ENNReal.inv_mul_le_iff hF0 (measure_ne_top Q F)] at h
    rwa [mul_comm]
  · have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ 2) := by fun_prop
    rw [← lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) hm (measurable_empiricalMean u),
      map_restrict_empiricalMean hQ hu hF, lintegral_smul_measure, smul_eq_mul, mul_comm]
    congr 1
    have h2 := variance_id_gaussianReal (μ := 0) (v := Real.toNNReal (1 / (u : ℝ)))
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h2
    simp only [id_eq] at h2
    rw [← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ ↦ sq_nonneg _), h2,
      Real.coe_toNNReal _ (div_nonneg zero_le_one u.property.1)]
    exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).1 (memLp_id_gaussianReal 2)

omit [DecidableEq α] in
/-- **The change of time in the integrals against a clock**: the integral on `(u, u + ζ r]` against
`dτ_k` is `ζ` times the integral on `(0, r]` against the clock of the window. -/
lemma setIntegral_clockMeasure_windowMap {u : I} {ζ : ℝ} (hζ : 0 < ζ) (huζ : (u : ℝ) + ζ ≤ 1)
    {ω : Omega α} (hω : ω.2 ∈ allocations α) (hω' : (windowMap u ζ ω).2 ∈ allocations α) (k : α)
    (r : I) {f : I → ℝ} (hf : Continuous f) :
    ∫ v in Set.Ioc u (windowTime u ζ r), f v ∂clockMeasure ω.2 k =
      ζ * ∫ s in Set.Ioc 0 r, f (windowTime u ζ s) ∂clockMeasure (windowMap u ζ ω).2 k := by
  have hfin : ∀ τ ∈ allocations α, IsFiniteMeasure (clockMeasure τ k) := fun τ hτ ↦
    ⟨by rw [clockMeasure_univ hτ]; exact ENNReal.ofReal_lt_top⟩
  have := hfin _ hω
  have := hfin _ hω'
  obtain ⟨t, h0, h1, hmono, hmesh⟩ := exists_grid (unitInterval.nonneg' (t := r))
  have hw := monotone_windowTime (u := u) hζ.le huζ
  have hr : ∀ τ ∈ allocations α, ∀ a b : I, a ≤ b →
      (clockMeasure τ k).real (Set.Ioc a b) = τ b k - τ a k := fun τ hτ a b hab ↦ by
    rw [measureReal_def, clockMeasure_Ioc (hτ.1 k), ENNReal.toReal_ofReal
      (sub_nonneg.2 (hτ.1 k hab))]
  refine tendsto_nhds_unique (tendsto_sum_mul_measureReal_Ioc (clockMeasure ω.2 k) hf
    (t := fun n i ↦ windowTime u ζ (t n i)) (fun n ↦ by rw [h0, windowTime_zero])
    (fun n ↦ by rw [h1]) (fun n ↦ hw.comp (hmono n)) fun n i hi ↦ ?_)
    (((tendsto_sum_mul_measureReal_Ioc (clockMeasure (windowMap u ζ ω).2 k)
      (hf.comp (windowTime u ζ).continuous) h0 h1 hmono hmesh).const_mul ζ).congr fun n ↦ ?_)
  · rw [coe_windowTime hζ.le huζ, coe_windowTime hζ.le huζ]
    have h2 : (0 : ℝ) ≤ (t n (i + 1) : ℝ) - t n i := sub_nonneg.2 (hmono n i.le_succ)
    have h3 : ζ ≤ 1 := by linarith [u.property.1]
    nlinarith [hmesh n i hi]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hr _ hω _ _ (hw (hmono n i.le_succ)), hr _ hω' _ _ (hmono n i.le_succ)]
    simp only [windowMap, rescaleMap, Function.comp_apply, ContinuousMap.smul_apply,
      ContinuousMap.comp_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    field_simp
    ring

end Incognita.P017
