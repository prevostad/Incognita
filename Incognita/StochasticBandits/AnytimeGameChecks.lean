/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Incognita.StochasticBandits.LimitGameChecks
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.WienerMeasure

/-! # Checks of the definitions of the anytime limit game

The checks of AGENTS.md §6.4 for the definitions of `Incognita.StochasticBandits.AnytimeGame`
[INC-P017, Definitions `def:limit`, `def:risk`, `def:anytime`, `def:rescaled`].

## Main statements

* `halfLineArm_mem_halfLineAllocations` (witness), `zero_not_mem_halfLineAllocations` (exclusion).
* `isHalfLinePolicy_halfLineArmPolicy` (witness: all the time to one arm, a Brownian motion on it),
  `exists_isHalfLinePolicy` (the set `𝒲_∞` is nonempty), `not_isHalfLinePolicy_dirac` (exclusion:
  a policy that allocates time without observing anything).
* `riskAt_one`, `windowValue_one` (known cases: at `t = 1` on `[0, 1]` the risk is that of the
  known-horizon game, and `W_K^1 = V_K`), `riskAt_zero`, `riskAt_halfLineArmPolicy` (known cases:
  `r_t(Q, 0) = 0`, and the regret `t (max_i h_i - h_{k₀})` of always pulling `k₀`, which is not
  `0` when `k₀` is not optimal).
* `windowValue_anti`, `anytimeValueOn_mono`, `anytimeValueOn_univ`, `anytimeValueOn_singleton_zero`
  (known cases).
* `measurable_rescaleMap` (the rescaled laws are not junk values), `riskAt_map_rescaleMap` (known
  case: the change of unit of time multiplies the instance by `r^{-1/2}` and the regret by
  `r^{-1/2}`), `riskAt_rescaleHalfLine`, `selfScale_one`, `rescaleUnit_one` (known cases).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped ENNReal NNReal unitInterval

namespace Incognita.StochasticBandits.LimitGame

/-! ### Clocks -/

section Clocks

variable {α : Type*} [DecidableEq α]

variable (α) in
/-- The clock on `[0, ∞)` that gives all the time to the arm `k₀`: `τ(t) = t e_{k₀}`. -/
noncomputable def halfLineArm (k₀ : α) : C(ℝ≥0, α → ℝ) :=
  ⟨fun t ↦ Pi.single k₀ (t : ℝ), (continuous_single k₀).comp NNReal.continuous_coe⟩

/-- **Witness**: `t ↦ t e_{k₀}` is a clock on `[0, ∞)`. -/
lemma halfLineArm_mem_halfLineAllocations [Fintype α] (k₀ : α) :
    halfLineArm α k₀ ∈ halfLineAllocations α := by
  refine ⟨fun k s t hst ↦ ?_, ?_, fun t ↦ by simp [halfLineArm]⟩
  · by_cases hk : k = k₀
    · subst hk
      simpa [halfLineArm] using hst
    · simp [halfLineArm, hk]
  · ext k
    simp [halfLineArm]

omit [DecidableEq α] in
/-- **Exclusion**: the zero path allocates no time, so it is not a clock. -/
lemma zero_not_mem_halfLineAllocations [Fintype α] :
    (0 : C(ℝ≥0, α → ℝ)) ∉ halfLineAllocations α := by
  rintro ⟨-, -, h⟩
  simpa using h 1

omit [DecidableEq α] in
/-- The set of the pairs `(X, τ)` on `[0, ∞)` with `X(0) = 0` and `τ` a clock is measurable. -/
lemma measurableSet_setOf_mem_halfLineAllocations [Fintype α] :
    MeasurableSet {ω : OmegaHalfLine α | ω.1 0 = 0 ∧ ω.2 ∈ halfLineAllocations α} := by
  have h : {ω : OmegaHalfLine α | ω.1 0 = 0 ∧ ω.2 ∈ halfLineAllocations α} =
      {ω | ω.1 0 = 0} ∩ ((⋂ k, ⋂ s, ⋂ t, ⋂ (_ : s ≤ t), {ω | ω.2 s k ≤ ω.2 t k}) ∩
        ({ω | ω.2 0 = 0} ∩ ⋂ t : ℝ≥0, {ω | ∑ k, ω.2 t k = (t : ℝ)})) := by
    ext ω
    simp [halfLineAllocations, Monotone]
  rw [h]
  refine IsClosed.measurableSet (.inter (isClosed_eq (by fun_prop) continuous_const) (.inter ?_
    (.inter (isClosed_eq (by fun_prop) continuous_const) ?_)))
  · exact isClosed_iInter fun k ↦ isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
      isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun t ↦ isClosed_eq (by fun_prop) continuous_const

end Clocks

/-! ### Limit policies on the half-line -/

section Policy

variable {α : Type*} [DecidableEq α] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'}
  {ℱ : Filtration ℝ≥0 mΩ'} {W : ℝ≥0 → Ω' → ℝ}

variable (α) in
/-- The map `ω ↦ (W e_{k₀}, t e_{k₀})` to the space of paths on `[0, ∞)`. -/
noncomputable def halfLineArmMap (hcont : ∀ ω, Continuous (W · ω)) (k₀ : α) (ω : Ω') :
    OmegaHalfLine α :=
  (⟨fun t ↦ Pi.single k₀ (W t ω), (continuous_single k₀).comp (hcont ω)⟩, halfLineArm α k₀)

/-- The policy that gives all the time `[0, ∞)` to the arm `k₀` and observes `W` on it. -/
noncomputable def halfLineArmPolicy (P : Measure Ω') (hcont : ∀ ω, Continuous (W · ω)) (k₀ : α) :
    Measure (OmegaHalfLine α) :=
  P.map (halfLineArmMap α hcont k₀)

lemma measurable_halfLineArmMap [Finite α] (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω)) (k₀ : α) : Measurable (halfLineArmMap α hcont k₀) :=
  Measurable.prodMk (ContinuousMap.measurable_iff_eval.2 fun t ↦
    (continuous_single k₀).measurable.comp (hW t)) measurable_const

variable [Fintype α]

/-- **Witness**: for a Brownian motion `W` relative to a filtration, with continuous paths starting
at `0`, the policy that always pulls `k₀` and observes `W` on it is a limit policy on `[0, ∞)`. -/
theorem isHalfLinePolicy_halfLineArmPolicy (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) (k₀ : α) :
    IsHalfLinePolicy α (halfLineArmPolicy P hcont k₀) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hΦ := measurable_halfLineArmMap hW.measurable hcont k₀
  have hpre : ∀ s, ∀ A, MeasurableSet[halfLineFiltration α s] A →
      MeasurableSet[ℱ s] (halfLineArmMap α hcont k₀ ⁻¹' A) := fun s A hA ↦ by
    have hle : (halfLineFiltration α s).comap (halfLineArmMap α hcont k₀) ≤ ℱ s := by
      change (⨆ r ≤ s, MeasurableSpace.comap (fun ω : OmegaHalfLine α ↦ (ω.1 r, ω.2 r))
        inferInstance).comap _ ≤ ℱ s
      simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      exact iSup₂_le fun r hr ↦ (Measurable.prodMk ((continuous_single k₀).measurable.comp
        ((hW.adapted r).mono (ℱ.mono hr) le_rfl)) measurable_const).comap_le
    exact hle _ ⟨A, hA, rfl⟩
  have hadapt : ∀ g : (α → ℝ) × (α → ℝ) → ℝ, Continuous g →
      StronglyAdapted (halfLineFiltration α) fun t (ω : OmegaHalfLine α) ↦ g (ω.1 t, ω.2 t) :=
    fun g hg t ↦ hg.comp_stronglyMeasurable (Filtration.stronglyAdapted_natural
      (fun t ↦ (measurable_coord_halfLine α t).stronglyMeasurable) t)
  refine ⟨by unfold halfLineArmPolicy; infer_instance, ?_, fun k ↦ ?_, fun k j ↦ ?_⟩
  · refine (ae_map_iff hΦ.aemeasurable measurableSet_setOf_mem_halfLineAllocations).2
      (ae_of_all _ fun ω ↦ ⟨?_, halfLineArm_mem_halfLineAllocations k₀⟩)
    ext k
    simp [halfLineArmMap, h0]
  · refine martingale_map_of_setIntegral_eq hΦ (hadapt (fun p ↦ p.1 k) (by fun_prop))
      (fun t ↦ ?_) (fun s t hst A hA ↦ ?_) <;> by_cases hk : k = k₀
    · simpa [halfLineArmMap, hk] using (hW.memLp t).integrable one_le_two
    · simp [halfLineArmMap, hk]
    · simpa [halfLineArmMap, hk] using hW.setIntegral_eq hst (hpre s A hA)
    · simp [halfLineArmMap, hk]
  · have hmul : ∀ t ω, (halfLineArmMap α hcont k₀ ω).1 t k * (halfLineArmMap α hcont k₀ ω).1 t j -
        (if k = j then (halfLineArmMap α hcont k₀ ω).2 t k else 0) =
          if k = k₀ ∧ j = k₀ then W t ω ^ 2 - t else 0 := fun t ω ↦ by
      by_cases hk : k = k₀ <;> by_cases hj : j = k₀
      · simp [halfLineArmMap, halfLineArm, hk, hj, sq]
      · simp [halfLineArmMap, hk, hj, Ne.symm hj]
      · simp [halfLineArmMap, hk, hj]
      · simp [halfLineArmMap, halfLineArm, hk, hj]
    refine martingale_map_of_setIntegral_eq hΦ
      (hadapt (fun p ↦ p.1 k * p.1 j - if k = j then p.2 k else 0) (by split_ifs <;> fun_prop))
      (fun t ↦ ?_) (fun s t hst A hA ↦ ?_) <;> simp only [hmul] <;> split_ifs
    · exact (hW.memLp t).integrable_sq.sub (integrable_const _)
    · exact integrable_const 0
    · exact hW.setIntegral_sq_sub_eq hst (hpre s A hA)
    · rfl

/-- **Witness**: there is a limit policy on `[0, ∞)`, for every nonempty finite set of arms, built
from Wiener measure. So `anytimeValue` is not an infimum over the empty set. -/
theorem exists_isHalfLinePolicy [Nonempty α] :
    ∃ Q : Measure (OmegaHalfLine α), IsHalfLinePolicy α Q := by
  let W : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ ω t - ω 0
  have hB : IsPreBrownianReal W TauCeti.wienerMeasure :=
    TauCeti.isPreBrownianReal_eval_wienerMeasure.congr fun _ ↦
      TauCeti.ae_eval_zero_wienerMeasure.mono fun ω h ↦ by simp [W, h]
  exact ⟨_, isHalfLinePolicy_halfLineArmPolicy (hB.isFilteredPreBrownianReal_natural fun t ↦
    ((continuous_eval_const t).sub (continuous_eval_const 0)).stronglyMeasurable)
    (fun ω ↦ ω.continuous.sub continuous_const) (fun _ ↦ sub_self _) (Classical.arbitrary α)⟩

/-- **Exclusion**: the Dirac mass at `(0, t e_{k₀})`, which allocates all the time to `k₀` without
observing anything, is not a limit policy (`X_{k₀}² - τ_{k₀} = -t` is not a martingale). -/
lemma not_isHalfLinePolicy_dirac (k₀ : α) :
    ¬ IsHalfLinePolicy α (Measure.dirac ((0 : C(ℝ≥0, α → ℝ)), halfLineArm α k₀)) := by
  intro hQ
  have h := (hQ.martingale_mul k₀ k₀).setIntegral_eq zero_le_one MeasurableSet.univ
  have hm : ∀ t : ℝ≥0, StronglyMeasurable fun ω : OmegaHalfLine α ↦
      ω.1 t k₀ * ω.1 t k₀ - if k₀ = k₀ then ω.2 t k₀ else 0 := fun t ↦ by
    simp only [↓reduceIte]
    exact Measurable.stronglyMeasurable (Continuous.measurable (by fun_prop))
  rw [Measure.restrict_univ, integral_dirac' _ _ (hm 0), integral_dirac' _ _ (hm 1)] at h
  simp [halfLineArm] at h

end Policy

/-! ### Risk -/

section Risk

variable {α : Type*} [Fintype α] {T : Type*} [TopologicalSpace T]

/-- **Known case**: at `t = 1` on `[0, 1]`, the risk is that of the known-horizon game. -/
lemma riskAt_one (Q : Measure (Omega α)) (h : α → ℝ) : riskAt Q h 1 = risk α Q h := rfl

/-- **Known case**: in the instance `h = 0` all the arms are optimal, and the risk is `0`. -/
lemma riskAt_zero (Q : Measure (C(T, α → ℝ) × C(T, α → ℝ))) (t : T) : riskAt Q 0 t = 0 := by
  simp [riskAt, lossAt]

/-- The integrand of the risk at time `t` is measurable. -/
lemma measurable_likelihoodAt_mul_lossAt [LocallyCompactSpace T] [SecondCountableTopology T]
    (h : α → ℝ) (t : T) : Measurable fun ω : C(T, α → ℝ) × C(T, α → ℝ) ↦
      ENNReal.ofReal (likelihoodAt h t ω * lossAt h t ω) :=
  ENNReal.measurable_ofReal.comp
    (Continuous.measurable (by unfold likelihoodAt lossAt; fun_prop))

/-- **Known case**: the risk at time `t` of the policy that always pulls `k₀` is
`t (max_i h_i - h_{k₀})`. It is positive when `k₀` is not optimal and `t > 0` (**exclusion**: the
risk is not identically `0`). -/
lemma riskAt_halfLineArmPolicy [DecidableEq α] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω'} {ℱ : Filtration ℝ≥0 mΩ'} {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω)) (k₀ : α)
    (h : α → ℝ) (t : ℝ≥0) :
    riskAt (halfLineArmPolicy P hcont k₀) h t = ENNReal.ofReal (((⨆ i, h i) - h k₀) * t) := by
  have hc : 0 ≤ (⨆ i, h i) - h k₀ := sub_nonneg.2 (le_ciSup (Set.finite_range h).bddAbove k₀)
  have hpt : ∀ ω, likelihoodAt h t (halfLineArmMap α hcont k₀ ω) *
      lossAt h t (halfLineArmMap α hcont k₀ ω) =
        exponentialMartingale (h k₀) W t ω * (((⨆ i, h i) - h k₀) * t) := fun ω ↦ by
    simp [likelihoodAt, lossAt, halfLineArmMap, halfLineArm, Pi.single_apply,
      exponentialMartingale_def]
  rw [riskAt, halfLineArmPolicy, lintegral_map (measurable_likelihoodAt_mul_lossAt h t)
    (measurable_halfLineArmMap hW.measurable hcont k₀)]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((hW.toIsPreBrownianReal.integrable_exponentialMartingale _ _).mul_const _)
      (ae_of_all _ fun ω ↦ mul_nonneg (exponentialMartingale_pos _ _ _ _).le
        (mul_nonneg hc t.coe_nonneg)),
    integral_mul_const, hW.toIsPreBrownianReal.integral_exponentialMartingale, one_mul]

end Risk

/-! ### Values -/

section Values

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- **Known case**: the window `{1}` is the known-horizon game, `W_K^1 = V_K`. -/
lemma windowValue_one : windowValue α 1 = value α := by
  refine iInf_congr fun Q ↦ iInf_congr fun _ ↦ le_antisymm (iSup₂_le fun t ht ↦ ?_) ?_
  · obtain rfl : t = 1 := le_antisymm unitInterval.le_one' ht
    simp [riskAt_one]
  · refine le_iSup₂_of_le (1 : I) le_rfl ?_
    simp [riskAt_one]

/-- **Known case**: `W_K^η` is nonincreasing in `η`. -/
lemma windowValue_anti : Antitone (windowValue α) := fun _ _ h ↦
  iInf₂_mono fun _ _ ↦ biSup_mono fun _ ht ↦ h.trans ht

/-- **Known case**: without restriction on the instances, the value is `W_K`. -/
lemma anytimeValueOn_univ : anytimeValueOn α Set.univ = anytimeValue α := by
  simp [anytimeValue, anytimeValueOn]

/-- **Known case**: the anytime value is nondecreasing in the set of instances. -/
lemma anytimeValueOn_mono {H H' : Set (α → ℝ)} (h : H ⊆ H') :
    anytimeValueOn α H ≤ anytimeValueOn α H' :=
  iInf₂_mono fun _ _ ↦ iSup₂_mono fun _ _ ↦ biSup_mono h

/-- **Known case**: the instance `h = 0` alone has anytime value `0`. -/
lemma anytimeValueOn_singleton_zero [Nonempty α] : anytimeValueOn α {0} = 0 := by
  obtain ⟨Q, hQ⟩ := exists_isHalfLinePolicy (α := α)
  refine le_antisymm ((iInf₂_le Q hQ).trans ?_) bot_le
  simp [riskAt_zero]

end Values

/-! ### Changes of the unit of time -/

section Rescale

variable {α : Type*} {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- The change of the unit of time is measurable, so `rescaleHalfLine`, `rescaleUnit` and
`selfScale` are images by measurable maps. -/
lemma measurable_rescaleMap (r : ℝ) (f : C(S, T)) :
    Measurable (rescaleMap (α := α) r f) := by
  have h : ∀ c : ℝ, Continuous fun x : C(T, α → ℝ) ↦ c • x.comp f := fun c ↦
    (ContinuousMap.continuous_precomp f).const_smul c
  exact ((h _).measurable.comp measurable_fst).prodMk ((h _).measurable.comp measurable_snd)

/-- **Known case** (the change of variables of [INC-P017, Lemma `lem:scaling`]): the risk at `s` of
a law rescaled by `r > 0` is `r^{-1/2}` times the risk at `f(s)`, in the instance `r^{-1/2} h`. -/
lemma riskAt_map_rescaleMap [Fintype α] [LocallyCompactSpace S] [SecondCountableTopology S]
    {r : ℝ} (hr : 0 < r) (f : C(S, T)) (Q : Measure (C(T, α → ℝ) × C(T, α → ℝ))) (h : α → ℝ)
    (s : S) : riskAt (Q.map (rescaleMap r f)) h s =
      ENNReal.ofReal (√r)⁻¹ * riskAt Q ((√r)⁻¹ • h) (f s) := by
  have hsq : r⁻¹ = (√r)⁻¹ * (√r)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hr.le]
  have hsup : (⨆ i, (√r)⁻¹ * h i) = (√r)⁻¹ * ⨆ i, h i :=
    (Real.mul_iSup_of_nonneg (by positivity) _).symm
  rw [riskAt, lintegral_map (measurable_likelihoodAt_mul_lossAt h s) (measurable_rescaleMap r f),
    riskAt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hl : likelihoodAt h s (rescaleMap r f ω) = likelihoodAt ((√r)⁻¹ • h) (f s) ω := by
    simp only [likelihoodAt, rescaleMap, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
      Pi.smul_apply, smul_eq_mul, hsq]
    refine congrArg Real.exp (congrArg₂ _ (Finset.sum_congr rfl fun k _ ↦ by ring)
      (congrArg (· / 2) (Finset.sum_congr rfl fun k _ ↦ by ring)))
  have hL : lossAt h s (rescaleMap r f ω) = (√r)⁻¹ * lossAt ((√r)⁻¹ • h) (f s) ω := by
    simp only [lossAt, rescaleMap, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
      Pi.smul_apply, smul_eq_mul, hsq, hsup, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hl, hL]
  congr 1
  ring

/-- **Known case**: `r_s(Q^{[t]}, h) = t^{-1/2} r_{ts}(Q, t^{-1/2} h)`; at `s = 1` and
`h = √t h'` this is `r_1(Q^{[t]}, √t h') = r_t(Q, h') / √t`. -/
lemma riskAt_rescaleHalfLine [Fintype α] {t : ℝ≥0} (ht : 0 < t) (Q : Measure (OmegaHalfLine α))
    (h : α → ℝ) (s : I) : riskAt (rescaleHalfLine α t Q) h s =
      ENNReal.ofReal (√t)⁻¹ * riskAt Q ((√t)⁻¹ • h) (t * ⟨s, s.property.1⟩) :=
  riskAt_map_rescaleMap (NNReal.coe_pos.2 ht) _ Q h s

/-- **Known case**: the unit of time `1` changes nothing on `[0, ∞)`. -/
lemma selfScale_one (Q : Measure (OmegaHalfLine α)) : selfScale α 1 Q = Q := by
  have h : rescaleMap (α := α) ((1 : ℝ≥0) : ℝ) (halfLineDilation 1) = id := funext fun ω ↦ by
    ext <;> simp [rescaleMap, halfLineDilation]
  rw [selfScale, h, Measure.map_id]

/-- **Known case**: `Q^{[1]} = Q` for `Q` on `[0, 1]`. -/
lemma rescaleUnit_one (Q : Measure (Omega α)) : rescaleUnit α 1 Q = Q := by
  have h : rescaleMap (α := α) ((1 : I) : ℝ) (unitDilation 1) = id := funext fun ω ↦ by
    ext <;> simp [rescaleMap, unitDilation]
  rw [rescaleUnit, h, Measure.map_id]

end Rescale

end Incognita.StochasticBandits.LimitGame
