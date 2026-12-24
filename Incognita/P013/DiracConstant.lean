/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.Gain
public import Incognita.P013.StrictLoss

/-! # P013, prop:dirac: an explicit constant for Dirac laws

[INC-P013, Proposition `prop:dirac`]. With two arms of laws `δ_{μ₁}` and `δ_z`, `z < μ₁`, and the
same source laws, the programme of the second arm is `J(x, c) = x log ((1 - z)/(1 - μ₁)) + c Λ_d`,
so `D(c) = (1 - c Λ_d)_+ / log ((1 - z)/(1 - μ₁))`.

The two cases of the paper (total variation and Kolmogorov; `W₁` and the mean gap) are treated
together (`unitProgramme_dirac`), with a number `g`, the largest decrease of the mean that the
constraint `d(Q, Q') ≤ L` allows for laws on `{z, 1}`: `g = L (1 - z)` in the first case, `g = L` in
the second. Then `Λ_d = (log ((1 - z)/(1 - μ₁ + g)))_+`, and an optimal pair is made of the laws
on `{z, 1}` of means `μ₁` and `max (μ₁ - g) z` (`exists_competitor_dirac`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-- [INC-P013, proof of Proposition `prop:dirac`] The integral of a function against a law on
`{z, 1}`, in terms of its mean. -/
lemma integral_eq_of_compl_pair {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) {z : ℝ}
    (hz : z < 1) (hQz : (Q : Measure ℝ) {z, 1}ᶜ = 0) (f : ℝ → ℝ) :
    ∫ y, f y ∂(Q : Measure ℝ) =
      f z + (f 1 - f z) / (1 - z) * ((Q : Measure ℝ)[id] - z) := by
  have h1z : 1 - z ≠ 0 := (sub_pos.2 hz).ne'
  have hid := integrable_id_of_mem_unitIntervalLaws hQ
  have hae : ∀ᵐ y ∂(Q : Measure ℝ), f y = f z + (f 1 - f z) / (1 - z) * (id y - z) := by
    have h : ∀ᵐ y ∂(Q : Measure ℝ), y ∈ ({z, 1} : Set ℝ) := by rw [ae_iff]; exact hQz
    filter_upwards [h] with y hy
    rcases hy with rfl | rfl
    · simp
    · rw [id, div_mul_cancel₀ _ h1z]
      ring
  have hs : Integrable (fun y ↦ id y - z) (Q : Measure ℝ) := hid.sub (integrable_const _)
  rw [integral_congr_ae hae, integral_add (integrable_const _) (hs.const_mul _), integral_const_mul,
    integral_sub hid (integrable_const _)]
  simp

/-- [INC-P013, proof of Proposition `prop:dirac`] **The programme for two Dirac laws at `z`.** Let
`g > 0` be such that a source law `Q'` compatible with a target law of mean at least `μ` has mass at
most `(1 - μ + g)/(1 - z)` at `z`, and that `g |f(1) - f(z)| ≤ (1 - z) l` for every test function.
Then `J(x, c) = x log ((1 - z)/(1 - μ)) + c (log ((1 - z)/(1 - μ + g)))_+`. -/
lemma unitProgramme_dirac {𝓕 : Set (ℝ → ℝ)} {z μ l g : ℝ} (hz : 0 < z) (hzμ : z < μ) (hμ1 : μ < 1)
    (hl : 0 ≤ l) (hg : 0 < g)
    (hmass : ∀ p ∈ unitAltPairs 𝓕 l μ, (p.2 : Measure ℝ).real {z} ≤ (1 - μ + g) / (1 - z))
    (htest : ∀ f ∈ 𝓕, |f 1 - f z| * g ≤ (1 - z) * l) (x : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    unitProgramme 𝓕 l (Measure.dirac z) (Measure.dirac z) μ x c =
      ENNReal.ofReal x * ENNReal.ofReal (Real.log ((1 - z) / (1 - μ))) +
        ENNReal.ofReal (c * max (Real.log ((1 - z) / (1 - μ + g))) 0) := by
  have h1z : 0 < 1 - z := by linarith
  have h1μ : 0 < 1 - μ := by linarith
  -- `m' = max (μ - g) z` is the mean of the optimal source law
  obtain ⟨m', hm'⟩ : ∃ m' : ℝ, m' = max (μ - g) z := ⟨_, rfl⟩
  have hzm : z ≤ m' := hm' ▸ le_max_right _ _
  have hmμ : m' ≤ μ := hm' ▸ max_le (by linarith) hzμ.le
  have hgm : μ - m' ≤ g := by linarith [hm' ▸ le_max_left (μ - g) z]
  have h1m : 0 < 1 - m' := by linarith
  have hr : (1 - m') / (1 - z) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos h1m h1z, (div_le_one h1z).2 (by linarith)⟩
  have hLam : max (Real.log ((1 - z) / (1 - μ + g))) 0 = Real.log ((1 - z) / (1 - m')) := by
    rcases le_total z (μ - g) with h | h
    · rw [hm', max_eq_left h, sub_sub_eq_add_sub, add_sub_right_comm, max_eq_left]
      exact Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
    · rw [hm', max_eq_right h, div_self h1z.ne', Real.log_one, max_eq_right]
      exact Real.log_nonpos (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  rw [hLam, ENNReal.ofReal_mul hc]
  refine le_antisymm ?_ (le_iInf₂ fun p hp ↦ ?_)
  · -- the optimal pair
    obtain ⟨Q, hQ, hQm, hQc, hQK⟩ := exists_competitor_dirac (y := z) ⟨hz.le, hzμ.le⟩ hμ1
    obtain ⟨Q', hQ', hQm', hQc', hQK'⟩ :=
      exists_competitor_dirac (y := z) ⟨hz.le, hzm⟩ (by linarith : m' < 1)
    refine (iInf₂_le (Q, Q') ⟨hQ, hQ', hQm.ge, Real.iSup_le (fun f ↦ ?_) hl⟩).trans (by gcongr)
    rw [integral_eq_of_compl_pair hQ (by linarith) hQc,
      integral_eq_of_compl_pair hQ' (by linarith) hQc', hQm, hQm', add_sub_add_left_eq_sub,
      ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_div, abs_of_pos h1z,
      abs_of_nonneg (sub_nonneg.2 hmμ), div_mul_eq_mul_div, div_le_iff₀ h1z, mul_comm l]
    exact (mul_le_mul_of_nonneg_left hgm (abs_nonneg _)).trans (htest f f.property)
  · -- every pair costs at least as much
    have h1 : ENNReal.ofReal (Real.log ((1 - z) / (1 - μ))) ≤ klDiv (Measure.dirac z) p.1 := by
      rw [← kInfUpper_diracProba ⟨hz.le, hzμ.le⟩ hμ1]
      exact kInfUpper_le hp.1 hp.2.2.1
    have h2 : ENNReal.ofReal (Real.log ((1 - z) / (1 - m'))) ≤ klDiv (Measure.dirac z) p.2 := by
      rw [← inv_div, Real.log_inv]
      refine ofReal_neg_log_le_klDiv (measurableSet_singleton z) (by simp) hr ?_
      rcases le_total z (μ - g) with h | h
      · rw [hm', max_eq_left h, sub_sub_eq_add_sub, add_sub_right_comm]
        exact hmass p hp
      · rw [hm', max_eq_right h, div_self h1z.ne']
        exact measureReal_le_one
    gcongr

/-- [INC-P013, Proposition `prop:dirac`] The programme for the total variation and the Kolmogorov
distance: `unitProgramme_dirac` with `g = L (1 - z)`. -/
lemma unitProgramme_dirac_tv {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 = unitTvClass ∨ 𝓕 = unitKsClass)
    {z μ l : ℝ} (hz : 0 < z) (hzμ : z < μ) (hμ1 : μ < 1) (hl : 0 < l) (x : ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    unitProgramme 𝓕 l (Measure.dirac z) (Measure.dirac z) μ x c =
      ENNReal.ofReal x * ENNReal.ofReal (Real.log ((1 - z) / (1 - μ))) +
        ENNReal.ofReal (c * max (Real.log ((1 - z) / (1 - μ + l * (1 - z)))) 0) := by
  have h1z : 0 < 1 - z := by linarith
  have hsub : 𝓕 ⊆ unitTvClass := subset_unitTvClass (by
    rcases h𝓕 with rfl | rfl <;> simp [unitDistanceClasses])
  have hks : (Set.Iic z).indicator (1 : ℝ → ℝ) ∈ unitKsClass := ⟨⟨z, hz.le, by linarith⟩, rfl⟩
  have hind : (Set.Iic z).indicator (1 : ℝ → ℝ) ∈ 𝓕 := by
    rcases h𝓕 with rfl | rfl
    · exact subset_unitTvClass (by simp [unitDistanceClasses]) hks
    · exact hks
  refine unitProgramme_dirac hz hzμ hμ1 hl.le (by positivity) (fun p hp ↦ ?_) (fun f hf ↦ ?_) x hc
  · have h := (abs_le.1 (abs_integral_sub_le_unitIpm hsub hp.1 hp.2.1 hind)).1
    rw [integral_indicator_one measurableSet_Iic, integral_indicator_one measurableSet_Iic] at h
    have h1 := measureReal_Iic_le hp.1 (x := z) (by linarith)
    have h2 : (1 - (p.1 : Measure ℝ)[id]) / (1 - z) ≤ (1 - μ) / (1 - z) := by
      gcongr
      exact hp.2.2.1
    have h3 : (p.2 : Measure ℝ).real {z} ≤ (p.2 : Measure ℝ).real (Set.Iic z) :=
      measureReal_mono (Set.singleton_subset_iff.2 Set.self_mem_Iic)
    rw [add_div, mul_div_cancel_right₀ _ h1z.ne']
    linarith [hp.2.2.2]
  · have h1 := (hsub hf).2 1 ⟨zero_le_one, le_rfl⟩
    have h2 := (hsub hf).2 z ⟨hz.le, by linarith⟩
    have h3 : |f 1 - f z| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    calc |f 1 - f z| * (l * (1 - z)) ≤ 1 * (l * (1 - z)) := by gcongr
      _ = (1 - z) * l := by ring

/-- [INC-P013, Proposition `prop:dirac`] The programme for `W₁` and the mean gap:
`unitProgramme_dirac` with `g = L`. -/
lemma unitProgramme_dirac_w1 {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 = unitW1Class ∨ 𝓕 = unitMeanClass)
    {z μ l : ℝ} (hz : 0 < z) (hzμ : z < μ) (hμ1 : μ < 1) (hl : 0 < l) (x : ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    unitProgramme 𝓕 l (Measure.dirac z) (Measure.dirac z) μ x c =
      ENNReal.ofReal x * ENNReal.ofReal (Real.log ((1 - z) / (1 - μ))) +
        ENNReal.ofReal (c * max (Real.log ((1 - z) / (1 - μ + l))) 0) := by
  have h1z : 0 < 1 - z := by linarith
  have h𝓕' : 𝓕 ∈ unitDistanceClasses := by
    rcases h𝓕 with rfl | rfl <;> simp [unitDistanceClasses]
  have hsub : 𝓕 ⊆ unitW1Class := by
    rcases h𝓕 with rfl | rfl
    · exact subset_rfl
    · rintro _ rfl
      exact id_mem_unitW1Class
  refine unitProgramme_dirac hz hzμ hμ1 hl.le hl (fun p hp ↦ ?_) (fun f hf ↦ ?_) x hc
  · refine (measureReal_mono (Set.singleton_subset_iff.2 Set.self_mem_Iic)).trans
      ((measureReal_Iic_le hp.2.1 (by linarith)).trans ?_)
    have h := (abs_le.1 (abs_integral_id_sub_le_unitIpm h𝓕' hp.1 hp.2.1)).2
    gcongr
    linarith [hp.2.2.1, hp.2.2.2]
  · have h := (hsub hf).2.2.dist_le_mul 1 ⟨zero_le_one, le_rfl⟩ z ⟨hz.le, by linarith⟩
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_pos h1z] at h
    gcongr

/-- [INC-P013, Proposition `prop:dirac`] On the instance `(δ_{μ₁}, δ_z)`, with the same source laws,
the constant splits into a target term and a source term, for each of the four distances; total
variation and the Kolmogorov distance can gain where `W₁` and the mean gap do not. The hypothesis
`[MeasurableSingletonClass α]` is not used (frozen type). -/
@[nolint unusedArguments]
theorem dirac_constant {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : Fintype.card α = 2) {i a : α} (hia : i ≠ a) {z μ₁ : ℝ} (hz : 0 < z) (hzμ : z < μ₁)
    (hμ₁ : μ₁ < 1) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν : Kernel α ℝ}
    (hνi : ν i = Measure.dirac μ₁) (hνa : ν a = Measure.dirac z) {Kinf Lam1 Lam2 : ℝ}
    (hKinf : Kinf = Real.log ((1 - z) / (1 - μ₁)))
    (hLam1 : Lam1 = max (Real.log ((1 - z) / (1 - μ₁ + L a * (1 - z)))) 0)
    (hLam2 : Lam2 = max (Real.log ((1 - z) / (1 - μ₁ + L a))) 0) :
    (∀ 𝓕 ∈ unitDistanceClasses, (ν, ν) ∈ unitDriftClass 𝓕 L) ∧
    bestMean ν = μ₁ ∧
    kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
      (diracProba z) μ₁ = ENNReal.ofReal Kinf ∧
    (∀ 𝓕, 𝓕 = unitTvClass ∨ 𝓕 = unitKsClass → ∀ c : ℝ, 0 ≤ c →
      unitArmConstant 𝓕 L ν ν a c = max (1 - c * Lam1) 0 / Kinf) ∧
    (∀ 𝓕, 𝓕 = unitW1Class ∨ 𝓕 = unitMeanClass → ∀ c : ℝ, 0 ≤ c →
      unitArmConstant 𝓕 L ν ν a c = max (1 - c * Lam2) 0 / Kinf) ∧
    (μ₁ - z ≤ L a → L a < (μ₁ - z) / (1 - z) →
      (∀ 𝓕, 𝓕 = unitW1Class ∨ 𝓕 = unitMeanClass → ∀ c : ℝ, 0 ≤ c →
        unitArmConstant 𝓕 L ν ν a c = 1 / Kinf) ∧
      ∀ 𝓕, 𝓕 = unitTvClass ∨ 𝓕 = unitKsClass →
        (∀ c : ℝ, 0 < c → unitArmConstant 𝓕 L ν ν a c < 1 / Kinf) ∧
        ∀ c : ℝ, 1 / Lam1 ≤ c → unitArmConstant 𝓕 L ν ν a c = 0) := by
  have h1z : 0 < 1 - z := by linarith
  have h1μ : 0 < 1 - μ₁ := by linarith
  have hK0 : 0 < Kinf := hKinf ▸ Real.log_pos ((one_lt_div h1μ).2 (by linarith))
  have hall : ∀ k, k = i ∨ k = a := fun k ↦ by
    classical
    by_contra! h
    have := Finset.card_le_univ ({k, i, a} : Finset α)
    rw [Finset.card_eq_three.2 ⟨k, i, a, h.1, h.2, hia, rfl⟩, hK] at this
    omega
  have hmi : (ν i)[id] = μ₁ := by rw [hνi, integral_dirac, id]
  have hma : (ν a)[id] = z := by rw [hνa, integral_dirac, id]
  have hbest : bestMean ν = μ₁ := by
    have : Nonempty α := ⟨i⟩
    refine le_antisymm (ciSup_le fun k ↦ ?_)
      (hmi ▸ le_ciSup (f := fun k ↦ (ν k)[id]) (Set.finite_range _).bddAbove i)
    rcases hall k with rfl | rfl
    · exact hmi.le
    · exact hma.le.trans hzμ.le
  have hν : ν ∈ unitBandits α := by
    refine ⟨⟨fun k ↦ ?_⟩, fun k ↦ ?_⟩ <;> rcases hall k with rfl | rfl
    · rw [hνi]; infer_instance
    · rw [hνa]; infer_instance
    · rw [hνi]; exact (ae_dirac_iff measurableSet_Icc).2 ⟨by linarith, hμ₁.le⟩
    · rw [hνa]; exact (ae_dirac_iff measurableSet_Icc).2 ⟨hz.le, by linarith⟩
  have hD1 : ∀ 𝓕, 𝓕 = unitTvClass ∨ 𝓕 = unitKsClass → ∀ c : ℝ, 0 ≤ c →
      unitArmConstant 𝓕 L ν ν a c = max (1 - c * Lam1) 0 / Kinf := fun 𝓕 h𝓕 c hc ↦ by
    rw [unitArmConstant, hbest, hνa, unitDriftConstant_eq_max_div
      (mul_nonneg hc (hLam1 ▸ le_max_right _ _)) (ENNReal.ofReal_pos.2 hK0).ne'
      ENNReal.ofReal_ne_top fun x _ ↦ by
        rw [unitProgramme_dirac_tv h𝓕 hz hzμ hμ₁ (hL a) x hc, hKinf, hLam1],
      ENNReal.toReal_ofReal hK0.le]
  have hD2 : ∀ 𝓕, 𝓕 = unitW1Class ∨ 𝓕 = unitMeanClass → ∀ c : ℝ, 0 ≤ c →
      unitArmConstant 𝓕 L ν ν a c = max (1 - c * Lam2) 0 / Kinf := fun 𝓕 h𝓕 c hc ↦ by
    rw [unitArmConstant, hbest, hνa, unitDriftConstant_eq_max_div
      (mul_nonneg hc (hLam2 ▸ le_max_right _ _)) (ENNReal.ofReal_pos.2 hK0).ne'
      ENNReal.ofReal_ne_top fun x _ ↦ by
        rw [unitProgramme_dirac_w1 h𝓕 hz hzμ hμ₁ (hL a) x hc, hKinf, hLam2],
      ENNReal.toReal_ofReal hK0.le]
  refine ⟨fun 𝓕 _ ↦ mem_unitDriftClass_self hL hν, hbest,
    hKinf ▸ kInfUpper_diracProba ⟨hz.le, hzμ.le⟩ hμ₁, hD1, hD2, fun h1 h2 ↦ ?_⟩
  have hL2 : Lam2 = 0 := by
    rw [hLam2, max_eq_right]
    exact Real.log_nonpos (div_nonneg h1z.le (by linarith))
      ((div_le_one (by linarith)).2 (by linarith))
  have hL1 : 0 < Lam1 := by
    rw [lt_div_iff₀ h1z] at h2
    rw [hLam1]
    exact lt_max_of_lt_left (Real.log_pos ((one_lt_div
      (add_pos h1μ (mul_pos (hL a) h1z))).2 (by linarith)))
  refine ⟨fun 𝓕 h𝓕 c hc ↦ by rw [hD2 𝓕 h𝓕 c hc, hL2]; simp, fun 𝓕 h𝓕 ↦ ⟨fun c hc ↦ ?_,
    fun c hc ↦ ?_⟩⟩
  · rw [hD1 𝓕 h𝓕 c hc.le]
    gcongr
    exact max_lt (by linarith [mul_pos hc hL1]) one_pos
  · rw [hD1 𝓕 h𝓕 c ((one_div_pos.2 hL1).le.trans hc), max_eq_right, zero_div]
    linarith [(div_le_iff₀ hL1).1 hc]

end Incognita.P013
