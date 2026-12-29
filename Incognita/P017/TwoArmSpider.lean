/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.Flat
public import Incognita.P017.TwoArmLeader
public import Incognita.StochasticBandits.LocalGameChecks
public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-! # Two arms: the policy that follows the leader is an optimal spider

The witness of the definitions `IsLocalWeights`, `spiderLeg`, `IsSpider` and `localPayoff`
[INC-P017, Definitions `def:local` and `def:spider`]: two arms, `v = (1, -1)` in `ℝ`, the weights
`w = (1/2, 1/2)`, and the policy of `exists_isLimitPolicy_leader`. Then `Y = M := χ_0 - χ_1`, and
`Γ_r(R) = E_R[∫_0^r M dω_0 - ∫_0^r M dω_1] ≤ E_R[∫_0^r |M(s)| ds]`, where the right-hand side does
not depend on `R`, since `M(s)` has the law `𝒩(0, s)` for every limit policy. For the policy that
follows the leader this is an equality.

## Main statements

* `map_sub_eq_gaussianReal`: the law of `M(s)`.
* `localPayoff_le_integral_abs`: the bound of the payoff.
* `mem_spiderLeg_iff`: the legs, for `v = (1, -1)`.
* `localPayoff_leader`: the payoff of the policy that follows the leader.
* `exists_isSpider_optimal`: the witness.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval RealInnerProductSpace

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

/-- For two arms and any limit policy, `M(s) = χ_0(s) - χ_1(s)` has the law `𝒩(0, s)`. -/
lemma map_sub_eq_gaussianReal {R : Measure (Omega (Fin 2))} (hR : IsLimitPolicy (Fin 2) R) (s : I) :
    R.map (fun p ↦ p.1 s 0 - p.1 s 1) = gaussianReal 0 (Real.toNNReal s) := by
  have := hR.isProbabilityMeasure
  have hX : Measurable fun p : Omega (Fin 2) ↦ p.1 s 0 - p.1 s 1 := by
    have h := (measurable_coord (Fin 2) s).fst
    exact ((measurable_pi_apply 0).comp h).sub ((measurable_pi_apply 1).comp h)
  have hv : ((Real.toNNReal (s : ℝ) : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ s.property.1
  have hint : integrableExpSet id (gaussianReal 0 (Real.toNNReal (s : ℝ))) = Set.univ :=
    Set.eq_univ_of_forall fun t ↦ integrable_exp_mul_gaussianReal t
  refine (TauCeti.Measure.ext_of_mgf (by rw [hint, interior_univ]; trivial)
    (Filter.Eventually.of_forall fun t ↦ ?_)).symm
  have hexp : ∫⁻ p, ENNReal.ofReal (Real.exp (t * (p.1 s 0 - p.1 s 1))) ∂R =
      ENNReal.ofReal (Real.exp (s * t ^ 2 / 2)) := by
    have h1 := lintegral_likelihoodAt_unit hR ![t, -t] s
    have h2 : ∫⁻ p, ENNReal.ofReal (Real.exp (t * (p.1 s 0 - p.1 s 1))) ∂R =
        ∫⁻ p, ENNReal.ofReal (Real.exp (s * t ^ 2 / 2)) *
          ENNReal.ofReal (likelihoodAt ![t, -t] s p) ∂R := by
      refine lintegral_congr_ae (hR.ae_mem.mono fun p hp ↦ ?_)
      have h3 := hp.2.2.2 s
      rw [Fin.sum_univ_two] at h3
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), likelihoodAt, ← Real.exp_add]
      congr 2
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← h3]
      ring
    rw [h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one]
  rw [mgf_id_map hX.aemeasurable, mgf_id_gaussianReal, hv, mgf,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
      (Real.measurable_exp.comp (hX.const_mul t)).aestronglyMeasurable, hexp,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  simp

/-- `E_R |M(s)| = √s E|𝒩(0, 1)|`. -/
lemma integral_abs_sub {R : Measure (Omega (Fin 2))} (hR : IsLimitPolicy (Fin 2) R) (s : I) :
    Integrable (fun p ↦ |p.1 s 0 - p.1 s 1|) R ∧
      ∫ p, |p.1 s 0 - p.1 s 1| ∂R = √(s : ℝ) * ∫ x, |x| ∂gaussianReal 0 1 := by
  have hX : Measurable fun p : Omega (Fin 2) ↦ p.1 s 0 - p.1 s 1 := by
    have h := (measurable_coord (Fin 2) s).fst
    exact ((measurable_pi_apply 0).comp h).sub ((measurable_pi_apply 1).comp h)
  have hlaw := map_sub_eq_gaussianReal hR s
  have hscale : gaussianReal 0 (Real.toNNReal (s : ℝ)) =
      (gaussianReal 0 1).map (√(s : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt s.property.1, s.property.1]
  constructor
  · have h1 : Integrable (fun x : ℝ ↦ |x|) (R.map fun p ↦ p.1 s 0 - p.1 s 1) := by
      rw [hlaw]
      exact (memLp_id_gaussianReal 1).integrable le_rfl |>.abs
    exact h1.comp_measurable hX
  · rw [← integral_map (φ := fun p : Omega (Fin 2) ↦ p.1 s 0 - p.1 s 1) (f := fun x ↦ |x|)
      hX.aemeasurable (by fun_prop), hlaw, hscale, integral_map (by fun_prop) (by fun_prop)]
    simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), integral_const_mul]

/-- The function `p ↦ ∫_0^r |M(s)| ds` is integrable, and its mean is the same for all the limit
policies. -/
lemma integral_integral_abs_sub {R : Measure (Omega (Fin 2))} (hR : IsLimitPolicy (Fin 2) R)
    (r : I) :
    Integrable (fun p ↦ ∫ s in Set.Ioc 0 r, |p.1 s 0 - p.1 s 1|) R ∧
      ∫ p : Omega (Fin 2), (∫ s in Set.Ioc 0 r, |p.1 s 0 - p.1 s 1|) ∂R =
        ∫ s : I in Set.Ioc 0 r, √(s : ℝ) * ∫ x, |x| ∂gaussianReal 0 1 := by
  have := hR.isProbabilityMeasure
  have hcont : Continuous fun q : I × Omega (Fin 2) ↦ |q.2.1 q.1 0 - q.2.1 q.1 1| := by
    have h : Continuous fun q : I × Omega (Fin 2) ↦ q.2.1 q.1 :=
      continuous_eval.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
    exact (((continuous_apply 0).comp h).sub ((continuous_apply 1).comp h)).abs
  have hint : Integrable (fun q : I × Omega (Fin 2) ↦ |q.2.1 q.1 0 - q.2.1 q.1 1|)
      ((volume.restrict (Set.Ioc 0 r)).prod R) := by
    refine (integrable_prod_iff hcont.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun s ↦ (integral_abs_sub hR s).1, ?_⟩
    simp only [Real.norm_eq_abs, abs_abs, (integral_abs_sub hR _).2]
    refine ((Continuous.integrableOn_Icc (a := (0 : I)) (b := 1) ?_).mono_set
      fun s _ ↦ ⟨s.property.1, s.property.2⟩)
    fun_prop
  refine ⟨hint.integral_prod_right, ?_⟩
  rw [integral_integral_swap (f := fun (p : Omega (Fin 2)) (s : I) ↦ |p.1 s 0 - p.1 s 1|) hint.swap]
  simp only [(integral_abs_sub hR _).2]

/-- The integrand of the payoff for `v = (1, -1)`. -/
lemma sum_integral_inner (p : Omega (Fin 2)) (r : I) :
    ∑ j, ∫ s in Set.Ioc 0 r, ⟪∑ l, p.1 s l • (![1, -1] : Fin 2 → ℝ) l, (![1, -1] : Fin 2 → ℝ) j⟫
        ∂clockMeasure p.2 j =
      ∫ s in Set.Ioc 0 r, (p.1 s 0 - p.1 s 1) ∂clockMeasure p.2 0 +
        ∫ s in Set.Ioc 0 r, -(p.1 s 0 - p.1 s 1) ∂clockMeasure p.2 1 := by
  simp [Fin.sum_univ_two, sub_eq_add_neg]

/-- `∫_0^r |M| dω_0 + ∫_0^r |M| dω_1 = ∫_0^r |M(s)| ds`. -/
lemma integral_abs_clock {p : Omega (Fin 2)} (hp : p.2 ∈ allocations (Fin 2)) (r : I) :
    (∀ j, ∀ f : I → ℝ, Continuous f → IntegrableOn f (Set.Ioc 0 r) (clockMeasure p.2 j)) ∧
    ∫ s in Set.Ioc 0 r, |p.1 s 0 - p.1 s 1| ∂clockMeasure p.2 0 +
        ∫ s in Set.Ioc 0 r, |p.1 s 0 - p.1 s 1| ∂clockMeasure p.2 1 =
      ∫ s in Set.Ioc 0 r, |p.1 s 0 - p.1 s 1| := by
  have hfin : ∀ j, IsFiniteMeasure (clockMeasure p.2 j) := fun j ↦ ⟨by
    have hI : (Set.univ : Set I) = Set.Icc 0 1 :=
      (Set.eq_univ_of_forall (s := Set.Icc (0 : I) 1)
        fun _ ↦ ⟨unitInterval.nonneg', unitInterval.le_one'⟩).symm
    rw [hI, clockMeasure_Icc (hp.1 j)]
    exact ENNReal.ofReal_lt_top⟩
  have hint : ∀ j, ∀ f : I → ℝ, Continuous f →
      IntegrableOn f (Set.Ioc 0 r) (clockMeasure p.2 j) := fun j f hf ↦
    (hf.integrableOn_Icc (a := 0) (b := r)).mono_set Set.Ioc_subset_Icc_self
  have hM : Continuous fun s ↦ |p.1 s 0 - p.1 s 1| := by fun_prop
  refine ⟨hint, ?_⟩
  rw [← integral_add_measure (hint 0 _ hM) (hint 1 _ hM), ← Measure.restrict_add,
    ← Fin.sum_univ_two (clockMeasure p.2), sum_clockMeasure hp]

/-- **The bound of the payoff**, for two arms and `v = (1, -1)`:
`Γ_r(R) ≤ E_R[∫_0^r |M(s)| ds]`. -/
lemma localPayoff_le_integral_abs {R : Measure (Omega (Fin 2))} (hR : IsLimitPolicy (Fin 2) R)
    (r : I) : localPayoff ![(1 : ℝ), -1] r R ≤
      ∫ p : Omega (Fin 2), (∫ s in Set.Ioc 0 r, |p.1 s 0 - p.1 s 1|) ∂R := by
  have hG := (integral_integral_abs_sub hR r).1
  rw [localPayoff]
  simp only [sum_integral_inner]
  by_cases h : Integrable (fun p : Omega (Fin 2) ↦
      ∫ s in Set.Ioc 0 r, (p.1 s 0 - p.1 s 1) ∂clockMeasure p.2 0 +
        ∫ s in Set.Ioc 0 r, -(p.1 s 0 - p.1 s 1) ∂clockMeasure p.2 1) R
  · refine integral_mono_ae h hG (hR.ae_mem.mono fun p hp ↦ ?_)
    obtain ⟨hint, habs⟩ := integral_abs_clock hp.2 r
    dsimp only
    rw [← habs]
    exact add_le_add
      (integral_mono (hint 0 _ (by fun_prop)) (hint 0 _ (by fun_prop)) fun s ↦ le_abs_self _)
      (integral_mono (hint 1 _ (by fun_prop)) (hint 1 _ (by fun_prop)) fun s ↦ neg_le_abs _)
  · rw [integral_undef h]
    exact integral_nonneg fun p ↦ integral_nonneg fun s ↦ abs_nonneg _

/-- While an arm is behind, its clock does not run: the times at which it is behind are null for the
measure of its clock. -/
lemma clockMeasure_behind {p : Omega (Fin 2)} (hp : p.2 ∈ allocations (Fin 2)) {k k' : Fin 2}
    (h : ∀ a b : I, a ≤ b → (∀ s ∈ Set.Icc a b, p.1 s k < p.1 s k') → p.2 a k = p.2 b k) :
    clockMeasure p.2 k {s | p.1 s k < p.1 s k'} = 0 := by
  have hopen : IsOpen {s | p.1 s k < p.1 s k'} := isOpen_lt (by fun_prop) (by fun_prop)
  refine measure_null_of_locally_null _ fun s hs ↦ ?_
  obtain ⟨a, b, hsab, hnhds, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hopen.mem_nhds hs)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hnhds, ?_⟩
  rw [clockMeasure_Icc (hp.1 k), h a b (hsab.1.trans hsab.2) hsub, sub_self, ENNReal.ofReal_zero]

/-- For `v = (1, -1)` and `w = (1/2, 1/2)`, the arm in front is on its leg. -/
lemma mem_spiderLeg_of_le {x : Fin 2 → ℝ} {k k' : Fin 2} (hkk : k ≠ k') (hx : x k' ≤ x k) :
    x ∈ spiderLeg ![(1 : ℝ), -1] (fun _ ↦ 1 / 2) k := by
  have hinner : ∀ k l : Fin 2,
      0 ≤ ⟪(![(1 : ℝ), -1] : Fin 2 → ℝ) k - (![(1 : ℝ), -1] : Fin 2 → ℝ) l,
        (![(1 : ℝ), -1] : Fin 2 → ℝ) k⟫ := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨-2 * x k', x k - x k', funext fun l ↦ ?_, fun l ↦
    mul_nonneg (sub_nonneg.2 hx) (hinner k l)⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne l k with rfl | hl
  · rw [Pi.single_eq_same]; ring
  · obtain rfl : l = k' := by omega
    rw [Pi.single_eq_of_ne hl]; ring

/-- **Known case and exclusion**: for `v = (1, -1)` and `w = (1/2, 1/2)`, the leg of an arm is the
set of the rewards for which it is not behind. -/
lemma mem_spiderLeg_iff {x : Fin 2 → ℝ} {k k' : Fin 2} (hkk : k ≠ k') :
    x ∈ spiderLeg ![(1 : ℝ), -1] (fun _ ↦ 1 / 2) k ↔ x k' ≤ x k := by
  refine ⟨?_, mem_spiderLeg_of_le hkk⟩
  rintro ⟨L, p, rfl, h⟩
  have h2 : ⟪(![(1 : ℝ), -1] : Fin 2 → ℝ) k - (![(1 : ℝ), -1] : Fin 2 → ℝ) k',
      (![(1 : ℝ), -1] : Fin 2 → ℝ) k⟫ = 2 := by
    fin_cases k <;> fin_cases k' <;> first | exact absurd rfl hkk | norm_num
  have hp := h k'
  rw [h2] at hp
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne hkk.symm]
  linarith

/-- An arm in front at a time of an interval on which the two rewards differ is in front on the
whole interval. -/
lemma lt_of_ordConnected {x : C(I, Fin 2 → ℝ)} {A : Set I} (hA : A.OrdConnected) {k k' : Fin 2}
    (hne : ∀ s ∈ A, x s k' ≠ x s k) {s₀ : I} (hs₀ : s₀ ∈ A) (h0 : x s₀ k' < x s₀ k) :
    ∀ s ∈ A, x s k' < x s k := fun s hs ↦ by
  by_contra! hle
  have hproj : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  have h1 : Continuous fun t : ℝ ↦ x (Set.projIcc 0 1 zero_le_one t) k' :=
    (continuous_apply k').comp (x.continuous.comp hproj)
  have h2 : Continuous fun t : ℝ ↦ x (Set.projIcc 0 1 zero_le_one t) k :=
    (continuous_apply k).comp (x.continuous.comp hproj)
  obtain ⟨t, ht, h⟩ := (isPreconnected_uIcc (a := (s₀ : ℝ)) (b := s)).intermediate_value₂
    Set.left_mem_uIcc Set.right_mem_uIcc h1.continuousOn h2.continuousOn
    (by simpa only [Set.projIcc_val] using h0.le) (by simpa only [Set.projIcc_val] using hle)
  have htI : t ∈ Set.Icc (0 : ℝ) 1 :=
    Set.ordConnected_Icc.uIcc_subset s₀.property s.property ht
  rw [Set.projIcc_of_mem zero_le_one htI] at h
  refine hne ⟨t, htI⟩ (hA.uIcc_subset hs₀ hs ?_) h
  rcases Set.mem_uIcc.1 ht with ht | ht
  · exact Set.mem_uIcc.2 (Or.inl ht)
  · exact Set.mem_uIcc.2 (Or.inr ht)

/-- A limit policy that follows the leader is a spider, for `v = (1, -1)` and `w = (1/2, 1/2)`. -/
lemma isSpider_leader {R : Measure (Omega (Fin 2))} (hR : IsLimitPolicy (Fin 2) R)
    (hlead : ∀ᵐ p ∂R, ∀ k k' : Fin 2, k ≠ k' → ∀ a b : I, a ≤ b →
      (∀ s ∈ Set.Icc a b, p.1 s k < p.1 s k') → p.1 a k = p.1 b k ∧ p.2 a k = p.2 b k) :
    IsSpider ![(1 : ℝ), -1] (fun _ ↦ 1 / 2) R := by
  refine ⟨hR, Filter.Eventually.of_forall fun p s ↦ ?_, hlead.mono fun p hp A hA hw ↦ ?_⟩
  · rcases le_total (p.1 s 1) (p.1 s 0) with h | h
    · exact ⟨0, mem_spiderLeg_of_le (by decide) h⟩
    · exact ⟨1, mem_spiderLeg_of_le (by decide) h⟩
  have hne : ∀ k k' : Fin 2, k ≠ k' → ∀ s ∈ A, p.1 s k' ≠ p.1 s k := fun k k' hkk s hs h0 ↦
    hw s hs (Submodule.mem_span_singleton.2 ⟨2 * p.1 s k, funext fun l ↦ by
      have : p.1 s l = p.1 s k := by
        rcases eq_or_ne l k with rfl | hl
        · rfl
        · obtain rfl : l = k' := by omega
          exact h0
      simp only [Pi.smul_apply, smul_eq_mul, this]
      ring⟩)
  rcases A.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨0, by simp, by simp⟩
  have hconst : ∀ k k' : Fin 2, k ≠ k' → p.1 s₀ k' < p.1 s₀ k →
      ∃ j, (∀ s ∈ A, p.1 s ∈ spiderLeg ![(1 : ℝ), -1] (fun _ ↦ 1 / 2) j) ∧
        ∀ l ≠ j, ∀ s ∈ A, ∀ t ∈ A, p.1 s l = p.1 t l := fun k k' hkk h0 ↦ by
    have hs := lt_of_ordConnected hA (hne k k' hkk) hs₀ h0
    refine ⟨k, fun s hsA ↦ mem_spiderLeg_of_le hkk (hs s hsA).le, fun l hl s hsA t htA ↦ ?_⟩
    obtain rfl : l = k' := by omega
    rcases le_total s t with hst | hst
    · exact (hp l k hl s t hst fun u hu ↦ hs u (hA.out hsA htA hu)).1
    · exact (hp l k hl t s hst fun u hu ↦ hs u (hA.out htA hsA hu)).1.symm
  rcases lt_or_gt_of_ne (hne 1 0 (by decide) s₀ hs₀) with h | h
  · exact hconst 1 0 (by decide) h
  · exact hconst 0 1 (by decide) h

/-- The payoff of a limit policy that follows the leader reaches the bound:
`Γ_r(R) = E_R[∫_0^r |M(s)| ds]`. -/
lemma localPayoff_leader {R : Measure (Omega (Fin 2))} (hR : IsLimitPolicy (Fin 2) R)
    (hlead : ∀ᵐ p ∂R, ∀ k k' : Fin 2, k ≠ k' → ∀ a b : I, a ≤ b →
      (∀ s ∈ Set.Icc a b, p.1 s k < p.1 s k') → p.1 a k = p.1 b k ∧ p.2 a k = p.2 b k) (r : I) :
    localPayoff ![(1 : ℝ), -1] r R =
      ∫ p : Omega (Fin 2), (∫ s in Set.Ioc 0 r, |p.1 s 0 - p.1 s 1|) ∂R := by
  rw [localPayoff]
  simp only [sum_integral_inner]
  refine integral_congr_ae ?_
  filter_upwards [hR.ae_mem, hlead] with p hp hl
  obtain ⟨-, habs⟩ := integral_abs_clock hp.2 r
  have h0 := clockMeasure_behind hp.2 (k := 0) (k' := 1) fun a b hab h ↦
    (hl 0 1 (by decide) a b hab h).2
  have h1 := clockMeasure_behind hp.2 (k := 1) (k' := 0) fun a b hab h ↦
    (hl 1 0 (by decide) a b hab h).2
  rw [← habs]
  congr 1
  · refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with s hs
    exact (abs_of_nonneg (sub_nonneg.2 (not_lt.1 hs))).symm
  · refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with s hs
    exact (abs_of_nonpos (sub_nonpos.2 (not_lt.1 hs))).symm

/-- **Witness** [INC-P017, Definitions `def:local` and `def:spider`]: for two arms, `v = (1, -1)`
and `w = (1/2, 1/2)`, the policy that follows the leader is a spider, and its payoff is maximal at
every horizon. -/
lemma exists_isSpider_optimal :
    AffineIndependent ℝ ![(1 : ℝ), -1] ∧ IsLocalWeights ![(1 : ℝ), -1] (fun _ ↦ 1 / 2) ∧
      (∀ j : Fin 2, (fun _ ↦ 1 / 2 : Fin 2 → ℝ) ≠ Pi.single j 1) ∧
      ∃ R : Measure (Omega (Fin 2)), IsSpider ![(1 : ℝ), -1] (fun _ ↦ 1 / 2) R ∧
        ∀ r R', IsLimitPolicy (Fin 2) R' →
          localPayoff ![(1 : ℝ), -1] r R' ≤ localPayoff ![(1 : ℝ), -1] r R := by
  refine ⟨affineIndependent_of_ne ℝ (by norm_num), ⟨by simp, fun w' _ ↦ ?_⟩, fun j hj ↦ ?_, ?_⟩
  · have : ∑ j : Fin 2, (1 / 2 : ℝ) • (![(1 : ℝ), -1] : Fin 2 → ℝ) j = 0 := by
      simp [Fin.sum_univ_two]
    rw [this, norm_zero]
    exact norm_nonneg _
  · have := congrFun hj j
    norm_num at this
  obtain ⟨R, hR, hlead⟩ := exists_isLimitPolicy_leader
  refine ⟨R, isSpider_leader hR hlead,
    fun r R' hR' ↦ (localPayoff_le_integral_abs hR' r).trans_eq ?_⟩
  rw [(integral_integral_abs_sub hR' r).2, ← (integral_integral_abs_sub hR r).2,
    localPayoff_leader hR hlead]

end Incognita.P017
