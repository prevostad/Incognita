/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.ConstantContinuity
public import Incognita.P013.Gain
public import Incognita.P013.RefinedUpperBound
public import Incognita.P016.CappedExplore
public import Incognita.P016.LearnerRate
public import Incognita.TransferBandits.UnitStacks

/-! # P016, prop:peek: the stopping property is needed

Proof of `Incognita.Statements.P016.stopping_property_needed` [INC-P016, Proposition `prop:peek`].
As in the paper, the size of the source `k` is `n_T² + ⌊n_T m̄_k⌋`, with `m̄_k` the mean of the
first `T` values of its stack and `n_T → ∞` slowly: it encodes `m̄_k`, hence the mean of `ν'_k`,
up to `1/n_T`, and it depends on values that are not kept. The learner reads in it the cap
`(N'_k - n_T² + 2)/n_T + L_k`, slightly above `m(ν'_k) + L_k`.

The statement asks only that a learner exists: it is here that of
`Incognita.P016.exists_cappedExplore` for these caps, instead of the capped UCB index of the paper.

* `lt_cap_of_abs_lt`, `cap_lt_of_abs_lt`: the decoding [INC-P016, proof of `prop:peek`, Step 1].
* `mul_measure_le_abs_mean_sub_le_one`: the probability that it fails.
* `unitArmConstant_zero_eq`, `tendsto_unitArmConstant`: the constant [idem, Step 4].
* `not_isUnitSizeRule_of_mean`: the sizes are not size rules [idem, Step 5].
* `stopping_property_needed`: the proposition.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Learning
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P016

/-! ### The decoding of the source means -/

/-- If `x` is within `1/h` of `y`, the decoded value `(⌊h x⌋ + 2)/h` is above `y`. -/
lemma lt_cap_of_abs_lt {h x y : ℝ} (hh : 0 < h) (hxy : |x - y| < 1 / h) :
    y < ((⌊h * x⌋₊ : ℝ) + 2) / h := by
  have h1 := (abs_lt.1 hxy).1
  have h2 := Nat.lt_floor_add_one (h * x)
  have h3 : h * (1 / h) = 1 := by field_simp
  rw [lt_div_iff₀ hh]
  nlinarith [mul_lt_mul_of_pos_left h1 hh]

/-- If `x` is within `1/h` of `y ≥ 0`, the decoded value `(⌊h x⌋ + 2)/h` is at most `y + 3/h`. -/
lemma cap_lt_of_abs_lt {h x y : ℝ} (hh : 0 < h) (hy : 0 ≤ y) (hxy : |x - y| < 1 / h) :
    ((⌊h * x⌋₊ : ℝ) + 2) / h ≤ y + 3 / h := by
  have h1 := (abs_lt.1 hxy).2
  have h3 : h * (1 / h) = 1 := by field_simp
  have h2 : (⌊h * x⌋₊ : ℝ) ≤ h * y + 1 := by
    rcases le_total 0 (h * x) with h0 | h0
    · refine (Nat.floor_le h0).trans ?_
      nlinarith [mul_lt_mul_of_pos_left h1 hh]
    · rw [Nat.floor_of_nonpos h0, Nat.cast_zero]
      positivity
  rw [div_le_iff₀ hh, add_mul, div_mul_cancel₀ _ hh.ne']
  linarith

section Source

variable {α : Type*} [MeasurableSpace α] {ν' : Kernel α ℝ}

/-- Hoeffding's inequality for the mean of the first `T` values of a source stack, at the precision
`1/h` with `h² log T ≤ T`. -/
lemma mul_measure_le_abs_mean_sub_le_one (hν' : ν' ∈ unitBandits α) (k : α) {T : ℕ} (hT : 2 ≤ T)
    {h : ℝ} (hh : 0 < h) (hhT : h ^ 2 * Real.log T ≤ T) :
    T * sourceMeasure ν' {ω | 1 / h ≤
      |(∑ j ∈ Finset.range T, ω.2 k j) / T - (ν' k)[id]|} ≤ 1 := by
  have hν'1 : IsMarkovKernel ν' := hν'.1
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hlaw : ∀ j, MeasurePreserving (fun ω : SourceSpace α ↦ ω.2 k j) (sourceMeasure ν') (ν' k) :=
    fun j ↦ ⟨by fun_prop, map_eval_sourceMeasure ν' k j⟩
  have hH := measure_mul_le_abs_sum_range_sub_le (m := (ν' k)[id])
    (iIndepFun_stack_sourceMeasure ν' k)
    (fun j ↦ (hlaw j).measurable.aemeasurable)
    (fun j ↦ (hlaw j).quasiMeasurePreserving.ae (hν'.2 k))
    (fun j ↦ by
      rw [← (hlaw j).map_eq, integral_map (hlaw j).measurable.aemeasurable (by fun_prop)]
      rfl)
    (n := T) (by omega) (ρ := 1 / h) (by positivity)
  have he : Real.exp (-(2 * (1 / h) ^ 2)) ^ T ≤ 1 / (T : ℝ) ^ 2 := by
    rw [← Real.exp_natCast_mul, one_div ((T : ℝ) ^ 2), ← Real.exp_log (pow_pos hT0 2),
      ← Real.exp_neg, Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have : Real.log T ≤ T * (1 / h) ^ 2 := by
      rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    push_cast
    linarith
  refine (mul_le_mul_right ((measure_mono fun ω hω ↦ ?_).trans hH) _).trans ?_
  · have hs : (∑ j ∈ Finset.range T, ω.2 k j) / T - (ν' k)[id] =
        (∑ j ∈ Finset.range T, (ω.2 k j - (ν' k)[id])) / T := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    change 1 / h ≤ _ at hω
    rwa [hs, abs_div, abs_of_pos hT0, le_div_iff₀' hT0] at hω
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hT0.le, ENNReal.ofReal_le_one]
    calc (T : ℝ) * (2 * Real.exp (-(2 * (1 / h) ^ 2)) ^ T) ≤ T * (2 * (1 / (T : ℝ) ^ 2)) := by
          gcongr
      _ = 2 / T := by field_simp
      _ ≤ 1 := (div_le_one hT0).2 hT2

end Source

/-! ### The sizes are not size rules -/

/-- [INC-P016, proof of Proposition `prop:peek`, Step 5] The size `h² + ⌊h m̄_k⌋`, with `m̄_k` the
mean of the first `T ≥ 2 h²` values of the stack of `k`, is not a size rule: when all the values are
`0` the sizes are `h²`, and they change when the values that are not kept become `1`. -/
lemma not_isUnitSizeRule_of_mean {α : Type*} [Nonempty α] {h T : ℕ} (hh : 2 ≤ h)
    (hT : 2 * h ^ 2 ≤ T) :
    ¬ IsUnitSizeRule fun (ω : unitSourceSpace α) (k : α) ↦
      h ^ 2 + ⌊(h : ℝ) * ((∑ j ∈ Finset.range T, (ω : SourceSpace α).2 k j) / T)⌋₊ := by
  intro hN
  obtain ⟨B, ⟨C, -, hC⟩, hB⟩ := hN.measurableSet_eq fun _ ↦ h ^ 2
  have hT0 : (0 : ℝ) < T := by
    have : 0 < T := lt_of_lt_of_le (by positivity) hT
    exact_mod_cast this
  let ω₀ : unitSourceSpace α := ⟨(fun _ ↦ 0, fun _ _ ↦ 0), fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  let ω₁ : unitSourceSpace α := ⟨(fun _ ↦ 0, fun _ j ↦ if j < h ^ 2 then 0 else 1), fun _ j ↦ by
    dsimp only
    split_ifs <;> simp⟩
  -- the two points have the same values in the box
  have hbox : boxRestrict (fun _ : α ↦ h ^ 2) (ω₀ : SourceSpace α) = boxRestrict _ ω₁ := by
    refine Prod.ext rfl (funext fun a ↦ funext fun j ↦ ?_)
    change (0 : ℝ) = if (j : ℕ) < h ^ 2 then 0 else 1
    rw [ite_eq_left j.isLt]
  have h0 : ω₀ ∈ Subtype.val ⁻¹' B := by
    rw [hB]
    funext a
    simp [ω₀]
  have h1 : ω₁ ∈ Subtype.val ⁻¹' B := by
    rw [← hC] at h0 ⊢
    change boxRestrict _ (ω₁ : SourceSpace α) ∈ C
    rw [← hbox]
    exact h0
  rw [hB] at h1
  have h2 := congrFun h1 (Classical.arbitrary α)
  change h ^ 2 + ⌊(h : ℝ) * ((∑ j ∈ Finset.range T, if j < h ^ 2 then (0 : ℝ) else 1) / T)⌋₊ =
    h ^ 2 at h2
  -- the mean of the second point is at least `1/2`
  have hsum : (T : ℝ) - h ^ 2 ≤ ∑ j ∈ Finset.range T, if j < h ^ 2 then (0 : ℝ) else 1 := by
    calc (T : ℝ) - h ^ 2 = ∑ j ∈ Finset.range T, (1 : ℝ) - ∑ j ∈ Finset.range (h ^ 2), (1 : ℝ) := by
          simp
      _ = ∑ j ∈ Finset.Ico (h ^ 2) T, (1 : ℝ) := by
          rw [Finset.sum_Ico_eq_sub _ (by omega)]
      _ = ∑ j ∈ Finset.Ico (h ^ 2) T, if j < h ^ 2 then (0 : ℝ) else 1 :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hj).1)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
          fun j _ _ ↦ by split_ifs <;> simp
  have hT' : 2 * (h : ℝ) ^ 2 ≤ T := by exact_mod_cast hT
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hm : 1 / 2 ≤ (∑ j ∈ Finset.range T, if j < h ^ 2 then (0 : ℝ) else 1) / T := by
    rw [le_div_iff₀ hT0]
    linarith
  have h3 : 1 ≤ ⌊(h : ℝ) * ((∑ j ∈ Finset.range T, if j < h ^ 2 then (0 : ℝ) else 1) / T)⌋₊ :=
    Nat.one_le_floor_iff _ |>.2 (by nlinarith)
  omega

/-! ### The constant -/

section Constant

variable {α : Type*} [MeasurableSpace α] {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {ν ν' : Kernel α ℝ} {a : α}

/-- For `μ⋆ = 1` the constant of a suboptimal arm is `0`. -/
lemma unitArmConstant_eq_zero (hν : ν ∈ unitBandits α) (ha : (ν a)[id] < bestMean ν)
    (h1 : bestMean ν = 1) (c : ℝ) : unitArmConstant 𝓕 L ν ν' a c = 0 := by
  have hν1 : IsMarkovKernel ν := hν.1
  refine le_antisymm (le_of_forall_pos_le_add fun x hx ↦ ?_)
    (Real.sInf_nonneg fun _ h ↦ h.1.le)
  rw [zero_add]
  refine P013.unitDriftConstant_le hx (le_iInf₂ fun p hp ↦ ?_)
  have h : klDiv (ν a) p.1 = ∞ := top_le_iff.1 (by
    rw [← P013.kInfUpper_one_eq_top (P := ⟨ν a, inferInstance⟩) (h1 ▸ ha)]
    exact kInfUpper_le hp.1 (h1 ▸ hp.2.2.1))
  rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hx).ne', top_add]
  exact le_top

/-- [INC-P013, Proposition `prop:gain`(a)] `D_a(0) = 1/𝒦_inf(ν_a, μ⋆)`, also when `μ⋆ = 1`. -/
lemma unitArmConstant_zero_eq (h𝓕 : 𝓕 ∈ unitDistanceClasses) (hL : 0 < L a)
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) (ha : (ν a)[id] < bestMean ν)
    {P : ProbabilityMeasure ℝ} (hP : (P : Measure ℝ) = ν a) :
    ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a 0) =
      (kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν))⁻¹ := by
  have hν'1 : IsMarkovKernel ν' := hν'.1
  have : Nonempty α := ⟨a⟩
  have hPm : P ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hP ▸ hν.2 a)
  rw [← hP] at ha
  rcases (P008.bestMean_le_one hν).lt_or_eq with hμ | hμ
  · obtain ⟨Q, hQ, hQμ, hQK⟩ := P013.exists_klDiv_eq_kInfUpper P hμ.le
    have h := (P013.gain_criterion h𝓕 hL hPm (P' := ⟨ν' a, inferInstance⟩)
      (mem_unitIntervalLaws_iff.2 (hν'.2 a)) ha hμ rfl hQ hQμ hQK).2.2
    rw [unitArmConstant, ← hP]
    refine (congrArg ENNReal.ofReal h).trans ?_
    have hpos := P013.kInfUpper_unitIntervalLaws_pos hPm ha hμ.le
    have htop := P013.kInfUpper_unitIntervalLaws_lt_top hPm hμ
    rw [one_div, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hpos.ne' htop.ne),
      ENNReal.ofReal_toReal htop.ne]
  · rw [unitArmConstant_eq_zero hν (hP ▸ ha) hμ, hμ, P013.kInfUpper_one_eq_top (hμ ▸ ha),
      ENNReal.inv_top, ENNReal.ofReal_zero]

/-- [INC-P013, Lemma `lem:D-cont`] `D_a(c_T) → D_a(0)` when `c_T ≥ 0` tends to `0`, also when
`μ⋆ = 1`. -/
lemma tendsto_unitArmConstant (h𝓕 : 𝓕 ∈ unitDistanceClasses) (hL : 0 < L a)
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) (ha : (ν a)[id] < bestMean ν)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (hc0 : ∀ T, 0 ≤ c T) :
    Tendsto (fun T ↦ unitArmConstant 𝓕 L ν ν' a (c T)) atTop
      (𝓝 (unitArmConstant 𝓕 L ν ν' a 0)) := by
  have hν1 : IsMarkovKernel ν := hν.1
  have hν'1 : IsMarkovKernel ν' := hν'.1
  have : Nonempty α := ⟨a⟩
  rcases (P008.bestMean_le_one hν).lt_or_eq with hμ | hμ
  · have h := (P013.constant_continuous h𝓕 hL (P := ⟨ν a, inferInstance⟩)
      (P' := ⟨ν' a, inferInstance⟩) (mem_unitIntervalLaws_iff.2 (hν.2 a))
      (mem_unitIntervalLaws_iff.2 (hν'.2 a)) ha hμ).1 0 Set.self_mem_Ici
    exact h.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hc, .of_forall hc0⟩)
  · simp only [unitArmConstant_eq_zero hν ha hμ]
    exact tendsto_const_nhds

end Constant

/-- [INC-P016, Proposition `prop:peek`] For sizes `o(log T)` that depend on source values the
learner does not see, a learner consistent on `Θ` under this strategy pulls every suboptimal arm
with `m(ν'_a) + L_a < μ⋆` a bounded number of times, although `D_a(N'_a(T)/log T)` tends to
`D_a(0) = 1/𝒦_inf(ν_a, μ⋆)`. -/
theorem stopping_property_needed {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) :
    ∃ (ρ : ℕ → SourceSpace α → α → ℕ) (π : ℕ → PriorDataAlgorithm (Source α) α),
      (∀ T, Measurable (ρ T)) ∧
      (¬ ∀ T, 1 ≤ T → IsUnitSizeRule fun ω : unitSourceSpace α ↦ ρ T ω) ∧
      IsConsistentUnder (unitClosedDriftClass 𝓕 L) ρ π ∧
      (∀ k, TendstoUniformlyOn (fun (T : ℕ) ω ↦ (ρ T ω k : ℝ) / Real.log T) (fun _ ↦ 0) atTop
        (unitSourceSpace α)) ∧
      ∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ unitClosedDriftClass 𝓕 L →
        ∀ a, (ν a)[id] < bestMean ν → (ν' a)[id] + L a < bestMean ν →
          (⨆ T : ℕ, ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) < ∞ ∧
          (∀ ω ∈ unitSourceSpace α, Tendsto (fun T : ℕ ↦
            unitArmConstant 𝓕 L ν ν' a (ρ T ω a / Real.log T)) atTop
              (𝓝 (unitArmConstant 𝓕 L ν ν' a 0))) ∧
          ∀ P : ProbabilityMeasure ℝ, (P : Measure ℝ) = ν a →
            ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a 0) =
              (kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
                (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν))⁻¹ := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have hTr : Tendsto (fun T : ℕ ↦ (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop := Real.tendsto_log_atTop.comp hTr
  -- the precision `h T = n_T`, with `2 n_T³ ≤ log T` for large `T`
  obtain ⟨g, -, hgt, hgp⟩ := exists_monotone_tendsto_eventually fun i : ℕ ↦
    hlog.eventually_ge_atTop (2 * ((i : ℝ) + 2) ^ 3)
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℕ, ∀ T, h T = g T + 2 := ⟨_, fun _ ↦ rfl⟩
  have hh2 : ∀ T, 2 ≤ h T := fun T ↦ by rw [hh]; omega
  have hh2r : ∀ T, (2 : ℝ) ≤ h T := fun T ↦ by exact_mod_cast hh2 T
  have hh0 : ∀ T, (0 : ℝ) < h T := fun T ↦ by linarith [hh2r T]
  have hhp : ∀ᶠ T : ℕ in atTop, 2 * (h T : ℝ) ^ 3 ≤ Real.log T := by
    filter_upwards [hgp] with T hT
    rw [hh]
    exact_mod_cast hT
  have hhr : Tendsto (fun T ↦ (h T : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun T ↦ ?_) hgt)
    rw [hh]
    omega
  -- the sizes
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → SourceSpace α → α → ℕ, ∀ T ω k, ρ T ω k =
      h T ^ 2 + ⌊(h T : ℝ) * ((∑ j ∈ Finset.range T, ω.2 k j) / T)⌋₊ := ⟨_, fun _ _ _ ↦ rfl⟩
  have hρm : ∀ T, Measurable (ρ T) := fun T ↦ by
    refine measurable_pi_iff.2 fun k ↦ ?_
    simp only [hρ]
    exact measurable_const.add (Nat.measurable_floor.comp (by fun_prop))
  -- the learner
  choose π f hfm hπ hf using fun T : ℕ ↦ exists_cappedExplore (α := α)
    (cap := fun s k ↦ ((sourceCount k s : ℝ) - (h T : ℝ) ^ 2 + 2) / h T + L k)
    (fun k ↦ by
      have : Measurable fun s : Source α ↦ (sourceCount k s : ℝ) :=
        measurable_from_nat.comp (show Measurable fun s : Source α ↦ s.1 k by fun_prop)
      fun_prop) (⌈Real.log T ^ 2⌉₊ + 1) 0
  have hcap : ∀ T ω k, ((sourceCount k (sourceData (ρ T) ω) : ℝ) - (h T : ℝ) ^ 2 + 2) / h T + L k =
      ((⌊(h T : ℝ) * ((∑ j ∈ Finset.range T, ω.2 k j) / T)⌋₊ : ℝ) + 2) / h T + L k := by
    intro T ω k
    change ((ρ T ω k : ℝ) - _ + 2) / _ + _ = _
    rw [hρ]
    push_cast
    ring
  have hunif : ∀ k, TendstoUniformlyOn (fun (T : ℕ) ω ↦ (ρ T ω k : ℝ) / Real.log T) (fun _ ↦ 0)
      atTop (unitSourceSpace α) := by
    intro k
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [hhp, hhr.eventually_gt_atTop (1 / ε), eventually_ge_atTop 1]
      with T h1 h2 hT ω hω
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    have hl : 0 < Real.log T := lt_of_lt_of_le (by have := hh0 T; positivity) h1
    have hm0 : 0 ≤ (∑ j ∈ Finset.range T, ω.2 k j) / T :=
      div_nonneg (Finset.sum_nonneg fun j _ ↦ (hω k j).1) hT0.le
    have hm1 : (∑ j ∈ Finset.range T, ω.2 k j) / T ≤ 1 := by
      rw [div_le_one hT0]
      exact (Finset.sum_le_card_nsmul _ _ 1 fun j _ ↦ (hω k j).2).trans (by simp)
    have hfl := Nat.floor_le (mul_nonneg (hh0 T).le hm0)
    have hle : (ρ T ω k : ℝ) ≤ 2 * (h T : ℝ) ^ 2 := by
      rw [hρ]
      push_cast
      nlinarith [hh2r T, mul_le_mul_of_nonneg_left hm1 (hh0 T).le]
    rw [dist_zero_left, Real.norm_of_nonneg (by positivity), div_lt_iff₀ hl]
    rw [div_lt_iff₀ hε] at h2
    calc (ρ T ω k : ℝ) ≤ 2 * (h T : ℝ) ^ 2 * 1 := by rw [mul_one]; exact hle
      _ < 2 * (h T : ℝ) ^ 2 * (h T * ε) := by have := hh0 T; gcongr
      _ = ε * (2 * (h T : ℝ) ^ 3) := by ring
      _ ≤ ε * Real.log T := by gcongr
  -- the horizons where the source means are decoded
  have hlogT : ∀ᶠ T : ℕ in atTop, Real.log T ^ 2 ≤ T := by
    filter_upwards [(tendsto_log_sq_add_div_rpow 0 one_pos).eventually_le_const one_pos,
      eventually_ge_atTop 1] with T h1 hT
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    rwa [add_zero, Real.rpow_one, div_le_one hT0] at h1
  have hdec : ∀ᶠ T : ℕ in atTop, (h T : ℝ) ^ 2 * Real.log T ≤ T := by
    filter_upwards [hhp, hlogT, hlog.eventually_ge_atTop 0] with T h1 h2 h3
    have : (h T : ℝ) ^ 2 ≤ Real.log T := by nlinarith [hh2r T, sq_nonneg (h T : ℝ)]
    nlinarith
  have hgame : ∀ (ν ν' : Kernel α ℝ) [IsMarkovKernel ν] [IsMarkovKernel ν'] (T : ℕ),
      IsProbabilityMeasure (sourceGame ν' ρ ν (fun T ↦ (π T).toPriorData) T) := fun ν ν' _ _ T ↦ by
    unfold sourceGame
    infer_instance
  -- the cap of an optimal arm is above `μ⋆` when its source mean is decoded
  have hopt : ∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ unitClosedDriftClass 𝓕 L → ∀ i,
      (ν i)[id] = bestMean ν → ∀ v ≤ bestMean ν, ∀ T : ℕ,
      {ω | ((sourceCount i (sourceData (ρ T) ω) : ℝ) - (h T : ℝ) ^ 2 + 2) / h T + L i < v} ⊆
        {ω | 1 / (h T : ℝ) ≤ |(∑ j ∈ Finset.range T, ω.2 i j) / T - (ν' i)[id]|} := by
    intro ν ν' hνν' i hi v hv T ω hω
    have hν1 : IsMarkovKernel ν := hνν'.1.1
    have hν'1 : IsMarkovKernel ν' := hνν'.2.1.1
    by_contra hlt
    have h1 := lt_cap_of_abs_lt (hh0 T) (not_le.1 hlt)
    have h2 := (P013.abs_integral_id_sub_le_unitIpm h𝓕 (P := ⟨ν i, inferInstance⟩)
      (Q := ⟨ν' i, inferInstance⟩) (mem_unitIntervalLaws_iff.2 (hνν'.1.2 i))
      (mem_unitIntervalLaws_iff.2 (hνν'.2.1.2 i))).trans (hνν'.2.2 i)
    have h3 := (abs_le.1 h2).2
    simp only [ProbabilityMeasure.coe_mk] at h3
    rw [Set.mem_ofPred_eq, hcap] at hω
    linarith
  refine ⟨ρ, fun T ↦ (π T).toPriorData, hρm, fun hrule ↦ ?_, ?_, hunif,
    fun ν ν' hνν' a ha haL ↦ ⟨?_, fun ω hω ↦ ?_, fun P hP ↦
      unitArmConstant_zero_eq h𝓕 (hL a) hνν'.1 hνν'.2.1 ha hP⟩⟩
  · -- not size rules
    obtain ⟨T, h1, h2, h3⟩ := (hhp.and ((eventually_ge_atTop 1).and hlogT)).exists
    have hlT : Real.log T ≤ T :=
      (Real.log_le_sub_one_of_pos (by exact_mod_cast h2)).trans (by linarith)
    have hT : 2 * h T ^ 2 ≤ T := by
      have : 2 * (h T : ℝ) ^ 2 ≤ T := by nlinarith [hh2r T, sq_nonneg (h T : ℝ)]
      exact_mod_cast this
    refine not_isUnitSizeRule_of_mean (α := α) (hh2 T) hT ?_
    convert hrule T h2 using 3 with ω k
    exact (hρ T ω k).symm
  · -- consistency
    intro ν ν' hνν' k hk c hc
    have hν1 : IsMarkovKernel ν := hνν'.1.1
    have hν'1 : IsMarkovKernel ν' := hνν'.2.1.1
    obtain ⟨i, hi⟩ : ∃ i, (ν i)[id] = bestMean ν := exists_eq_ciSup_of_finite
    obtain ⟨η, hη, hηk⟩ : ∃ η : ℝ, 0 < η ∧ (ν k)[id] + 2 * η < bestMean ν :=
      ⟨(bestMean ν - (ν k)[id]) / 4, by linarith, by linarith⟩
    refine tendsto_integral_onlineCount_div_rpow (C := 5)
      (Q := fun T ↦ sourceGame ν' ρ ν (fun T ↦ (π T).toPriorData) T) ?_ (by norm_num) hc
    filter_upwards [hdec, eventually_ge_atTop 2, eventually_mul_ofReal_exp_div_le_one hη]
      with T h1 hT hdev
    rw [sourceGame, priorGame_toPriorData]
    refine (lintegral_onlineCount_le_of_mean (i := i) (v := bestMean ν - η) hνν'.1 (hfm T) (hπ T)
      (hf T) (hρm T) T (Nat.le_add_left 1 _) hη (by rw [hi]; linarith) (by linarith)).trans
      (add_mul_add_le_ofReal_log_sq ?_ hdev)
    exact (mul_le_mul_right (measure_mono (hopt ν ν' hνν' i hi _ (by linarith) T)) _).trans
      (mul_measure_le_abs_mean_sub_le_one hνν'.2.1 i hT (hh0 T) h1)
  · -- bounded pulls
    have hν1 : IsMarkovKernel ν := hνν'.1.1
    have hν'1 : IsMarkovKernel ν' := hνν'.2.1.1
    obtain ⟨i, hi⟩ : ∃ i, (ν i)[id] = bestMean ν := exists_eq_ciSup_of_finite
    obtain ⟨η, hη, hηa⟩ : ∃ η : ℝ, 0 < η ∧ (ν' a)[id] + L a + 2 * η = bestMean ν :=
      ⟨(bestMean ν - ((ν' a)[id] + L a)) / 2, by linarith, by ring⟩
    have hm0 : 0 ≤ (ν' a)[id] := (integral_id_mem_Icc_of_ae_mem_Icc (hνν'.2.1.2 a)).1
    refine iSup_lintegral_onlineCount_lt_top
      (Q := fun T ↦ sourceGame ν' ρ ν (fun T ↦ (π T).toPriorData) T) (C := 3) (by simp) ?_
    filter_upwards [hdec, eventually_ge_atTop 2, eventually_mul_ofReal_exp_div_le_one hη,
      hhr.eventually_gt_atTop (3 / η)] with T h1 hT hdev h3
    have h3' : 3 / (h T : ℝ) < η := by
      rw [div_lt_iff₀ hη] at h3
      rw [div_lt_iff₀ (hh0 T)]
      linarith
    rw [sourceGame, priorGame_toPriorData]
    refine (lintegral_onlineCount_le_of_cap (i := i) (v := bestMean ν - η) hνν'.1 (hfm T) (hπ T)
      (hf T) (hρm T) T (Nat.le_add_left 1 _) hη (by rw [hi]; linarith)).trans ?_
    have hA := (mul_le_mul_right (measure_mono (μ := sourceMeasure ν')
      (hopt ν ν' hνν' i hi (bestMean ν - η) (by linarith) T)) (T : ℝ≥0∞)).trans
      (mul_measure_le_abs_mean_sub_le_one hνν'.2.1 i hT (hh0 T) h1)
    have hB : (T : ℝ≥0∞) * sourceMeasure ν' {ω | bestMean ν - η ≤
        ((sourceCount a (sourceData (ρ T) ω) : ℝ) - (h T : ℝ) ^ 2 + 2) / h T + L a} ≤ 1 := by
      refine (mul_le_mul_right (measure_mono fun ω hω ↦ ?_) _).trans
        (mul_measure_le_abs_mean_sub_le_one hνν'.2.1 a hT (hh0 T) h1)
      by_contra hlt
      have h4 := cap_lt_of_abs_lt (hh0 T) hm0 (not_le.1 hlt)
      rw [Set.mem_ofPred_eq, hcap] at hω
      linarith
    rw [mul_add, mul_add]
    calc _ ≤ (1 : ℝ≥0∞) + 1 + 1 := add_le_add (add_le_add hA hB) hdev
      _ = 3 := by norm_num
  · -- the constant
    exact tendsto_unitArmConstant h𝓕 (hL a) hνν'.1 hνν'.2.1 ha
      ((hunif a).tendsto_at hω) fun T ↦
        div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T)

end Incognita.P016
