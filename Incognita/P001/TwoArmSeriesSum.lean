/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TwoArmCell
public import Incognita.P001.TwoArmKilled
public import Mathlib.Analysis.PSeries
public import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-! # P001, `lem:K2-series` and `lem:K2-cell`: the series of the risk of test-then-commit

The proofs of the frozen statements `Incognita.Statements.P001.twoArm_tc_series` and
`Incognita.Statements.P001.twoArm_tc_cell`.

* `P_0` is the expansion of `hasSum_indicator_drift` for `f = 1_{x < 0}` (`hasSum_tcEndTerm`).
* `P(H > t)` is the expansion for `f = 1` (`hasSum_survival`), and `E[H ∧ S] = ∫_0^S P(H > t) dt`
  is integrated term by term (`hasSum_tcClockTerm`).
* `E_-`: by Girsanov at the clock `H ∧ S` and the symmetry of `B`, given the exit clock, the
  statistic exits at `-b` with probability `1/(1 + e^{2μb})`, whatever the clock (`tcWrongExit_eq`):
  `(1 + e^{2μb}) E_- = E[(1 - 4H) 1{H ≤ S}] = 1 - 4E[H ∧ S] - (1 - 4S) P(H > S)`. So its series is
  a combination of the two others (`hasSum_tcExitTerm`). The paper integrates the exit flux at `-b`
  instead, with an Abel argument and the partial fractions of `sech` (Step 3).
* The remainders are `twoArm_tc_series_remainders`, the cell bound `twoArm_tc_cell_of_series`.

## Main statements

* `Incognita.P001.twoArm_tc_series` [INC-P001, Lemma `lem:K2-series`].
* `Incognita.P001.twoArm_tc_cell` [INC-P001, Lemma `lem:K2-cell`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped NNReal

namespace Incognita.P001

open Incognita.StochasticBandits.TwoArm

section Sums

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {b : ℝ}

/-- For a continuous path, `|U|` does not reach `b` by the clock `t` iff `|U_{H ∧ t}| < b`. -/
lemma not_hit_iff {ω : Ω} (hc : Continuous fun t ↦ B t ω) (μ b : ℝ) (t : ℝ≥0) :
    (¬ ∃ s ≤ t, b ≤ |μ * s + B s ω|) ↔
      |μ * tcClock B μ b t ω + B (tcClock B μ b t ω) ω| < b := by
  rw [exists_le_iff_le_abs_tcValue hc, not_le]

/-- **The series of `P_0`** [INC-P001, Lemma `lem:K2-series`]. -/
lemma hasSum_tcEndTerm (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hb : 0 < b) (μ : ℝ) {S : ℝ≥0} (hS : 0 < S) :
    HasSum (tcEndTerm μ b S) (tcWrongEnd P B μ b S) := by
  have hneg : MeasurableSet {x : ℝ | x < 0} := measurableSet_lt measurable_id measurable_const
  have h := hasSum_indicator_drift hB hBm hBc hb μ hS (f := {x | x < 0}.indicator fun _ ↦ 1)
    (measurable_const.indicator hneg) (K := 1) fun x ↦ by
      by_cases hx : x < 0 <;> simp [indicator, hx]
  convert h using 1
  · ext j
    have e : ∫ x in Ioc (-b) b, {x : ℝ | x < 0}.indicator (fun _ ↦ (1 : ℝ)) x *
        (Real.exp (μ * x) * Real.cos (tcFreq b j * x)) =
        ∫ x in Ioc (-b) 0, Real.exp (μ * x) * Real.cos (tcFreq b j * x) := by
      calc _ = ∫ x in Ioc (-b) b, {x : ℝ | x < 0}.indicator
            (fun x ↦ Real.exp (μ * x) * Real.cos (tcFreq b j * x)) x := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            by_cases hx : x < 0 <;> simp [indicator, hx]
        _ = ∫ x in Ioo (-b) 0, Real.exp (μ * x) * Real.cos (tcFreq b j * x) := by
            rw [setIntegral_indicator hneg]
            congr 2
            ext x
            simp only [mem_inter_iff, mem_Ioc, mem_ofPred_eq, mem_Ioo]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans hb.le⟩, h.2⟩⟩
        _ = _ := integral_Ioc_eq_integral_Ioo.symm
    rw [e, integral_exp_mul_cos_tcFreq_neg hb, tcEndTerm,
      show -((tcFreq b j ^ 2 + μ ^ 2) / 2 * (S : ℝ)) =
        -μ ^ 2 * S / 2 + -tcFreq b j ^ 2 * S / 2 by ring, Real.exp_add]
    ring
  · have hval := measurable_tcValue hBm hBc μ b S
    have hE : MeasurableSet {ω | (¬ ∃ s ≤ S, b ≤ |μ * s + B s ω|) ∧ μ * S + B S ω < 0} :=
      (measurableSet_tcHit hBm hBc μ b S).compl.inter
        (measurableSet_lt ((hBm S).const_add _) measurable_const)
    rw [tcWrongEnd, ← integral_indicator_one hE]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hiff := not_hit_iff (hBc ω) μ b S
    simp only [indicator, mem_ofPred_eq, Pi.one_apply]
    by_cases hit : ∃ s ≤ S, b ≤ |μ * s + B s ω|
    · rw [ite_eq_right fun h ↦ h.1 hit, ite_eq_right fun h ↦ hiff.2 h hit]
    · rw [ite_eq_left (hiff.1 hit), tcClock_eq_of_not_hit hit]
      by_cases hn : μ * S + B S ω < 0
      · rw [ite_eq_left ⟨hit, hn⟩, ite_eq_left hn]
      · rw [ite_eq_right fun h ↦ hn h.2, ite_eq_right hn]

/-- **The survival probability** `P(H > t)`, `t > 0`:
`P(H > t) = ∑_j (2 cosh(μb)/b) (-1)^j ω_j e^{-a_j t}/(μ² + ω_j²)`, `a_j = (ω_j² + μ²)/2`. -/
lemma hasSum_survival (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hb : 0 < b) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    HasSum (fun j ↦ 2 * Real.cosh (μ * b) / b * ((-1) ^ j * tcFreq b j / (μ ^ 2 + tcFreq b j ^ 2)) *
      Real.exp (-((tcFreq b j ^ 2 + μ ^ 2) / 2 * t)))
      (P.real {ω | ¬ ∃ s ≤ t, b ≤ |μ * s + B s ω|}) := by
  have h := hasSum_indicator_drift hB hBm hBc hb μ ht (f := fun _ ↦ 1) measurable_const (K := 1)
    fun x ↦ by simp
  convert h using 1
  · ext j
    simp only [one_mul]
    rw [integral_exp_mul_cos_tcFreq hb]
    ring
  · have hE : MeasurableSet {ω | ¬ ∃ s ≤ t, b ≤ |μ * s + B s ω|} :=
      (measurableSet_tcHit hBm hBc μ b t).compl
    rw [← integral_indicator_one hE]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hiff := not_hit_iff (hBc ω) μ b t
    simp only [indicator, mem_ofPred_eq, Pi.one_apply]
    by_cases hx : |μ * tcClock B μ b t ω + B (tcClock B μ b t ω) ω| < b
    · rw [ite_eq_left (hiff.2 hx), ite_eq_left hx]
    · rw [ite_eq_right fun h ↦ hx (hiff.1 h), ite_eq_right hx]

/-- For `t < S`, the clock `H ∧ S` is larger than `t` iff `|U|` does not reach `b` by `t`. -/
lemma lt_tcClock_iff {ω : Ω} (hc : Continuous fun t ↦ B t ω) (μ b : ℝ) {S t : ℝ≥0} (ht : t < S) :
    t < tcClock B μ b S ω ↔ ¬ ∃ s ≤ t, b ≤ |μ * s + B s ω| := by
  constructor
  · rintro h ⟨s, hs, hs'⟩
    exact absurd h (not_lt.2 ((hittingBtwn_le_of_mem zero_le (hs.trans ht.le) hs').trans hs))
  · intro h
    by_contra hlt
    rw [not_lt] at hlt
    by_cases hit : ∃ s ≤ S, b ≤ |μ * s + B s ω|
    · exact h ⟨_, hlt, (exists_le_iff_le_abs_tcValue hc μ b S).1 hit⟩
    · rw [tcClock_eq_of_not_hit hit] at hlt
      exact absurd ht (not_lt.2 hlt)

/-- `E[H ∧ S] = ∫_0^S P(H > t) dt`. -/
lemma integral_tcClock_eq_integral_survival [IsProbabilityMeasure P] (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (μ b : ℝ) (S : ℝ≥0) :
    ∫ ω, (tcClock B μ b S ω : ℝ) ∂P =
      ∫ t in Ioo 0 (S : ℝ), P.real {ω | ¬ ∃ s ≤ t.toNNReal, b ≤ |μ * s + B s ω|} := by
  have hc := measurable_tcClock hBm hBc μ b S
  have hci : Integrable (fun ω ↦ (tcClock B μ b S ω : ℝ)) P :=
    Integrable.of_bound hc.coe_nnreal_real.aestronglyMeasurable S (ae_of_all _ fun ω ↦ by
      simpa using tcClock_le B μ b S ω)
  rw [hci.integral_eq_integral_meas_lt (ae_of_all _ fun ω ↦ NNReal.coe_nonneg _),
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  congr 1
  ext t
  by_cases h0 : 0 < t
  · by_cases hS : t < S
    · rw [indicator_of_mem (show t ∈ Ioi 0 from h0),
        indicator_of_mem (show t ∈ Ioo 0 (S : ℝ) from ⟨h0, hS⟩)]
      congr 1
      ext ω
      rw [mem_ofPred_eq, mem_ofPred_eq,
        ← lt_tcClock_iff (hBc ω) μ b (Real.toNNReal_lt_iff_lt_coe h0.le |>.2 hS),
        Real.toNNReal_lt_iff_lt_coe h0.le]
    · rw [indicator_of_mem (show t ∈ Ioi 0 from h0), indicator_of_notMem
        (show t ∉ Ioo 0 (S : ℝ) from fun h ↦ hS h.2)]
      rw [show {ω | t < (tcClock B μ b S ω : ℝ)} = ∅ from eq_empty_iff_forall_notMem.2 fun ω h ↦
        hS (lt_of_lt_of_le h (NNReal.coe_le_coe.2 (tcClock_le B μ b S ω))), measureReal_empty]
  · rw [indicator_of_notMem (show t ∉ Ioi 0 from h0),
      indicator_of_notMem (show t ∉ Ioo 0 (S : ℝ) from fun h ↦ h0 h.1)]

/-- **The series of `E[H ∧ S]`** [INC-P001, Lemma `lem:K2-series`]: `P(H > t)` integrated term by
term on `(0, S)`. -/
lemma hasSum_tcClockTerm (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hb : 0 < b) (μ : ℝ) (S : ℝ≥0) :
    HasSum (tcClockTerm μ b S) (∫ ω, (tcClock B μ b S ω : ℝ) ∂P) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  set a : ℕ → ℝ := fun j ↦ (tcFreq b j ^ 2 + μ ^ 2) / 2 with ha
  have hω := tcFreq_pos hb
  have ha0 : ∀ j, 0 < a j := fun j ↦ by have := hω j; positivity
  set c : ℕ → ℝ := fun j ↦
    2 * Real.cosh (μ * b) / b * ((-1) ^ j * tcFreq b j / (μ ^ 2 + tcFreq b j ^ 2)) with hc
  set F : ℕ → ℝ → ℝ := fun j t ↦ c j * Real.exp (-(a j * t)) with hF
  have hint : ∀ j, ∫ t in Ioo 0 (S : ℝ), F j t = tcClockTerm μ b S j := fun j ↦ by
    simp only [hF]
    simp_rw [integral_const_mul, ← neg_mul]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le S.coe_nonneg,
      TauCeti.integral_exp_mul (neg_ne_zero.2 (ha0 j).ne'), mul_zero, Real.exp_zero]
    simp only [hc, ha, tcClockTerm]
    have := hω j
    field_simp
    ring
  have hnorm : ∀ j, ∫ t in Ioo 0 (S : ℝ), ‖F j t‖ = |tcClockTerm μ b S j| := fun j ↦ by
    have hn : ∀ t, ‖F j t‖ = |c j| * Real.exp (-(a j * t)) := fun t ↦ by
      rw [Real.norm_eq_abs, show F j t = c j * Real.exp (-(a j * t)) from rfl, abs_mul,
        Real.abs_exp]
    rw [← hint j]
    simp_rw [hn, show ∀ t, F j t = c j * Real.exp (-(a j * t)) from fun _ ↦ rfl]
    rw [integral_const_mul, integral_const_mul, abs_mul (c j), abs_of_nonneg
      (integral_nonneg fun t ↦ (Real.exp_pos _).le)]
  have hFi : ∀ j, Integrable (F j) (volume.restrict (Ioo 0 (S : ℝ))) := fun j ↦
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hs3 : Summable fun j ↦ 1 / tcFreq b j ^ 3 := by
    simp_rw [one_div_tcFreq_pow_three hb]
    refine Summable.mul_left _ ?_
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3)))
    push_cast
    gcongr
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hsum : Summable fun j ↦ ∫ t in Ioo 0 (S : ℝ), ‖F j t‖ := by
    simp_rw [hnorm]
    exact Summable.of_nonneg_of_le (fun j ↦ abs_nonneg _)
      (fun j ↦ abs_tcClockTerm_le hb S.coe_nonneg μ j) (hs3.mul_left _)
  have h := hasSum_integral_of_summable_integral_norm hFi hsum
  simp_rw [hint] at h
  convert h using 1
  rw [integral_tcClock_eq_integral_survival hBm hBc]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1 := hasSum_survival hB hBm hBc hb μ (t := t.toNNReal) (Real.toNNReal_pos.2 ht.1)
  rw [Real.coe_toNNReal t ht.1.le] at h1
  exact h1.tsum_eq.symm

/-- **The wrong exits**: given an exit by the clock `S`, its side is independent of its clock, and
is `-b` with probability `1/(1 + e^{2μb})`; so `E[(1 - 4H) 1{H ≤ S}] = (1 + e^{2μb}) E_-`:
by Girsanov at the clock `H ∧ S`
(`integral_tc_drift`) both `E[(1 - 4H) 1{H ≤ S, U_H = ±b}]` are `e^{±μb}` times a mean of the
driftless test, the same for the two sides by symmetry (`integral_tc_neg`). -/
lemma tcWrongExit_eq (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hb : 0 < b) (μ : ℝ) (S : ℝ≥0) :
    (1 + Real.exp (2 * μ * b)) * tcWrongExit P B μ b S =
      1 - 4 * ∫ ω, (tcClock B μ b S ω : ℝ) ∂P -
        (1 - 4 * S) * P.real {ω | ¬ ∃ s ≤ S, b ≤ |μ * s + B s ω|} := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  -- the cost of an exit at `y`, as a bounded function of the clock and of the statistic
  set G : ℝ → ℝ≥0 × ℝ → ℝ := fun y z ↦
    {z : ℝ≥0 × ℝ | z.2 = y}.indicator (fun z ↦ 1 - 4 * (min z.1 S : ℝ)) z with hG
  have hGm : ∀ y, Measurable (G y) := fun y ↦
    (measurable_const.sub (measurable_const.mul
      (measurable_fst.coe_nnreal_real.min measurable_const))).indicator
      (measurableSet_eq_fun measurable_snd measurable_const)
  have hGe : ∀ y z, G y z = if z.2 = y then 1 - 4 * min (z.1 : ℝ) S else 0 := fun y z ↦ rfl
  have hGb : ∀ y z, |G y z| ≤ 1 + 4 * S := fun y z ↦ by
    have h0 : 0 ≤ min (z.1 : ℝ) S := le_min z.1.coe_nonneg S.coe_nonneg
    have h1 : min (z.1 : ℝ) S ≤ S := min_le_right _ _
    by_cases hz : z.2 = y
    · rw [hGe, ite_eq_left hz, abs_le]
      constructor <;> linarith
    · rw [hGe, ite_eq_right hz, abs_zero]
      positivity
  have hint : ∀ y, Integrable (fun ω ↦ G y (tcClock B μ b S ω,
      μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω)) P := fun y ↦
    Integrable.of_bound ((hGm y).comp ((measurable_tcClock hBm hBc μ b S).prodMk
      (measurable_tcValue hBm hBc μ b S))).aestronglyMeasurable _ (ae_of_all _ fun ω ↦ hGb y _)
  -- the common mean without drift
  set I : ℝ := ∫ ω, G b (tcClock B 0 b S ω, B (tcClock B 0 b S ω) ω) *
    Real.exp (-(μ ^ 2 * tcClock B 0 b S ω / 2)) ∂P with hI
  have hdrift : ∀ y, ∫ ω, G y (tcClock B μ b S ω,
      μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω) ∂P =
      Real.exp (μ * y) * ∫ ω, G y (tcClock B 0 b S ω, B (tcClock B 0 b S ω) ω) *
        Real.exp (-(μ ^ 2 * tcClock B 0 b S ω / 2)) ∂P := fun y ↦ by
    rw [integral_tc_drift hB hBm hBc μ b S (hGm y) (hGb y), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hz : B (tcClock B 0 b S ω) ω = y
    · simp only
      rw [hz, sub_eq_add_neg, Real.exp_add]
      ring
    · simp only [hGe, hz, ite_false]
      ring
  have hplus := hdrift b
  have hminus : ∫ ω, G (-b) (tcClock B μ b S ω,
      μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω) ∂P = Real.exp (-(μ * b)) * I := by
    rw [hdrift, mul_neg, hI, ← integral_tc_neg hB hBm hBc b S
      (G := fun z ↦ G b z * Real.exp (-(μ ^ 2 * z.1 / 2))) ((hGm b).mul (by fun_prop))]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [hGe, neg_eq_iff_eq_neg]
  rw [← hI] at hplus
  -- `E_-` is the mean of `G (-b)`
  have hex : ∀ ω, B 0 ω = 0 → ((∃ s ≤ S, b ≤ |μ * s + B s ω|) ↔
      μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω = b ∨
      μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω = -b) := fun ω h0 ↦ by
    have hle := tcClock_value_le (μ := μ) (S := S) (hBc ω) h0 hb
    have hge := neg_le_tcValue (μ := μ) (S := S) (hBc ω) h0 hb
    rw [exists_le_iff_le_abs_tcValue (hBc ω), le_abs']
    exact ⟨fun h ↦ h.elim (fun h ↦ .inr (le_antisymm h hge)) fun h ↦ .inl (le_antisymm hle h),
      fun h ↦ h.elim (fun h ↦ .inr h.ge) fun h ↦ .inl h.le⟩
  have hmin : ∀ ω, min (tcClock B μ b S ω : ℝ) S = tcClock B μ b S ω := fun ω ↦
    min_eq_left (NNReal.coe_le_coe.2 (tcClock_le B μ b S ω))
  have hE : tcWrongExit P B μ b S = Real.exp (-(μ * b)) * I := by
    rw [← hminus, tcWrongExit]
    refine integral_congr_ae ?_
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
    simp only [indicator, mem_ofPred_eq, hGe, hmin]
    by_cases hz : μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω = -b
    · rw [ite_eq_left ⟨(hex ω h0).2 (.inr hz), hz⟩, ite_eq_left hz]
    · rw [ite_eq_right fun h ↦ hz h.2, ite_eq_right hz]
  -- the two exits and the survival
  have hci : Integrable (fun ω ↦ (tcClock B μ b S ω : ℝ)) P :=
    Integrable.of_bound (measurable_tcClock hBm hBc μ b S).coe_nnreal_real.aestronglyMeasurable S
      (ae_of_all _ fun ω ↦ by simpa using tcClock_le B μ b S ω)
  have hNm : MeasurableSet {ω | ¬ ∃ s ≤ S, b ≤ |μ * s + B s ω|} :=
    (measurableSet_tcHit hBm hBc μ b S).compl
  have hNi : Integrable ({ω | ¬ ∃ s ≤ S, b ≤ |μ * s + B s ω|}.indicator
      fun _ ↦ 1 - 4 * (S : ℝ)) P := (integrable_const _).indicator hNm
  have hsum : 1 - 4 * ∫ ω, (tcClock B μ b S ω : ℝ) ∂P =
      Real.exp (μ * b) * I + Real.exp (-(μ * b)) * I +
        (1 - 4 * S) * P.real {ω | ¬ ∃ s ≤ S, b ≤ |μ * s + B s ω|} := by
    have e1 : ∫ ω, (1 - 4 * (tcClock B μ b S ω : ℝ)) ∂P =
        1 - 4 * ∫ ω, (tcClock B μ b S ω : ℝ) ∂P := by
      rw [integral_sub (integrable_const _) (hci.const_mul 4), integral_const_mul]
      simp
    have e2 : (1 - 4 * (S : ℝ)) * P.real {ω | ¬ ∃ s ≤ S, b ≤ |μ * s + B s ω|} =
        ∫ ω, {ω | ¬ ∃ s ≤ S, b ≤ |μ * s + B s ω|}.indicator (fun _ ↦ 1 - 4 * (S : ℝ)) ω ∂P := by
      rw [integral_indicator_const _ hNm, smul_eq_mul, mul_comm]
    rw [← e1, ← hplus, ← hminus, e2, ← integral_add (hint b) (hint (-b)),
      ← integral_add ((hint b).fun_add (hint (-b))) hNi]
    refine integral_congr_ae ?_
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
    have hbb : b ≠ -b := by linarith
    simp only [indicator, mem_ofPred_eq, hGe, hmin]
    by_cases hit : ∃ s ≤ S, b ≤ |μ * s + B s ω|
    · rcases (hex ω h0).1 hit with h | h
      · simp only [h, hbb, hit, not_true, ite_true, ite_false, add_zero]
      · simp only [h, hbb.symm, hit, not_true, ite_true, ite_false, add_zero, zero_add]
    · have h1 : ¬ μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω = b :=
        fun h ↦ hit ((hex ω h0).2 (.inl h))
      have h2 : ¬ μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω = -b :=
        fun h ↦ hit ((hex ω h0).2 (.inr h))
      simp only [h1, h2, hit, not_false_eq_true, ite_true, ite_false, zero_add]
      rw [tcClock_eq_of_not_hit hit]
  have hexp : Real.exp (2 * μ * b) * Real.exp (-(μ * b)) = Real.exp (μ * b) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hE, hsum]
  linear_combination I * hexp

/-- **The series of `E_-`** [INC-P001, Lemma `lem:K2-series`], from those of `E[H ∧ S]` and of
`P(H > S)`. -/
lemma hasSum_tcExitTerm (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hb : 0 < b) (μ : ℝ) {S : ℝ≥0} (hS : 0 < S) :
    HasSum (tcExitTerm μ b S) (tcWrongExit P B μ b S - 1 / (1 + Real.exp (2 * μ * b))) := by
  have h1 := (hasSum_tcClockTerm hB hBm hBc hb μ S).mul_left 4
  have h2 := (hasSum_survival hB hBm hBc hb μ hS).mul_left (1 - 4 * (S : ℝ))
  have h := (h1.add h2).mul_left (-(1 / (1 + Real.exp (2 * μ * b))))
  have hpos : 0 < 1 + Real.exp (2 * μ * b) := by positivity
  convert h using 1
  · ext j
    have hω := tcFreq_pos hb j
    have hcosh : Real.cosh (μ * b) = Real.exp (-μ * b) / 2 * (1 + Real.exp (2 * μ * b)) := by
      rw [Real.cosh_eq, mul_add, mul_one, div_mul_eq_mul_div, ← Real.exp_add]
      ring_nf
    simp only [tcExitTerm, tcClockTerm, tcRho, hcosh]
    rw [show -((tcFreq b j ^ 2 + μ ^ 2) / 2 * (S : ℝ)) =
      -((tcFreq b j ^ 2 + μ ^ 2) / 2) * S by ring]
    have hne : μ ^ 2 + tcFreq b j ^ 2 ≠ 0 := by positivity
    have hne' : tcFreq b j ^ 2 + μ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · have := tcWrongExit_eq hB hBm hBc hb μ S
    field_simp
    linear_combination this

end Sums

/-- [INC-P001, Lemma `lem:K2-series`] Let `b > 0`, `S ∈ (0, 1/4]`, `v ≥ 0` and `μ := 2v`, let `B` be
a standard Brownian motion, `U_s = μs + B_s` and `H = inf{s ≤ S : |U_s| ≥ b}`. The quantities
`E[H ∧ S]`, `E_-` and `P_0` are the sums of the three series of the paper, and their remainders
after `J ≥ 1` terms are at most `(4 cosh(μb)/b) c_J`, `(1/(2b))(16 c_J + 2g_J/ω_J)` and
`g_J (μ + ω_J)/(b ω_J²)`.

The hypothesis `S ≤ 1/4` is not used (`nolint unusedArguments`: the signature is fixed by the
frozen statement). -/
@[nolint unusedArguments]
theorem twoArm_tc_series
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (B : NNReal → Ω → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (_hS' : (S : ℝ) ≤ 1 / 4)
    (v : ℝ) (hv : 0 ≤ v) :
    HasSum (Incognita.StochasticBandits.TwoArm.tcClockTerm (2 * v) b S)
        (∫ ω, (Incognita.StochasticBandits.TwoArm.tcClock B (2 * v) b S ω : ℝ) ∂P) ∧
    HasSum (Incognita.StochasticBandits.TwoArm.tcExitTerm (2 * v) b S)
        (Incognita.StochasticBandits.TwoArm.tcWrongExit P B (2 * v) b S -
          1 / (1 + Real.exp (2 * (2 * v) * b))) ∧
    HasSum (Incognita.StochasticBandits.TwoArm.tcEndTerm (2 * v) b S)
        (Incognita.StochasticBandits.TwoArm.tcWrongEnd P B (2 * v) b S) ∧
    ∀ J : ℕ, 1 ≤ J →
      |∫ ω, (Incognita.StochasticBandits.TwoArm.tcClock B (2 * v) b S ω : ℝ) ∂P -
          ∑ j ∈ Finset.range J, Incognita.StochasticBandits.TwoArm.tcClockTerm (2 * v) b S j| ≤
        4 * Real.cosh (2 * v * b) / b * Incognita.StochasticBandits.TwoArm.tcRemC b J ∧
      |Incognita.StochasticBandits.TwoArm.tcWrongExit P B (2 * v) b S -
          (1 / (1 + Real.exp (2 * (2 * v) * b)) +
            ∑ j ∈ Finset.range J, Incognita.StochasticBandits.TwoArm.tcExitTerm (2 * v) b S j)| ≤
        1 / (2 * b) * (16 * Incognita.StochasticBandits.TwoArm.tcRemC b J +
          2 * Incognita.StochasticBandits.TwoArm.tcRemG b S J /
            Incognita.StochasticBandits.TwoArm.tcFreq b J) ∧
      |Incognita.StochasticBandits.TwoArm.tcWrongEnd P B (2 * v) b S -
          ∑ j ∈ Finset.range J, Incognita.StochasticBandits.TwoArm.tcEndTerm (2 * v) b S j| ≤
        Incognita.StochasticBandits.TwoArm.tcRemG b S J *
            (2 * v + Incognita.StochasticBandits.TwoArm.tcFreq b J) /
          (b * Incognita.StochasticBandits.TwoArm.tcFreq b J ^ 2) := by
  have h1 := hasSum_tcClockTerm hB hBm hBc hb (2 * v) S
  have h2 := hasSum_tcExitTerm hB hBm hBc hb (2 * v) hS
  have h3 := hasSum_tcEndTerm hB hBm hBc hb (2 * v) hS
  exact ⟨h1, h2, h3, fun J hJ ↦
    twoArm_tc_series_remainders hb (NNReal.coe_pos.2 hS) hv h1 h2 h3 J hJ⟩

/-- [INC-P001, Lemma `lem:K2-cell`] Let `b > 0`, `S ∈ (0, 1/4]` and `J ≥ 1`. For `v ≥ 0`,
`r_TC(v) ≤ r_{TC,J}(v) + ε_J(v)`, and for `0 ≤ v < w ≤ 4`, on the cell `[v, w]`, `r_TC` is at most
the maximum of `r_{TC,J} + ε_J` at the two ends plus `(2 + 16√S)(w - v)/2`. It is
`twoArm_tc_cell_of_series` with the sums of `twoArm_tc_series`. -/
theorem twoArm_tc_cell
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (B : NNReal → Ω → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    (J : ℕ) (hJ : 1 ≤ J) :
    (∀ v : ℝ, 0 ≤ v →
      Incognita.StochasticBandits.TwoArm.tcRisk P B b S v ≤
        Incognita.StochasticBandits.TwoArm.tcRiskTrunc b S J v +
          Incognita.StochasticBandits.TwoArm.tcRiskErr b S J v) ∧
    ∀ v w : ℝ, 0 ≤ v → v < w → w ≤ 4 → ∀ x ∈ Set.Icc v w,
      Incognita.StochasticBandits.TwoArm.tcRisk P B b S x ≤
        max (Incognita.StochasticBandits.TwoArm.tcRiskTrunc b S J v +
            Incognita.StochasticBandits.TwoArm.tcRiskErr b S J v)
          (Incognita.StochasticBandits.TwoArm.tcRiskTrunc b S J w +
            Incognita.StochasticBandits.TwoArm.tcRiskErr b S J w) +
          (2 + 16 * Real.sqrt S) * (w - v) / 2 :=
  twoArm_tc_cell_of_series P B hB hBm hBc b hb S hS hS'
    (fun _ _ ↦ ⟨hasSum_tcClockTerm hB hBm hBc hb _ S, hasSum_tcExitTerm hB hBm hBc hb _ hS,
      hasSum_tcEndTerm hB hBm hBc hb _ hS⟩) J hJ

end Incognita.P001
