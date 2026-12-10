/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmTest
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import LMLExplore.Probability.Distributions.Gaussian.Tail
public import TauCeti.Probability.BrownianMotion.ExponentialMartingale
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Martingale
public import TauCeti.Probability.Martingale.ContinuousStopping
public import TauCeti.Probability.Process.HittingTime

/-! # P001, `lem:K2-tail`: the risk of test-then-commit for large gaps

The proof of the frozen statement `Incognita.Statements.P001.twoArm_tc_tail`, following the paper.
For a Brownian motion `B` with continuous paths, the drift `μ = 2v > 0` and the statistic
`U_s = μs + B_s`, relative to the natural filtration of `B`:

* the clock `H ∧ S` is a stopping time (`isStoppingTime_tcClock`, from Tau Ceti's closed-set
  entrance times), so Tau Ceti's bounded optional sampling for continuous martingales applies at it
  (`integral_tcClock_eq`);
* `E[H ∧ S] ≤ b/μ` (`integral_tcClock_le`): `E[B_{H∧S}] = 0` and `U_{H∧S} ≤ b`
  (`tcClock_value_le`), instead of the paper's comparison with the hitting clock of `+b`;
* `E_- ≤ e^{-2μb}` (`tcWrongExit_le`): the exponential martingale `e^{-2μB_s - 2μ²s} = e^{-2μU_s}`
  has mean `1` at `H ∧ S` and equals `e^{2μb}` on a wrong exit, instead of the paper's
  probability of ever hitting `-b`;
* `P_0 ≤ P(U_S < 0) = Φ(-μ√S)` (`tcWrongEnd_le`);
* the monotonicity of the bound (`antitoneOn_tcTailBound`): `v ↦ v e^{-4vb}` and `v ↦ vΦ(-κv)`
  are non-increasing for `4bv ≥ 1` and `κv ≥ 1`, the second by Mills' ratio `Φ(-y) ≤ φ(y)/y`
  (LMLExplore's `measureReal_Ici_gaussianReal_zero_one_le_div`).

## Main statements

* `Incognita.P001.twoArm_tc_tail` [INC-P001, Lemma `lem:K2-tail`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability LMLExplore

open scoped NNReal

namespace Incognita.P001

/-- `v ↦ v e^{-4vb}` is non-increasing on `[1/(4b), ∞)`. -/
lemma antitoneOn_mul_exp {b : ℝ} (hb : 0 < b) :
    AntitoneOn (fun v : ℝ ↦ v * exp (-4 * v * b)) (Ici (1 / (4 * b))) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun v : ℝ ↦ v * exp (-4 * v * b))
      (exp (-4 * x * b) * (1 - 4 * b * x)) x := fun x ↦ by
    have := (hasDerivAt_id' x).mul ((((hasDerivAt_id' x).const_mul (-4)).mul_const b).exp)
    convert this using 1
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hd x).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi, div_lt_iff₀ (by positivity)] at hx
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)

/-- Mills' ratio, in the form used by [INC-P001, Lemma `lem:K2-tail`]: `Φ(-y) ≤ y φ(y)` for
`y ≥ 1`. -/
lemma cdf_neg_le_mul_gaussianPDFReal {y : ℝ} (hy : 1 ≤ y) :
    cdf (gaussianReal 0 1) (-y) ≤ y * gaussianPDFReal 0 1 y := by
  have hy0 : 0 < y := by linarith
  rw [cdf_gaussianReal_zero_one_neg, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic,
    compl_Iic]
  calc (gaussianReal 0 1).real (Ioi y) ≤ (gaussianReal 0 1).real (Ici y) :=
        measureReal_mono Ioi_subset_Ici_self
    _ ≤ gaussianPDFReal 0 1 y / y := measureReal_Ici_gaussianReal_zero_one_le_div hy0
    _ ≤ y * gaussianPDFReal 0 1 y := by
        rw [div_le_iff₀ hy0]
        have hyy : 1 ≤ y * y := by nlinarith
        nlinarith [mul_nonneg (gaussianPDFReal_nonneg 0 1 y) (sub_nonneg.2 hyy)]

/-- `v ↦ v Φ(-κv)` is non-increasing on `[1/κ, ∞)`, for `κ > 0`. -/
lemma antitoneOn_mul_cdf_neg {κ : ℝ} (hκ : 0 < κ) :
    AntitoneOn (fun v : ℝ ↦ v * cdf (gaussianReal 0 1) (-κ * v)) (Ici (1 / κ)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun v : ℝ ↦ v * cdf (gaussianReal 0 1) (-κ * v))
      (cdf (gaussianReal 0 1) (-(κ * x)) - κ * x * gaussianPDFReal 0 1 (κ * x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ cdf (gaussianReal 0 1) (-κ * v))
        (gaussianPDFReal 0 1 (-κ * x) * (-κ)) x :=
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-κ * x)).comp x
        ((hasDerivAt_id' x).const_mul (-κ) |>.congr_deriv (mul_one _))
    have hsym : gaussianPDFReal 0 1 (-κ * x) = gaussianPDFReal 0 1 (κ * x) := by
      simp [gaussianPDFReal_def, neg_mul]
    refine ((hasDerivAt_id' x).mul h1).congr_deriv ?_
    rw [hsym, neg_mul]
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hd x).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi, div_lt_iff₀ hκ] at hx
  linarith [cdf_neg_le_mul_gaussianPDFReal (y := κ * x) (by linarith)]

/-- The monotonicity claim of [INC-P001, Lemma `lem:K2-tail`]: the bound
`2b + 2v e^{-4vb} + 2v(1 - 4S) Φ(-2v√S)` is non-increasing on `[V_1, ∞)` when `4bV_1 ≥ 1` and
`2V_1√S ≥ 1`. -/
lemma antitoneOn_tcTailBound {b : ℝ} (hb : 0 < b) {S : ℝ≥0} (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    {V₁ : ℝ} (h1 : 1 ≤ 4 * b * V₁) (h2 : 1 ≤ 2 * V₁ * Real.sqrt S) :
    AntitoneOn (fun v : ℝ ↦ 2 * b + 2 * v * Real.exp (-4 * v * b) +
        2 * v * (1 - 4 * S) *
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-2 * v * Real.sqrt S))
      (Set.Ici V₁) := by
  have hsq : 0 < Real.sqrt S := Real.sqrt_pos.2 (by exact_mod_cast hS)
  have hκ : 0 < 2 * Real.sqrt S := by positivity
  have hA := antitoneOn_mul_exp hb
  have hB := antitoneOn_mul_cdf_neg hκ
  have hV1 : 1 / (4 * b) ≤ V₁ := by rw [div_le_iff₀ (by positivity)]; linarith
  have hV2 : 1 / (2 * Real.sqrt S) ≤ V₁ := by rw [div_le_iff₀ hκ]; linarith
  intro x hx y hy hxy
  have hx1 : x ∈ Ici (1 / (4 * b)) := hV1.trans hx
  have hy1 : y ∈ Ici (1 / (4 * b)) := hV1.trans hy
  have hx2 : x ∈ Ici (1 / (2 * Real.sqrt S)) := hV2.trans hx
  have hy2 : y ∈ Ici (1 / (2 * Real.sqrt S)) := hV2.trans hy
  have ha := hA hx1 hy1 hxy
  have hb' := hB hx2 hy2 hxy
  have h4S : 0 ≤ 1 - 4 * (S : ℝ) := by linarith
  have hc := mul_le_mul_of_nonneg_left hb' h4S
  simp only [neg_mul] at ha hc ⊢
  have e1 : ∀ v : ℝ, -(2 * v * Real.sqrt S) = -(2 * Real.sqrt S) * v := fun v ↦ by ring
  simp only [e1, neg_mul] at hc ⊢
  nlinarith


section Clock

open Incognita.StochasticBandits.TwoArm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {μ b : ℝ} {S : ℝ≥0} {ω : Ω}

/-- If `|U|` reaches `b` by the clock `S`, it is at least `b` at the clock `H ∧ S` (closed target,
continuous path). -/
lemma le_abs_tcClock (hc : Continuous fun t ↦ B t ω)
    (h : ∃ j ∈ Icc 0 S, b ≤ |μ * j + B j ω|) :
    b ≤ |μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω| := by
  have hK : IsClosed (Icc 0 S ∩ {i : ℝ≥0 | b ≤ |μ * i + B i ω|}) :=
    isClosed_Icc.inter (isClosed_le continuous_const (by fun_prop))
  obtain ⟨j, hj, hj'⟩ := h
  have hmem := hK.csInf_mem ⟨j, hj, hj'⟩ ⟨0, fun _ hx ↦ hx.1.1⟩
  simp only [tcClock, hittingBtwn, mem_ofPred_eq]
  rw [ite_eq_left ⟨j, hj, hj'⟩]
  exact hmem.2

/-- Started at `0`, the statistic `U_s = μs + B_s` is at most `b` at the clock `H ∧ S`. -/
lemma tcClock_value_le (hc : Continuous fun t ↦ B t ω) (h0 : B 0 ω = 0) (hb : 0 < b) :
    μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω ≤ b := by
  by_contra hlt
  push Not at hlt
  have hUc : Continuous fun s : ℝ≥0 ↦ μ * s + B s ω := by fun_prop
  obtain ⟨u, hu, hub⟩ := intermediate_value_Icc (zero_le : 0 ≤ tcClock B μ b S ω) hUc.continuousOn
    ⟨by simp only [NNReal.coe_zero, mul_zero, h0, zero_add]; exact hb.le, hlt.le⟩
  simp only at hub
  have hut : u < tcClock B μ b S ω := lt_of_le_of_ne hu.2 fun h ↦ by rw [h] at hub; linarith
  exact notMem_of_lt_hittingBtwn (u := fun s ω ↦ μ * s + B s ω) (s := {x | b ≤ |x|}) hut hu.1
    (by simp only [mem_ofPred_eq]; rw [hub, abs_of_pos hb])

/-- The clock `H ∧ S` is a stopping time of every filtration to which `B` is adapted, for
continuous paths (Tau Ceti's closed-set entrance times). -/
lemma isStoppingTime_tcClock {ℱ : Filtration ℝ≥0 mΩ} (hBa : Adapted ℱ B)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (μ b : ℝ) (S : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ ((tcClock B μ b S ω : ℝ≥0) : WithTop ℝ≥0)) := by
  set U : ℝ≥0 → Ω → ℝ := fun s ω ↦ μ * s + B s ω
  have hUa : Adapted ℱ U := fun s ↦ measurable_const.add (hBa s)
  have hUc : ∀ ω, Continuous (U · ω) := fun ω ↦ by fun_prop
  have hF : IsClosed {x : ℝ | b ≤ |x|} := isClosed_le continuous_const continuous_abs
  have hH := hUa.isStoppingTime_hittingAfter_of_isClosed hUc hF 0
  intro t
  by_cases ht : S ≤ t
  · convert @MeasurableSet.univ _ (ℱ t) using 1
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_univ, iff_true]
    exact (tcClock_le B μ b S ω).trans ht
  · push Not at ht
    convert hH t using 1
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe]
    rw [hF.hittingAfter_le_iff (hUc ω)]
    constructor
    · intro h
      by_cases hex : ∃ j ∈ Icc 0 S, b ≤ |μ * j + B j ω|
      · exact ⟨_, ⟨zero_le, h⟩, le_abs_tcClock (hBc ω) hex⟩
      · have hS : tcClock B μ b S ω = S := by
          simp only [tcClock, hittingBtwn]
          exact ite_eq_right hex
        exact absurd (hS ▸ h) (not_le.2 ht)
    · rintro ⟨u, hu, hmem⟩
      exact (hittingBtwn_le_of_mem hu.1 (hu.2.trans ht.le) hmem).trans hu.2

/-- Optional sampling at the clock `H ∧ S` for a continuous martingale (Tau Ceti's bounded optional
sampling on a raw filtration): `M_{H ∧ S}` is integrable with the mean of `M_S`. -/
lemma integral_tcClock_eq {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hBa : Adapted ℱ B) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (μ b : ℝ) (S : ℝ≥0) :
    Integrable (fun ω ↦ M (tcClock B μ b S ω) ω) P ∧
      ∫ ω, M (tcClock B μ b S ω) ω ∂P = ∫ ω, M S ω ∂P := by
  have hτ := isStoppingTime_tcClock hBa hBc μ b S
  have h := hM.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous
    (hM.stronglyAdapted.isStronglyProgressive_of_continuous hMc)
    (ae_of_all _ fun ω ↦ (hMc ω).isRightContinuous) hτ (T := S)
    (fun ω ↦ WithTop.coe_le_coe.2 (tcClock_le B μ b S ω))
  have hsv : stoppedValue M (fun ω ↦ ((tcClock B μ b S ω : ℝ≥0) : WithTop ℝ≥0)) =
      fun ω ↦ M (tcClock B μ b S ω) ω := by
    funext ω
    simp only [stoppedValue]
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  rw [hsv] at h
  exact ⟨integrable_condExp.congr h.symm,
    by rw [integral_congr_ae h, integral_condExp hτ.measurableSpace_le]⟩

end Clock

section Bounds

open Incognita.StochasticBandits.TwoArm TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- `E[H ∧ S] ≤ b/μ` [INC-P001, Lemma `lem:K2-tail`]: by optional sampling `E[B_{H∧S}] = 0`, and
`U_{H∧S} = μ(H ∧ S) + B_{H∧S} ≤ b`. -/
lemma integral_tcClock_le {ℱ : Filtration ℝ≥0 mΩ} (hW : IsFilteredPreBrownianReal ℱ B P)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b) (S : ℝ≥0) :
    ∫ ω, (tcClock B μ b S ω : ℝ) ∂P ≤ b / μ := by
  obtain ⟨hBi, hBτ⟩ := integral_tcClock_eq hW.martingale hBc hW.adapted hBc μ b S
  have hBS : ∫ ω, B S ω ∂P = 0 := hW.integral_eval S
  have hUle : ∀ᵐ ω ∂P, μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω ≤ b := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω h0
    exact tcClock_value_le (hBc ω) h0 hb
  by_cases hτi : Integrable (fun ω ↦ (tcClock B μ b S ω : ℝ)) P
  · have hUi : Integrable (fun ω ↦ μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω) P :=
      (hτi.const_mul μ).add hBi
    have hle : ∫ ω, μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω ∂P ≤ b := by
      calc _ ≤ ∫ _, b ∂P := integral_mono_ae hUi (integrable_const b) hUle
        _ = b := by simp
    rw [integral_add (hτi.const_mul μ) hBi, integral_const_mul, hBτ, hBS, add_zero] at hle
    rw [le_div_iff₀ hμ]
    linarith
  · rw [integral_undef hτi]
    positivity

/-- `E_- ≤ e^{-2μb}` [INC-P001, Lemma `lem:K2-tail`]: on the event of a wrong exit,
`e^{-2μU_{H∧S}} = e^{2μb}`, and the exponential martingale `e^{-2μB_s - 2μ²s} = e^{-2μU_s}` has
mean `1` at the clock `H ∧ S` (optional sampling). -/
lemma tcWrongExit_le {ℱ : Filtration ℝ≥0 mΩ} (hW : IsFilteredPreBrownianReal ℱ B P)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (μ b : ℝ) (S : ℝ≥0) :
    tcWrongExit P B μ b S ≤ exp (-2 * μ * b) := by
  set M := exponentialMartingale (-2 * μ) B
  have hMc : ∀ ω, Continuous fun t ↦ M t ω := fun ω ↦ by
    simp only [M, exponentialMartingale_def]
    fun_prop
  obtain ⟨hMi, hMτ⟩ := integral_tcClock_eq (hW.martingale_exponentialMartingale (-2 * μ)) hMc
    hW.adapted hBc μ b S
  have hMS : ∫ ω, M S ω ∂P = 1 := hW.toIsPreBrownianReal.integral_exponentialMartingale _ S
  have hpt : ∀ ω, Set.indicator {ω | (∃ s ≤ S, b ≤ |μ * s + B s ω|) ∧
      μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω = -b}
      (fun ω ↦ 1 - 4 * (tcClock B μ b S ω : ℝ)) ω ≤
        exp (-2 * μ * b) * M (tcClock B μ b S ω) ω := fun ω ↦ by
    by_cases hω : ω ∈ {ω | (∃ s ≤ S, b ≤ |μ * s + B s ω|) ∧
        μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω = -b}
    · rw [indicator_of_mem hω]
      have hU := hω.2
      have hM : M (tcClock B μ b S ω) ω = exp (2 * μ * b) := by
        simp only [M, exponentialMartingale_def]
        congr 1
        have : B (tcClock B μ b S ω) ω = -b - μ * tcClock B μ b S ω := by linarith
        rw [this]
        ring
      rw [hM, ← exp_add, show -2 * μ * b + 2 * μ * b = 0 by ring, exp_zero]
      have := NNReal.coe_nonneg (tcClock B μ b S ω)
      linarith
    · rw [indicator_of_notMem hω]
      exact mul_nonneg (exp_pos _).le (exponentialMartingale_pos _ _ _ _).le
  unfold tcWrongExit
  by_cases hi : Integrable (fun ω ↦ Set.indicator {ω | (∃ s ≤ S, b ≤ |μ * s + B s ω|) ∧
      μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω = -b}
      (fun ω ↦ 1 - 4 * (tcClock B μ b S ω : ℝ)) ω) P
  · calc _ ≤ ∫ ω, exp (-2 * μ * b) * M (tcClock B μ b S ω) ω ∂P :=
          integral_mono hi (hMi.const_mul _) hpt
      _ = exp (-2 * μ * b) := by rw [integral_const_mul, hMτ, hMS, mul_one]
  · rw [integral_undef hi]
    positivity

/-- `P_0 ≤ Φ(-μ√S)` [INC-P001, Lemma `lem:K2-tail`]: `P_0 ≤ P(U_S < 0) = P(B_S < -μS)`. -/
lemma tcWrongEnd_le (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t)) (μ b : ℝ)
    {S : ℝ≥0} (hS : 0 < S) :
    tcWrongEnd P B μ b S ≤ cdf (gaussianReal 0 1) (-μ * Real.sqrt S) := by
  have hS0 : (S : ℝ≥0) ≠ 0 := hS.ne'
  have hsq : 0 < Real.sqrt S := Real.sqrt_pos.2 (by exact_mod_cast hS)
  calc tcWrongEnd P B μ b S ≤ P.real (B S ⁻¹' Iic (-μ * S)) := by
        refine measureReal_mono fun ω hω ↦ ?_
        simp only [mem_preimage, mem_Iic]
        linarith [hω.2]
    _ = cdf (gaussianReal 0 S) (-μ * S) := by
        rw [cdf_eq_real, ← (hB.hasLaw_eval S).map_eq,
          map_measureReal_apply (hBm S) measurableSet_Iic]
    _ = cdf (gaussianReal 0 1) (-μ * Real.sqrt S) := by
        rw [cdf_gaussianReal_eq_cdf_zero_one 0 hS0]
        congr 1
        rw [sub_zero, div_eq_iff hsq.ne']
        rw [mul_assoc, Real.mul_self_sqrt (NNReal.coe_nonneg S)]

end Bounds

/-- [INC-P001, Lemma `lem:K2-tail`] Let `b > 0` and `S ∈ (0, 1/4]` (Definition `def:K2-tc`), and let
`r_TC` be the risk of test-then-commit, formula `(eq:K2-rho)`. For `v ≥ 0`,
`r_TC(v) ≤ 2b + 2v e^{-4vb} + 2v(1 - 4S) Φ(-2v√S)`. If `4bV_1 ≥ 1` and `2V_1√S ≥ 1`, the right-hand
side is non-increasing on `[V_1, ∞)`. -/
theorem twoArm_tc_tail
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (B : NNReal → Ω → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4) :
    (∀ v : ℝ, 0 ≤ v →
      Incognita.StochasticBandits.TwoArm.tcRisk P B b S v ≤
        2 * b + 2 * v * Real.exp (-4 * v * b) +
          2 * v * (1 - 4 * S) *
            ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-2 * v * Real.sqrt S)) ∧
    ∀ V₁ : ℝ, 1 ≤ 4 * b * V₁ → 1 ≤ 2 * V₁ * Real.sqrt S →
      AntitoneOn (fun v : ℝ ↦ 2 * b + 2 * v * Real.exp (-4 * v * b) +
          2 * v * (1 - 4 * S) *
            ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-2 * v * Real.sqrt S))
        (Set.Ici V₁) := by
  refine ⟨fun v hv ↦ ?_, fun V₁ h1 h2 ↦ antitoneOn_tcTailBound hb hS hS' h1 h2⟩
  have h4S : 0 ≤ 1 - 4 * (S : ℝ) := by linarith
  rcases hv.eq_or_lt with rfl | hv0
  · rw [Incognita.StochasticBandits.TwoArm.tcRisk_zero]
    simp only [mul_zero, zero_mul, add_zero]
    positivity
  have hW := hB.isFilteredPreBrownianReal_natural fun t ↦ (hBm t).stronglyMeasurable
  have hμ : 0 < 2 * v := by positivity
  have hA := integral_tcClock_le hW hBc hμ hb S
  have hE := tcWrongExit_le hW hBc (2 * v) b S
  have hP := tcWrongEnd_le hB hBm (2 * v) b hS
  unfold Incognita.StochasticBandits.TwoArm.tcRisk
  calc 2 * v * (2 * ∫ ω, (Incognita.StochasticBandits.TwoArm.tcClock B (2 * v) b S ω : ℝ) ∂P +
        Incognita.StochasticBandits.TwoArm.tcWrongExit P B (2 * v) b S +
        (1 - 4 * S) * Incognita.StochasticBandits.TwoArm.tcWrongEnd P B (2 * v) b S)
      ≤ 2 * v * (2 * (b / (2 * v)) + exp (-2 * (2 * v) * b) +
        (1 - 4 * S) * cdf (gaussianReal 0 1) (-(2 * v) * Real.sqrt S)) := by
        gcongr
    _ = _ := by
        rw [show -2 * (2 * v) * b = -4 * v * b by ring, show -(2 * v) * Real.sqrt S =
          -2 * v * Real.sqrt S by ring]
        field_simp

end Incognita.P001
