/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForTauCeti.Probability.BrownianMotion.Cosine
public import Incognita.P001.TwoArmFourier
public import Incognita.P001.TwoArmLipschitz

/-! # P001, `lem:K2-series`, Step 1: the statistic of the test before its exit

The probabilistic half of the proof of the frozen statement
`Incognita.Statements.P001.twoArm_tc_series` [INC-P001, Lemma `lem:K2-series`]. For
`U_s = μs + B_s` and the clock `τ = H ∧ t` (`tcClock`), the event `{H > t}` is `{|U_τ| < b}`, and
the law of `U_t` on it is expanded in the functions `cos(ω_j x)`.

The paper writes the eigenfunction expansion of the density of `B` killed at `±b`. Here its
coefficients are computed by optional sampling: the martingale `e^{ω_j² s/2} cos(ω_j B_s)` has mean
`1` at the clock `τ` and vanishes at `±b`, so `E[cos(ω_j B_t) 1{H > t}] = e^{-ω_j² t/2}`
(`integral_indicator_cos`); the coefficients on `sin(ω_j x)` vanish by symmetry; and the law of
`B_t` on `{H > t}` has a bounded density. Parseval's identity (`hasSum_cos_mul_cos_measure`) is the
expansion.

## Main statements

* `integral_tc_eq_of_isPreBrownianReal`: the law of `(τ, U_τ)` depends only on the law of `B`.
* `integral_tc_neg`: without drift, `(τ, B_τ)` and `(τ, -B_τ)` have the same law.
* `integral_tc_drift`: **Girsanov at the clock `τ`**,
  `E[G(τ, U_τ)] = E[G(τ₀, B_{τ₀}) e^{μB_{τ₀} - μ²τ₀/2}]`, `τ₀` the clock without drift.
* `hasSum_indicator_drift`: `E[f(U_t) 1{H > t}]` as a series.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability

open scoped NNReal ENNReal

namespace Incognita.P001

open Incognita.StochasticBandits.TwoArm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {b : ℝ}

/-- The mean of a function of the clock `τ = H ∧ S` and of the statistic `U_τ` depends only on the
law of the Brownian motion. -/
lemma integral_tc_eq_of_isPreBrownianReal {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {B' : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hB' : IsPreBrownianReal B' P') (hBm' : ∀ t, Measurable (B' t))
    (hBc' : ∀ ω, Continuous fun t ↦ B' t ω) (μ b : ℝ) (S : ℝ≥0) {G : ℝ≥0 × ℝ → ℝ}
    (hG : Measurable G) :
    ∫ ω, G (tcClock B μ b S ω, μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω) ∂P =
      ∫ ω, G (tcClock B' μ b S ω, μ * tcClock B' μ b S ω + B' (tcClock B' μ b S ω) ω) ∂P' := by
  have hXm : ∀ t, Measurable fun f : C(ℝ≥0, ℝ) ↦ f t := ContinuousMap.measurable_eval
  have hXc : ∀ f : C(ℝ≥0, ℝ), Continuous fun t ↦ f t := fun f ↦ f.continuous
  have hF := hG.comp ((measurable_tcClock hXm hXc μ b S).prodMk (measurable_tcValue hXm hXc μ b S))
  have h1 := integral_map (μ := P) (φ := fun ω ↦ (⟨fun t ↦ B t ω, hBc ω⟩ : C(ℝ≥0, ℝ)))
    (ContinuousMap.measurable_iff_eval.2 hBm).aemeasurable hF.aestronglyMeasurable
  have h2 := integral_map (μ := P') (φ := fun ω ↦ (⟨fun t ↦ B' t ω, hBc' ω⟩ : C(ℝ≥0, ℝ)))
    (ContinuousMap.measurable_iff_eval.2 hBm').aemeasurable hF.aestronglyMeasurable
  rw [IsPreBrownianReal.map_eq_wienerMeasure (F := fun ω ↦ ⟨fun t ↦ B t ω, hBc ω⟩) hB] at h1
  rw [IsPreBrownianReal.map_eq_wienerMeasure (F := fun ω ↦ ⟨fun t ↦ B' t ω, hBc' ω⟩) hB'] at h2
  exact h1.symm.trans h2

/-- Without drift, `(τ, B_τ)` and `(τ, -B_τ)` have the same law. -/
lemma integral_tc_neg (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (b : ℝ) (S : ℝ≥0) {G : ℝ≥0 × ℝ → ℝ}
    (hG : Measurable G) :
    ∫ ω, G (tcClock B 0 b S ω, -B (tcClock B 0 b S ω) ω) ∂P =
      ∫ ω, G (tcClock B 0 b S ω, B (tcClock B 0 b S ω) ω) ∂P := by
  have h := integral_tc_eq_of_isPreBrownianReal (B' := fun s ω ↦ -B s ω) hB hBm hBc hB.neg
    (fun t ↦ (hBm t).neg) (fun ω ↦ (hBc ω).neg) 0 b S hG
  have hc : tcClock (fun s ω ↦ -B s ω) 0 b S = tcClock B 0 b S := by
    simpa using tcClock_neg B 0 b S
  simp only [hc, zero_mul, zero_add] at h
  exact h.symm

/-- **Girsanov at the clock `τ = H ∧ S`**: the mean of a bounded function of the clock and of the
statistic `U_τ`, `U_s = μs + B_s`, is the mean of the same function of the clock `τ₀` and of
`B_{τ₀}` without drift, against the density `e^{μB_{τ₀} - μ²τ₀/2}`. It is Girsanov's theorem at the
fixed clock `S` followed by optional sampling of the density. -/
lemma integral_tc_drift (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (μ b : ℝ) (S : ℝ≥0) {G : ℝ≥0 × ℝ → ℝ}
    (hG : Measurable G) {K : ℝ} (hGK : ∀ z, |G z| ≤ K) :
    ∫ ω, G (tcClock B μ b S ω, μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω) ∂P =
      ∫ ω, G (tcClock B 0 b S ω, B (tcClock B 0 b S ω) ω) *
        Real.exp (μ * B (tcClock B 0 b S ω) ω - μ ^ 2 * tcClock B 0 b S ω / 2) ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hF := hB.isFilteredPreBrownianReal_natural fun t ↦ (hBm t).stronglyMeasurable
  have hW := hF.sub_mul_min_tilted_mul_eval μ S
  set τ : Ω → ℝ≥0 := tcClock B 0 b S with hτ
  set Z := exponentialMartingale μ B with hZ
  have hZc : ∀ ω, Continuous fun t ↦ Z t ω := fun ω ↦ by
    simp only [hZ, exponentialMartingale_def]
    fun_prop
  -- Girsanov at `S`
  have h1 : ∫ ω, G (tcClock B μ b S ω, μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω) ∂P =
      ∫ ω, G (τ ω, B (τ ω) ω) * Z S ω ∂P := by
    rw [integral_tc_eq_of_isPreBrownianReal hB hBm hBc hW.toIsPreBrownianReal
      (fun t ↦ (hBm t).sub measurable_const) (fun ω ↦ by have := hBc ω; fun_prop) μ b S hG,
      ← integral_tilted_eq hB hBm μ S]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hc : tcClock (fun t ω ↦ B t ω - μ * ((min t S : ℝ≥0) : ℝ)) μ b S ω = τ ω :=
      tcClock_congr fun s hs ↦ by rw [min_eq_left hs]; ring
    have hle : τ ω ≤ S := tcClock_le B 0 b S ω
    simp only [hc, min_eq_left hle]
    congr 2
    ring
  rw [h1]
  -- optional sampling at `τ`
  have hst := isStoppingTime_tcClock hF.adapted hBc 0 b S
  have hsv : ∀ M : ℝ≥0 → Ω → ℝ,
      stoppedValue M (fun ω ↦ ((τ ω : ℝ≥0) : WithTop ℝ≥0)) = fun ω ↦ M (τ ω) ω := fun M ↦ by
    funext ω
    simp only [stoppedValue]
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hM := hF.martingale_exponentialMartingale μ
  have hcond := hM.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous
    (hM.stronglyAdapted.isStronglyProgressive_of_continuous hZc)
    (ae_of_all _ fun ω ↦ (hZc ω).isRightContinuous) hst (T := S)
    (fun ω ↦ WithTop.coe_le_coe.2 (tcClock_le B 0 b S ω))
  rw [hsv] at hcond
  have hBτ : Measurable[hst.measurableSpace] fun ω ↦ B (τ ω) ω := by
    have h := measurable_stoppedValue
      (hF.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hBc) hst
    rwa [hsv] at h
  have hττ : Measurable[hst.measurableSpace] τ := by
    have h := measurable_stoppedValue (β := ℝ≥0) (u := fun (t : ℝ≥0) (_ : Ω) ↦ t)
      (StronglyAdapted.isStronglyProgressive_of_continuous
        (fun t ↦ stronglyMeasurable_const) fun _ ↦ continuous_id) hst
    exact h
  have hGm : StronglyMeasurable[hst.measurableSpace] fun ω ↦ G (τ ω, B (τ ω) ω) :=
    (hG.comp (hττ.prodMk hBτ)).stronglyMeasurable
  have hZi := hB.integrable_exponentialMartingale μ S
  have hGZ : Integrable ((fun ω ↦ G (τ ω, B (τ ω) ω)) * Z S) P :=
    hZi.bdd_mul (hGm.mono hst.measurableSpace_le).aestronglyMeasurable (ae_of_all _ fun ω ↦ hGK _)
  have hpull := condExp_mul_of_stronglyMeasurable_left hGm hGZ hZi
  calc ∫ ω, G (τ ω, B (τ ω) ω) * Z S ω ∂P
      = ∫ ω, (P[(fun ω ↦ G (τ ω, B (τ ω) ω)) * Z S | hst.measurableSpace]) ω ∂P :=
        (integral_condExp hst.measurableSpace_le).symm
    _ = ∫ ω, G (τ ω, B (τ ω) ω) * Z (τ ω) ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, hcond] with ω h2 h3
        rw [h2, Pi.mul_apply, ← h3]
    _ = _ := by simp only [hZ, exponentialMartingale_def]

/-! ### The law of `B_t` on `{H > t}` -/

/-- If `|U|` has not reached `b` at the clock `τ = H ∧ t`, then `τ = t`. -/
lemma tcClock_eq_of_abs_lt {ω : Ω} {μ : ℝ} {t : ℝ≥0} (hc : Continuous fun t ↦ B t ω)
    (h : |μ * tcClock B μ b t ω + B (tcClock B μ b t ω) ω| < b) : tcClock B μ b t ω = t :=
  tcClock_eq_of_not_hit fun h' ↦ (not_le.2 h) ((exists_le_iff_le_abs_tcValue hc μ b t).1 h')

/-- The coefficients on `cos(ω_j x)`: `E[cos(ω_j B_t) 1{H > t}] = e^{-ω_j² t/2}`, by optional
sampling of `e^{ω_j² s/2} cos(ω_j B_s)`, which vanishes at `±b`. -/
lemma integral_indicator_cos (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hb : 0 < b) (t : ℝ≥0) (j : ℕ) :
    ∫ ω, {x | |x| < b}.indicator (fun x ↦ Real.cos (tcFreq b j * x))
      (B (tcClock B 0 b t ω) ω) ∂P = Real.exp (-(tcFreq b j ^ 2 * t / 2)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hF := hB.isFilteredPreBrownianReal_natural fun t ↦ (hBm t).stronglyMeasurable
  set θ := tcFreq b j with hθ
  have h := (integral_tcClock_eq (hF.martingale_exp_mul_cos θ) (fun ω ↦ by fun_prop)
    hF.adapted hBc 0 b t).2
  have h0 : ∫ ω, Real.exp (θ ^ 2 * t / 2) * Real.cos (θ * B t ω) ∂P = 1 := by
    have hl := (hB.hasLaw_eval t).integral_comp (f := fun x ↦ Real.cos (θ * x)) (by fun_prop)
    simp only [Function.comp_def] at hl
    rw [integral_const_mul, hl, (integral_cos_sin_gaussianReal θ t).1, ← Real.exp_add]
    simp
  rw [h0] at h
  have hae : ∀ᵐ ω ∂P, Real.exp (θ ^ 2 * tcClock B 0 b t ω / 2) *
      Real.cos (θ * B (tcClock B 0 b t ω) ω) = Real.exp (θ ^ 2 * t / 2) *
        {x | |x| < b}.indicator (fun x ↦ Real.cos (θ * x)) (B (tcClock B 0 b t ω) ω) := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    have hle := tcClock_value_le (μ := 0) (S := t) (hBc ω) hω hb
    have hge := neg_le_tcValue (μ := 0) (S := t) (hBc ω) hω hb
    simp only [zero_mul, zero_add] at hle hge
    by_cases hx : |B (tcClock B 0 b t ω) ω| < b
    · rw [indicator_of_mem (show _ ∈ {x | |x| < b} from hx),
        tcClock_eq_of_abs_lt (hBc ω) (by simpa using hx)]
    · rw [indicator_of_notMem (show _ ∉ {x | |x| < b} from hx), mul_zero]
      have habs : |B (tcClock B 0 b t ω) ω| = b := le_antisymm (abs_le.2 ⟨hge, hle⟩) (not_lt.1 hx)
      rw [← Real.cos_abs, abs_mul, habs, abs_of_pos (tcFreq_pos hb j), cos_tcFreq_mul hb, mul_zero]
  rw [integral_congr_ae hae, integral_const_mul] at h
  rw [Real.exp_neg]
  exact eq_inv_of_mul_eq_one_right h

/-- **The expansion without drift** [INC-P001, proof of Lemma `lem:K2-series`, Step 1]: for `t > 0`
and `f` square integrable on `(-b, b)`,
`E[f(B_t) 1{H > t}] = ∑_j (1/b) (∫_{-b}^b f(x) cos(ω_j x) dx) e^{-ω_j² t/2}`. -/
lemma hasSum_indicator_killed (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hb : 0 < b) {t : ℝ≥0} (ht : 0 < t) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (volume.restrict (Ioc (-b) b))) :
    HasSum (fun j ↦ 1 / b * ((∫ x in Ioc (-b) b, f x * Real.cos (tcFreq b j * x)) *
      Real.exp (-(tcFreq b j ^ 2 * t / 2))))
      (∫ ω, {x | |x| < b}.indicator f (B (tcClock B 0 b t ω) ω) ∂P) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  set X : Ω → ℝ := fun ω ↦ B (tcClock B 0 b t ω) ω with hX
  have hXm : Measurable X := by
    simpa only [zero_mul, zero_add] using measurable_tcValue hBm hBc 0 b t
  have hI : MeasurableSet {x : ℝ | |x| < b} := measurableSet_lt continuous_abs.measurable
    measurable_const
  set ν : Measure ℝ := (P.map X).restrict {x | |x| < b} with hν
  have : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hint : ∀ g : ℝ → ℝ, Measurable g →
      ∫ x, g x ∂ν = ∫ ω, {x | |x| < b}.indicator g (X ω) ∂P := fun g hg ↦ by
    rw [hν, ← integral_indicator hI,
      integral_map hXm.aemeasurable (hg.indicator hI).aestronglyMeasurable]
  -- the density is bounded by that of `N(0, t)`
  have hνle : ν ≤ volume.withDensity fun _ ↦ ENNReal.ofReal (√(2 * Real.pi * (t : ℝ)))⁻¹ := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    calc ν s = P (X ⁻¹' (s ∩ {x | |x| < b})) := by
          rw [hν, Measure.restrict_apply hs, Measure.map_apply hXm (hs.inter hI)]
      _ ≤ P (B t ⁻¹' s) := measure_mono fun ω hω ↦ by
          have hc := tcClock_eq_of_abs_lt (μ := 0) (hBc ω) (by simpa using hω.2)
          have h1 := hω.1
          simp only [hX, hc] at h1
          exact h1
      _ = gaussianReal 0 t s := by
          rw [← (hB.hasLaw_eval t).map_eq, Measure.map_apply (hBm t) hs]
      _ ≤ _ := by
          rw [gaussianReal_of_var_ne_zero 0 ht.ne', withDensity_apply _ hs, withDensity_apply _ hs]
          exact lintegral_mono fun x ↦ gaussianPDF_le 0 t x
  have hνs : ν (Ioc (-b) b)ᶜ = 0 := by
    rw [hν, Measure.restrict_apply measurableSet_Ioc.compl]
    convert measure_empty (μ := P.map X)
    ext x
    refine iff_of_false (fun h ↦ h.1 ?_) (notMem_empty x)
    have h2 := abs_lt.1 (show |x| < b from h.2)
    exact ⟨h2.1, h2.2.le⟩
  have hsin : ∀ j, ∫ x, Real.sin (tcFreq b j * x) ∂ν = 0 := fun j ↦ by
    have hm : Measurable fun x ↦ Real.sin (tcFreq b j * x) := by fun_prop
    rw [hint _ hm]
    have h := integral_tc_neg hB hBm hBc b t
      (G := fun z ↦ {x | |x| < b}.indicator (fun x ↦ Real.sin (tcFreq b j * x)) z.2)
      ((hm.indicator hI).comp measurable_snd)
    have hodd : ∀ x, {x | |x| < b}.indicator (fun x ↦ Real.sin (tcFreq b j * x)) (-x) =
        -{x | |x| < b}.indicator (fun x ↦ Real.sin (tcFreq b j * x)) x := fun x ↦ by
      by_cases hx : |x| < b <;> simp [indicator, hx]
    simp only [hodd, integral_neg] at h
    linarith
  have h := hasSum_cos_mul_cos_measure hb ENNReal.ofReal_ne_top hνle hνs hsin hf
  rw [hint f hfm] at h
  convert h using 4 with j
  rw [hint _ (by fun_prop)]
  exact (integral_indicator_cos hB hBm hBc hb t j).symm

/-- **The expansion with drift** [INC-P001, proof of Lemma `lem:K2-series`, Step 1]: for `t > 0`,
`U_s = μs + B_s` and `f` bounded,
`E[f(U_t) 1{H > t}] = ∑_j (1/b) e^{-(ω_j² + μ²)t/2} ∫_{-b}^b f(x) e^{μx} cos(ω_j x) dx`. -/
lemma hasSum_indicator_drift (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hb : 0 < b) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) {f : ℝ → ℝ}
    (hfm : Measurable f) {K : ℝ} (hf : ∀ x, |f x| ≤ K) :
    HasSum (fun j ↦ 1 / b * ((∫ x in Ioc (-b) b, f x * (Real.exp (μ * x) *
      Real.cos (tcFreq b j * x))) * Real.exp (-((tcFreq b j ^ 2 + μ ^ 2) / 2 * t))))
      (∫ ω, {x | |x| < b}.indicator f
        (μ * tcClock B μ b t ω + B (tcClock B μ b t ω) ω) ∂P) := by
  have hI : MeasurableSet {x : ℝ | |x| < b} := measurableSet_lt continuous_abs.measurable
    measurable_const
  have hK : 0 ≤ K := (abs_nonneg _).trans (hf 0)
  have hgm : Measurable fun x ↦ f x * Real.exp (μ * x) := hfm.mul (by fun_prop)
  have hg : MemLp (fun x ↦ f x * Real.exp (μ * x)) 2 (volume.restrict (Ioc (-b) b)) := by
    refine MemLp.of_bound hgm.aestronglyMeasurable (K * Real.exp (|μ| * b)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    have hx' : μ * x ≤ |μ| * b := by
      calc μ * x ≤ |μ| * |x| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ |μ| * b := by gcongr; exact abs_le.2 ⟨hx.1.le, hx.2⟩
    exact mul_le_mul (hf x) (Real.exp_le_exp.2 hx') (Real.exp_pos _).le hK
  have h := (hasSum_indicator_killed hB hBm hBc hb ht hgm hg).mul_left (Real.exp (-(μ ^ 2 * t / 2)))
  rw [integral_tc_drift hB hBm hBc μ b t (G := fun z ↦ {x | |x| < b}.indicator f z.2)
    ((hfm.indicator hI).comp measurable_snd) (K := K) fun z ↦ by
      by_cases hz : |z.2| < b <;> simp [indicator, hz, hf, hK]]
  convert h using 1
  · ext j
    rw [show -((tcFreq b j ^ 2 + μ ^ 2) / 2 * (t : ℝ)) =
      -(μ ^ 2 * t / 2) + -(tcFreq b j ^ 2 * t / 2) by ring, Real.exp_add]
    simp only [mul_assoc]
    ring
  · rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hx : |B (tcClock B 0 b t ω) ω| < b
    · have hc := tcClock_eq_of_abs_lt (μ := 0) (hBc ω) (by simpa using hx)
      simp only [indicator_of_mem (show _ ∈ {x | |x| < b} from hx)]
      rw [hc, sub_eq_add_neg, Real.exp_add]
      ring
    · simp only [indicator_of_notMem (show _ ∉ {x | |x| < b} from hx), zero_mul, mul_zero]

end Incognita.P001
