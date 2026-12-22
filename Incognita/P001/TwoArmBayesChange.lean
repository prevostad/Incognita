/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TwoArmReductionFixed
public import Mathlib.Probability.Independence.Integration

/-! # P001, `lem:K2-dp`, Step 2: the change of measure to `v = 0` for the flat prior

Step 2 of the proof of [INC-P001, Lemma `lem:K2-dp`], on a strong model with the instance `h = 0`
(the common mean `m` plays no role, Step 1). By Cameron–Martin on the observed paths
(`map_drift_apply_of_obsSigma`), the law of the data under `h = (v, -v)` has, on the data observed
up to the point `o`, the density `ℓ(o) = exp(v D(o) - v² t(o)/2)` with respect to `h = 0`, where
`D(o) = W_1(o_1) - W_2(o_2)` and `t(o) = o_1 + o_2`. A lattice policy only reads the values of the
statistic `Ū = N` at the points `p ≤ o` it visits. For the events `E` of
`σ(N(p) : p ≤ o, t(p) > 0)` the density can be replaced by `exp(2v N(o) - 2v² Ī(o))`, the density
of the paper's Step 2: `D(o) - 2N(o)` is uncorrelated with every `N(p)`, `p ≤ o`, since
`Cov(D(o), N(p)) = 2Ī(p) = 2 Cov(N(o), N(p))`, hence independent of them (joint Gaussianity), with
law `𝒩(0, t(o) - 4Ī(o))`, whose exponential moment compensates the constants.

## Main statements

* `Incognita.P001.map_noiseStat`: `N(o) ∼ 𝒩(0, Ī(o))`.
* `Incognita.P001.setLIntegral_exp_diff_eq`: the change of density on `σ(N(p) : p ≤ o, t(p) > 0)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace Incognita.P001

open Incognita.StochasticBandits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)}

/-- `N(o) ∼ 𝒩(0, Ī(o))` for `t(o) > 0`. -/
lemma map_noiseStat (hP : LimitGame.IsStrongModel (Fin 2) P U Y) {o : Fin 2 → ℝ≥0}
    (ho : 0 < (o 0 : ℝ) + o 1) :
    P.map (fun ω ↦ TwoArm.noiseStat o (Y ω)) =
      gaussianReal 0 (TwoArm.infoClock 0 (o 0) (o 1)).toNNReal := by
  have := hP.isProbabilityMeasure
  have hG := isGaussianProcess_noiseStat hP
  rw [(hG.hasGaussianLaw_eval o).map_eq_gaussianReal, integral_noiseStat hP,
    ← covariance_self ((hG.hasGaussianLaw_eval o).aemeasurable),
    covariance_noiseStat_of_le hP le_rfl ho]

/-- `Cov(W_1(o_1) - W_2(o_2), N(p)) = (p_2 min(o_1, p_1) + p_1 min(o_2, p_2)) / t(p)`. -/
lemma covariance_diff_noiseStat (hP : LimitGame.IsStrongModel (Fin 2) P U Y)
    (o p : Fin 2 → ℝ≥0) :
    cov[fun ω ↦ Y ω 0 (o 0) - Y ω 1 (o 1), fun ω ↦ TwoArm.noiseStat p (Y ω); P] =
      ((p 1 : ℝ) * min (o 0 : ℝ) (p 0) + p 0 * min (o 1 : ℝ) (p 1)) / (p 0 + p 1) := by
  have := hP.isProbabilityMeasure
  have h0 : ∀ c s, MemLp (fun ω ↦ Y ω 0 s * c) 2 P := fun c s ↦ (memLp_paths hP 0 s).mul_const c
  have h1 : ∀ c s, MemLp (fun ω ↦ Y ω 1 s * c) 2 P := fun c s ↦ (memLp_paths hP 1 s).mul_const c
  simp only [TwoArm.noiseStat]
  rw [covariance_fun_div_right, covariance_fun_sub_fun_sub (memLp_paths hP 0 _)
    (memLp_paths hP 1 _) (h0 _ _) (h1 _ _)]
  simp only [covariance_mul_const_right, covariance_paths_self hP,
    covariance_paths_of_ne hP (show (0 : Fin 2) ≠ 1 by decide),
    covariance_paths_of_ne hP (show (1 : Fin 2) ≠ 0 by decide)]
  ring

/-- `Var(W_1(o_1) - W_2(o_2)) = o_1 + o_2`. -/
lemma covariance_diff_self (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (o : Fin 2 → ℝ≥0) :
    cov[fun ω ↦ Y ω 0 (o 0) - Y ω 1 (o 1), fun ω ↦ Y ω 0 (o 0) - Y ω 1 (o 1); P] =
      (o 0 : ℝ) + o 1 := by
  have := hP.isProbabilityMeasure
  rw [covariance_fun_sub_fun_sub (memLp_paths hP 0 _) (memLp_paths hP 1 _) (memLp_paths hP 0 _)
    (memLp_paths hP 1 _)]
  simp only [covariance_paths_self hP, covariance_paths_of_ne hP (show (0 : Fin 2) ≠ 1 by decide),
    covariance_paths_of_ne hP (show (1 : Fin 2) ≠ 0 by decide), min_self]
  ring

/-- `D(o) - 2N(o)` and the noises `N(p)`, `p ≤ o` with `t(p) > 0`, are jointly Gaussian. -/
lemma isGaussianProcess_diff_noiseStat (hP : LimitGame.IsStrongModel (Fin 2) P U Y)
    (o : Fin 2 → ℝ≥0) :
    IsGaussianProcess (Sum.elim
      (fun (_ : Unit) ω ↦ Y ω 0 (o 0) - Y ω 1 (o 1) - TwoArm.noiseStat o (Y ω) * 2)
      (fun (p : {p : Fin 2 → ℝ≥0 // p ≤ o ∧ 0 < (p 0 : ℝ) + p 1}) ω ↦
        TwoArm.noiseStat p.val (Y ω))) P := by
  classical
  refine (isGaussianProcess_paths hP).of_isGaussianProcess fun
    | .inl _ => ⟨{(0, o 0), (1, o 1)},
        { toFun x := x ⟨(0, o 0), by simp⟩ - x ⟨(1, o 1), by simp⟩ -
            (x ⟨(0, o 0), by simp⟩ * o 1 - x ⟨(1, o 1), by simp⟩ * o 0) / (o 0 + o 1) * 2
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        fun ω ↦ by simp [TwoArm.noiseStat, Finset.restrict_def]⟩
    | .inr p => ⟨{(0, p.val 0), (1, p.val 1)},
        { toFun x := (x ⟨(0, p.val 0), by simp⟩ * p.val 1 - x ⟨(1, p.val 1), by simp⟩ * p.val 0) /
            (p.val 0 + p.val 1)
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        fun ω ↦ by simp [TwoArm.noiseStat, Finset.restrict_def]⟩

/-- `D(o) - 2N(o)` is independent of `σ(N(p) : p ≤ o, t(p) > 0)`: jointly Gaussian and
uncorrelated, since `Cov(D(o), N(p)) = 2Ī(p) = 2 Cov(N(o), N(p))` for `p ≤ o`. -/
lemma indep_diff_noiseStat (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (o : Fin 2 → ℝ≥0) :
    Indep (MeasurableSpace.comap
        (fun ω ↦ Y ω 0 (o 0) - Y ω 1 (o 1) - TwoArm.noiseStat o (Y ω) * 2) inferInstance)
      (⨆ (p : Fin 2 → ℝ≥0) (_ : p ≤ o ∧ 0 < (p 0 : ℝ) + p 1),
        MeasurableSpace.comap (fun ω ↦ TwoArm.noiseStat p (Y ω)) inferInstance) P := by
  have := hP.isProbabilityMeasure
  have hGS := isGaussianProcess_diff_noiseStat hP o
  have hL : ∀ q, MemLp (fun ω ↦ TwoArm.noiseStat q (Y ω)) 2 P := fun q ↦
    ((isGaussianProcess_noiseStat hP).hasGaussianLaw_eval q).memLp_two
  have hD : MemLp (fun ω ↦ Y ω 0 (o 0) - Y ω 1 (o 1)) 2 P :=
    (memLp_paths hP 0 _).sub (memLp_paths hP 1 _)
  have hind : IndepFun
      (fun ω (_ : Unit) ↦ Y ω 0 (o 0) - Y ω 1 (o 1) - TwoArm.noiseStat o (Y ω) * 2)
      (fun ω (p : {p : Fin 2 → ℝ≥0 // p ≤ o ∧ 0 < (p 0 : ℝ) + p 1}) ↦
        TwoArm.noiseStat p.val (Y ω)) P := by
    refine hGS.indepFun_of_covariance_eq_zero (fun _ ↦ hGS.aemeasurable (.inl ()))
      (fun p ↦ hGS.aemeasurable (.inr p)) fun _ p ↦ ?_
    have hp0 : (0 : ℝ) < (p.val 0 : ℝ) + p.val 1 := p.property.2
    rw [covariance_fun_sub_left hD ((hL _).mul_const 2) (hL _), covariance_mul_const_left,
      covariance_diff_noiseStat hP, covariance_noiseStat_of_le hP p.property.1 p.property.2,
      min_eq_right (NNReal.coe_le_coe.2 (p.property.1 0)),
      min_eq_right (NNReal.coe_le_coe.2 (p.property.1 1)), TwoArm.infoClock]
    field_simp
    ring
  have hind' := (IndepFun_iff_Indep _ _ _).1 hind
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind' ?_) ?_
  · rw [show (fun ω ↦ Y ω 0 (o 0) - Y ω 1 (o 1) - TwoArm.noiseStat o (Y ω) * 2) =
        (fun f ↦ f ()) ∘ (fun ω (_ : Unit) ↦
          Y ω 0 (o 0) - Y ω 1 (o 1) - TwoArm.noiseStat o (Y ω) * 2) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply ()).comap_le
  · refine iSup_le fun p ↦ iSup_le fun hp ↦ ?_
    rw [show (fun ω ↦ TwoArm.noiseStat p (Y ω)) = (fun f ↦ f ⟨p, hp⟩) ∘
        (fun ω (q : {p : Fin 2 → ℝ≥0 // p ≤ o ∧ 0 < (p 0 : ℝ) + p 1}) ↦
          TwoArm.noiseStat q.val (Y ω)) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

/-- `D(o) - 2N(o) ∼ 𝒩(0, t(o) - 4Ī(o))`. -/
lemma map_diff_noiseStat (hP : LimitGame.IsStrongModel (Fin 2) P U Y) {o : Fin 2 → ℝ≥0}
    (ho : 0 < (o 0 : ℝ) + o 1) :
    P.map (fun ω ↦ Y ω 0 (o 0) - Y ω 1 (o 1) - TwoArm.noiseStat o (Y ω) * 2) =
      gaussianReal 0 ((o 0 : ℝ) + o 1 - 4 * TwoArm.infoClock 0 (o 0) (o 1)).toNNReal := by
  have := hP.isProbabilityMeasure
  have hGS := isGaussianProcess_diff_noiseStat hP o
  have hL : MemLp (fun ω ↦ TwoArm.noiseStat o (Y ω)) 2 P :=
    ((isGaussianProcess_noiseStat hP).hasGaussianLaw_eval o).memLp_two
  have hD : MemLp (fun ω ↦ Y ω 0 (o 0) - Y ω 1 (o 1)) 2 P :=
    (memLp_paths hP 0 _).sub (memLp_paths hP 1 _)
  have hI : ∀ k s, Integrable (fun ω ↦ Y ω k s) P := fun k s ↦ (hP.brownian k).integrable_eval s
  have hE : ∀ k s, ∫ ω, Y ω k s ∂P = 0 := fun k s ↦ (hP.brownian k).integral_eval s
  have hlaw := (hGS.hasGaussianLaw_eval (.inl ())).map_eq_gaussianReal
  simp only [Sum.elim_inl] at hlaw
  rw [hlaw, ← covariance_self
      (X := fun ω ↦ Y ω 0 (o 0) - Y ω 1 (o 1) - TwoArm.noiseStat o (Y ω) * 2)
      ((hD.sub (hL.mul_const 2)).aemeasurable),
    covariance_fun_sub_fun_sub hD (hL.mul_const 2) hD (hL.mul_const 2)]
  have hmean : ∫ ω, (Y ω 0 (o 0) - Y ω 1 (o 1) - TwoArm.noiseStat o (Y ω) * 2) ∂P = 0 := by
    have h1 : Integrable (fun ω ↦ Y ω 0 (o 0) - Y ω 1 (o 1)) P := (hI 0 _).sub (hI 1 _)
    have h2 : Integrable (fun ω ↦ TwoArm.noiseStat o (Y ω) * 2) P :=
      (hL.integrable one_le_two).mul_const 2
    rw [integral_sub h1 h2, integral_sub (hI 0 _) (hI 1 _), integral_mul_const, hE, hE,
      integral_noiseStat hP]
    simp
  rw [hmean]
  simp only [covariance_mul_const_left, covariance_mul_const_right, covariance_diff_self hP,
    covariance_diff_noiseStat hP, covariance_noiseStat_of_le hP le_rfl ho]
  rw [covariance_comm, covariance_diff_noiseStat hP, min_self, min_self, TwoArm.infoClock]
  congr 2
  field_simp
  ring

/-- **The change of density of Step 2** [INC-P001, Lemma `lem:K2-dp`, Step 2]: on the events `E` of
`σ(N(p) : p ≤ o, t(p) > 0)`, `t(o) > 0`, the Cameron–Martin density
`exp(v D(o) - v² t(o)/2)` of the instance `(v, -v)` on the paths observed up to `o` integrates as
`exp(2v N(o) - 2v² Ī(o))`: write the former as the latter times `exp(v (D(o) - 2N(o)))` times a
constant, and use the independence and the law of `D(o) - 2N(o)` (`indep_diff_noiseStat`,
`map_diff_noiseStat`). -/
theorem setLIntegral_exp_diff_eq (hP : LimitGame.IsStrongModel (Fin 2) P U Y)
    {o : Fin 2 → ℝ≥0} (ho : 0 < (o 0 : ℝ) + o 1) (v : ℝ) {E : Set Ω}
    (hE : MeasurableSet[⨆ (p : Fin 2 → ℝ≥0) (_ : p ≤ o ∧ 0 < (p 0 : ℝ) + p 1),
      MeasurableSpace.comap (fun ω ↦ TwoArm.noiseStat p (Y ω)) inferInstance] E) :
    ∫⁻ ω in E, ENNReal.ofReal
        (Real.exp (v * (Y ω 0 (o 0) - Y ω 1 (o 1)) - v ^ 2 * ((o 0 : ℝ) + o 1) / 2)) ∂P =
      ∫⁻ ω in E, ENNReal.ofReal (Real.exp
        (2 * v * TwoArm.noiseStat o (Y ω) - 2 * v ^ 2 * TwoArm.infoClock 0 (o 0) (o 1))) ∂P := by
  have := hP.isProbabilityMeasure
  set I := TwoArm.infoClock 0 (o 0) (o 1)
  set Z : Ω → ℝ := fun ω ↦ Y ω 0 (o 0) - Y ω 1 (o 1) - TwoArm.noiseStat o (Y ω) * 2 with hZ
  have hNm : ∀ p, Measurable fun ω ↦ TwoArm.noiseStat p (Y ω) := fun p ↦ by
    have h0 := ((continuous_eval_const (p 0)).measurable.comp (measurable_pi_apply 0)).comp
      hP.measurable_Y
    have h1 := ((continuous_eval_const (p 1)).measurable.comp (measurable_pi_apply 1)).comp
      hP.measurable_Y
    exact ((h0.mul_const _).sub (h1.mul_const _)).div_const _
  have hG : (⨆ (p : Fin 2 → ℝ≥0) (_ : p ≤ o ∧ 0 < (p 0 : ℝ) + p 1),
      MeasurableSpace.comap (fun ω ↦ TwoArm.noiseStat p (Y ω)) inferInstance) ≤
      ‹MeasurableSpace Ω› := iSup₂_le fun p _ ↦ (hNm p).comap_le
  have hEm : MeasurableSet E := hG E hE
  have hNG : Measurable[(⨆ (p : Fin 2 → ℝ≥0) (_ : p ≤ o ∧ 0 < (p 0 : ℝ) + p 1),
      MeasurableSpace.comap (fun ω ↦ TwoArm.noiseStat p (Y ω)) inferInstance)]
      fun ω ↦ TwoArm.noiseStat o (Y ω) :=
    Measurable.of_comap_le (le_iSup₂_of_le (f := fun p (_ : p ≤ o ∧ 0 < (p 0 : ℝ) + p 1) ↦
      MeasurableSpace.comap (fun ω ↦ TwoArm.noiseStat p (Y ω)) inferInstance) o ⟨le_rfl, ho⟩ le_rfl)
  have hZm : Measurable Z := by
    have h0 := ((continuous_eval_const (o 0)).measurable.comp (measurable_pi_apply 0)).comp
      hP.measurable_Y
    have h1 := ((continuous_eval_const (o 1)).measurable.comp (measurable_pi_apply 1)).comp
      hP.measurable_Y
    exact (h0.sub h1).sub ((hNm o).mul_const 2)
  -- the variance of `Z` is nonnegative
  have hσ : 0 ≤ (o 0 : ℝ) + o 1 - 4 * I := by
    have e : (o 0 : ℝ) + o 1 - 4 * I = ((o 0 : ℝ) - o 1) ^ 2 / ((o 0 : ℝ) + o 1) := by
      simp only [I, TwoArm.infoClock_zero]
      field_simp
      ring
    rw [e]
    positivity
  set f : Ω → ℝ≥0∞ := E.indicator fun ω ↦
    ENNReal.ofReal (Real.exp (2 * v * TwoArm.noiseStat o (Y ω) - 2 * v ^ 2 * I)) with hf
  set g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (v * Z ω)) with hg
  have hfm : Measurable[(⨆ (p : Fin 2 → ℝ≥0) (_ : p ≤ o ∧ 0 < (p 0 : ℝ) + p 1),
      MeasurableSpace.comap (fun ω ↦ TwoArm.noiseStat p (Y ω)) inferInstance)] f :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul hNG).sub measurable_const))).indicator hE
  have hgm : Measurable[MeasurableSpace.comap Z inferInstance] g :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (comap_measurable Z)))
  -- the exponential moment of `Z`
  have hmgf : ∫⁻ ω, g ω ∂P =
      ENNReal.ofReal (Real.exp (((o 0 : ℝ) + o 1 - 4 * I) * v ^ 2 / 2)) := by
    have hm := lintegral_map (μ := P) (f := fun x ↦ ENNReal.ofReal (Real.exp (v * x)))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
        measurable_id))) hZm
    rw [map_diff_noiseStat hP ho] at hm
    rw [hg, ← hm, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal v)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    have := congrFun (mgf_id_gaussianReal (μ := 0)
      (v := ((o 0 : ℝ) + o 1 - 4 * I).toNNReal)) v
    simp only [mgf, id, Real.coe_toNNReal _ hσ] at this
    rw [this]
    ring_nf
  -- the pointwise factorization
  have hpt : ∀ ω, E.indicator (fun ω ↦ ENNReal.ofReal
      (Real.exp (v * (Y ω 0 (o 0) - Y ω 1 (o 1)) - v ^ 2 * ((o 0 : ℝ) + o 1) / 2))) ω =
      f ω * g ω * ENNReal.ofReal (Real.exp (2 * v ^ 2 * I - v ^ 2 * ((o 0 : ℝ) + o 1) / 2)) := by
    intro ω
    by_cases hω : ω ∈ E
    · simp only [hf, hg, Set.indicator_of_mem hω]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      simp only [hZ]
      ring
    · simp [hf, Set.indicator_of_notMem hω]
  rw [← lintegral_indicator hEm, lintegral_congr hpt, lintegral_mul_const (f := fun ω ↦ f ω * g ω) _
    ((hfm.mono hG le_rfl).mul (hgm.mono hZm.comap_le le_rfl)),
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hG hZm.comap_le
      (indep_diff_noiseStat hP o).symm hfm hgm, hmgf, mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← lintegral_indicator hEm]
  convert mul_one _ using 2
  rw [show ((o 0 : ℝ) + o 1 - 4 * I) * v ^ 2 / 2 + (2 * v ^ 2 * I - v ^ 2 * ((o 0 : ℝ) + o 1) / 2)
    = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]

end Incognita.P001
