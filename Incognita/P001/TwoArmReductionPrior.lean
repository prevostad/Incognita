/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Distributions.Gaussian.IsGaussianProcess
public import Incognita.ForMathlib.Probability.Independence.Basic
public import Incognita.P001.TwoArmReduction
public import Incognita.P001.TwoArmReductionFixed
public import LeanMachineLearning.ForMathlib.Probability.Independence.Basic
public import TauCeti.Probability.Independence.Sup

/-! # P001, `lem:K2-gauss`(ii): the proper prior on the common mean

The proof of the frozen statement `Incognita.Statements.P001.twoArm_reduction_prior`. For a strong
model `(P, U, Y)` with the two arms `Fin 2` and `λ > 0`, `ℚ = ℙ_0` is the image of
`μ = 𝒩(0, 1/λ) ⊗ P` by `(m, ω) ↦ (U(ω), (s ↦ m s + Y_k(ω)(s))_k)`.

* The density of `ℙ_v` with respect to `ℚ` on `𝒦_o` is `priorLaw_eq_setLIntegral`, proved with
  `lem:K2-gauss`(i) and `lem:K2-cost`.
* **The increment.** The paper's Step 2 identifies the conditional law of `U^λ(o')` given `𝒦_o`
  through the martingale of likelihood ratios. The Lean proof computes covariances instead, as in
  Step 3 for `λ = 0`: under `μ` the paths `X(k, s) = m s + W_k(s)` form a Gaussian process
  (`isGaussianProcess_meanPaths`) with `Cov(X(k, s), X(l, t)) = st/λ + [k = l] min(s, t)`
  (`covariance_meanPaths`); `U^λ(p)` is linear in `X(0, p_1)`, `X(1, p_2)` (`statU_eq_add`), and
  `Cov(U^λ(p), X(k, s)) = ±s/2` for `s ≤ p_k`, whatever `p` (`covariance_statU_meanPaths_of_le`).
  So the increment `U^λ(o') - U^λ(o)` is uncorrelated with every observed value `X(k, s)`,
  `s ≤ o_k`, hence independent of them; it is centered with variance `I^λ(o') - I^λ(o)`
  (`covariance_statU_statU`). The randomization `ζ` is independent of `(m, W)` (LML's
  `ProbabilityTheory.IndepFun.snd_prod`), which adds it to the past (Tau Ceti's
  `ProbabilityTheory.Indep.sup_left`).

## Main statements

* `Incognita.P001.twoArm_reduction_prior` [INC-P001, Lemma `lem:K2-gauss`(ii)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.TwoArm

/-- With the half-gap `0`, the drifted path of arm `k` is `s ↦ m s + y_k(s)`. -/
lemma drift_mean_apply (m : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)) (k : Fin 2) (s : ℝ≥0) :
    LimitGame.drift (Fin 2) ![m + 0, m - 0] y k s = m * s + y k s := by
  fin_cases k <;> simp [LimitGame.drift]

/-- `U^λ(p)` is linear in the two observed values:
`U^λ(p) = y_1(p_1) (p_2 + λ/2)/(t(p) + λ) - y_2(p_2) (p_1 + λ/2)/(t(p) + λ)`. -/
lemma statU_eq_add (lam : ℝ) (p : Fin 2 → ℝ≥0) (hp : 0 < (p 0 : ℝ) + p 1 + lam)
    (y : Fin 2 → C(ℝ≥0, ℝ)) :
    statU lam p y = y 0 (p 0) * ((p 1 + lam / 2) / (p 0 + p 1 + lam)) +
      y 1 (p 1) * (-(p 0 + lam / 2) / (p 0 + p 1 + lam)) := by
  simp only [statU]
  field_simp
  ring

section MeanPaths

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)} {lam : ℝ}

/-- Under `𝒩(0, 1/λ) ⊗ P`, the paths `X(k, s) = m s + W_k(s)` form a Gaussian process: `m` and the
Brownian paths are independent and Gaussian. -/
lemma isGaussianProcess_meanPaths (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (lam : ℝ) :
    IsGaussianProcess (fun (q : Fin 2 × ℝ≥0) (x : ℝ × Ω) ↦ x.1 * q.2 + Y x.2 q.1 q.2)
      ((gaussianReal 0 (1 / lam).toNNReal).prod P) := by
  have := hP.isProbabilityMeasure
  set ν := gaussianReal 0 (1 / lam).toNNReal
  have h1 : IsGaussianProcess (fun (_ : Unit) (x : ℝ × Ω) ↦ x.1) (ν.prod P) := by
    have h : IsGaussianProcess (fun (_ : Unit) (m : ℝ) ↦ m) ν :=
      ⟨fun I ↦ (IsGaussian.hasGaussianLaw_id.map
        (ContinuousLinearMap.pi fun (_ : I) ↦ ContinuousLinearMap.id ℝ ℝ) :
          HasGaussianLaw (⇑(ContinuousLinearMap.pi fun (_ : I) ↦ ContinuousLinearMap.id ℝ ℝ) ∘ id)
            ν)⟩
    exact h.comp_measurePreserving measurePreserving_fst
  have h2 : IsGaussianProcess (fun (q : Fin 2 × ℝ≥0) (x : ℝ × Ω) ↦ Y x.2 q.1 q.2) (ν.prod P) :=
    (isGaussianProcess_paths hP).comp_measurePreserving measurePreserving_snd
  have hind : IndepFun (fun (x : ℝ × Ω) (_ : Unit) ↦ x.1)
      (fun (x : ℝ × Ω) (q : Fin 2 × ℝ≥0) ↦ Y x.2 q.1 q.2) (ν.prod P) :=
    indepFun_prod (X := fun (m : ℝ) (_ : Unit) ↦ m) (Y := fun ω (q : Fin 2 × ℝ≥0) ↦ Y ω q.1 q.2)
      (measurable_pi_iff.2 fun _ ↦ measurable_id)
      (measurable_pi_iff.2 fun q ↦ ((continuous_eval_const q.2).measurable.comp
        (measurable_pi_apply q.1)).comp hP.measurable_Y)
  refine (IndepFun.isGaussianProcess h1 h2 hind).of_isGaussianProcess fun q ↦
    ⟨{.inl (), .inr q},
      { toFun v := v ⟨.inl (), by simp⟩ * q.2 + v ⟨.inr q, by simp⟩
        map_add' v w := by simp only [Pi.add_apply]; ring
        map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }, ?_⟩
  intro x
  simp [Finset.restrict_def]

/-- The covariance of the paths under `𝒩(0, 1/λ) ⊗ P`:
`Cov(m s + W_k(s), m t + W_l(t)) = st/λ + [k = l] min(s, t)`. -/
lemma covariance_meanPaths (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (hlam : 0 < lam)
    (k l : Fin 2) (s t : ℝ≥0) :
    cov[fun x : ℝ × Ω ↦ x.1 * s + Y x.2 k s, fun x ↦ x.1 * t + Y x.2 l t;
        (gaussianReal 0 (1 / lam).toNNReal).prod P] =
      s * t / lam + if k = l then min (s : ℝ) t else 0 := by
  have := hP.isProbabilityMeasure
  set ν := gaussianReal 0 (1 / lam).toNNReal
  have hν : MemLp (fun m : ℝ ↦ m) 2 ν := memLp_id_gaussianReal' 2 (by simp)
  have hm : ∀ c : ℝ, MemLp (fun x : ℝ × Ω ↦ x.1 * c) 2 (ν.prod P) := fun c ↦
    (hν.comp_measurePreserving measurePreserving_fst).mul_const c
  have hy' : ∀ k s, MemLp (fun ω ↦ Y ω k s) 2 P := memLp_paths hP
  have hy : ∀ k s, MemLp (fun x : ℝ × Ω ↦ Y x.2 k s) 2 (ν.prod P) := fun k s ↦
    (hy' k s).comp_measurePreserving measurePreserving_snd
  have hcross : ∀ (c : ℝ) k s, cov[fun x : ℝ × Ω ↦ x.1 * c, fun x ↦ Y x.2 k s; ν.prod P] = 0 :=
    fun c k s ↦ covariance_fst_snd_prod (X := fun m : ℝ ↦ m * c) (Y := fun ω ↦ Y ω k s)
      (hν.mul_const c) (memLp_paths hP k s)
  have hvar : cov[fun x : ℝ × Ω ↦ x.1, fun x ↦ x.1; ν.prod P] = 1 / lam := by
    have h := covariance_map_fun (μ := ν.prod P) (X := id) (Y := id) (Z := Prod.fst)
      aestronglyMeasurable_id aestronglyMeasurable_id measurable_fst.aemeasurable
    rw [measurePreserving_fst.map_eq, covariance_self aemeasurable_id, variance_id_gaussianReal,
      Real.coe_toNNReal _ (by positivity)] at h
    exact h.symm
  have hpaths : cov[fun x : ℝ × Ω ↦ Y x.2 k s, fun x ↦ Y x.2 l t; ν.prod P] =
      cov[fun ω ↦ Y ω k s, fun ω ↦ Y ω l t; P] := by
    have h := covariance_map_fun (μ := ν.prod P) (X := fun ω ↦ Y ω k s) (Y := fun ω ↦ Y ω l t)
      (Z := Prod.snd) (by rw [measurePreserving_snd.map_eq]; exact (hy' k s).aestronglyMeasurable)
      (by rw [measurePreserving_snd.map_eq]; exact (hy' l t).aestronglyMeasurable)
      measurable_snd.aemeasurable
    rw [measurePreserving_snd.map_eq] at h
    exact h.symm
  rw [show (fun x : ℝ × Ω ↦ x.1 * s + Y x.2 k s) =
      (fun x : ℝ × Ω ↦ x.1 * s) + (fun x : ℝ × Ω ↦ Y x.2 k s) from rfl,
    show (fun x : ℝ × Ω ↦ x.1 * t + Y x.2 l t) =
      (fun x : ℝ × Ω ↦ x.1 * t) + (fun x : ℝ × Ω ↦ Y x.2 l t) from rfl,
    covariance_add_left (hm _) (hy _ _) ((hm _).add (hy _ _)),
    covariance_add_right (hm _) (hm _) (hy _ _), covariance_add_right (hy _ _) (hm _) (hy _ _),
    hcross, covariance_comm (fun x : ℝ × Ω ↦ Y x.2 k s) (fun x ↦ x.1 * t), hcross, hpaths,
    covariance_mul_const_left, covariance_mul_const_right, hvar]
  split_ifs with hkl
  · subst hkl
    rw [covariance_paths_self hP]
    ring
  · rw [covariance_paths_of_ne hP hkl]
    ring

/-- The paths `m s + W_k(s)` are square integrable under `𝒩(0, 1/λ) ⊗ P`. -/
lemma memLp_meanPaths (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (k : Fin 2) (s : ℝ≥0) :
    MemLp (fun x : ℝ × Ω ↦ x.1 * s + Y x.2 k s) 2 ((gaussianReal 0 (1 / lam).toNNReal).prod P) :=
  ((isGaussianProcess_meanPaths hP lam).hasGaussianLaw_eval (k, s)).memLp_two

/-- The paths `m s + W_k(s)` are centered under `𝒩(0, 1/λ) ⊗ P`. -/
lemma integral_meanPaths (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (k : Fin 2) (s : ℝ≥0) :
    ∫ x, x.1 * s + Y x.2 k s ∂(gaussianReal 0 (1 / lam).toNNReal).prod P = 0 := by
  have := hP.isProbabilityMeasure
  have hν : MemLp (fun m : ℝ ↦ m) 2 (gaussianReal 0 (1 / lam).toNNReal) :=
    memLp_id_gaussianReal' 2 (by simp)
  have h1 : Integrable (fun x : ℝ × Ω ↦ x.1 * s) ((gaussianReal 0 (1 / lam).toNNReal).prod P) :=
    ((hν.comp_measurePreserving measurePreserving_fst).integrable one_le_two).mul_const _
  have h2 : Integrable (fun x : ℝ × Ω ↦ Y x.2 k s) ((gaussianReal 0 (1 / lam).toNNReal).prod P) :=
    ((memLp_paths hP k s).comp_measurePreserving measurePreserving_snd).integrable one_le_two
  rw [integral_add h1 h2, integral_mul_const]
  simp only [integral_fun_fst (f := fun m : ℝ ↦ m), integral_fun_snd (f := fun ω ↦ Y ω k s),
    integral_id_gaussianReal, (hP.brownian k).integral_eval]
  simp

omit [MeasurableSpace Ω] in
/-- Under `𝒩(0, 1/λ) ⊗ P`, the statistic `U^λ(p)` of the paths `m s + W_k(s)` is
`X(0, p_1) (p_2 + λ/2)/(t(p) + λ) - X(1, p_2) (p_1 + λ/2)/(t(p) + λ)`. -/
lemma statU_meanPaths_eq (hlam : 0 < lam) (p : Fin 2 → ℝ≥0) :
    (fun x : ℝ × Ω ↦ statU lam p (LimitGame.drift (Fin 2) ![x.1 + 0, x.1 - 0] (Y x.2))) =
      (fun x ↦ (x.1 * p 0 + Y x.2 0 (p 0)) * ((p 1 + lam / 2) / (p 0 + p 1 + lam))) +
        fun x ↦ (x.1 * p 1 + Y x.2 1 (p 1)) * (-(p 0 + lam / 2) / (p 0 + p 1 + lam)) := by
  funext x
  rw [statU_eq_add lam p (by positivity), drift_mean_apply, drift_mean_apply]
  rfl

/-- `U^λ(p)` is square integrable under `𝒩(0, 1/λ) ⊗ P`. -/
lemma memLp_statU_meanPaths (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (hlam : 0 < lam)
    (p : Fin 2 → ℝ≥0) :
    MemLp (fun x : ℝ × Ω ↦ statU lam p (LimitGame.drift (Fin 2) ![x.1 + 0, x.1 - 0] (Y x.2))) 2
      ((gaussianReal 0 (1 / lam).toNNReal).prod P) := by
  have := hP.isProbabilityMeasure
  rw [statU_meanPaths_eq hlam p]
  exact ((memLp_meanPaths hP 0 (p 0)).mul_const _).add ((memLp_meanPaths hP 1 (p 1)).mul_const _)

/-- `U^λ(p)` is centered under `𝒩(0, 1/λ) ⊗ P`. -/
lemma integral_statU_meanPaths (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (hlam : 0 < lam)
    (p : Fin 2 → ℝ≥0) :
    ∫ x, statU lam p (LimitGame.drift (Fin 2) ![x.1 + 0, x.1 - 0] (Y x.2))
      ∂(gaussianReal 0 (1 / lam).toNNReal).prod P = 0 := by
  have := hP.isProbabilityMeasure
  rw [statU_meanPaths_eq hlam p, Pi.add_def, integral_add
    ((memLp_meanPaths hP 0 (p 0)).integrable one_le_two |>.mul_const _)
    ((memLp_meanPaths hP 1 (p 1)).integrable one_le_two |>.mul_const _),
    integral_mul_const, integral_mul_const, integral_meanPaths hP, integral_meanPaths hP]
  simp

/-- For `s ≤ p_k`, `Cov(U^λ(p), m s + W_k(s)) = s/2` for the arm `k = 1` of the paper and `-s/2`
for the arm `k = 2`, whatever `p`. -/
lemma covariance_statU_meanPaths_of_le (hP : LimitGame.IsStrongModel (Fin 2) P U Y)
    (hlam : 0 < lam) (p : Fin 2 → ℝ≥0) (k : Fin 2) (s : ℝ≥0) (hs : s ≤ p k) :
    cov[fun x : ℝ × Ω ↦ statU lam p (LimitGame.drift (Fin 2) ![x.1 + 0, x.1 - 0] (Y x.2)),
        fun x ↦ x.1 * s + Y x.2 k s; (gaussianReal 0 (1 / lam).toNNReal).prod P] =
      s / 2 * ![1, -1] k := by
  have := hP.isProbabilityMeasure
  have hp : 0 < (p 0 : ℝ) + p 1 + lam := by positivity
  have hs' : (s : ℝ) ≤ p k := hs
  rw [statU_meanPaths_eq hlam p, covariance_add_left ((memLp_meanPaths hP 0 (p 0)).mul_const _)
      ((memLp_meanPaths hP 1 (p 1)).mul_const _) (memLp_meanPaths hP k s),
    covariance_mul_const_left, covariance_mul_const_left, covariance_meanPaths hP hlam,
    covariance_meanPaths hP hlam]
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero,
      Matrix.cons_val_zero, mul_one] at hs' ⊢
    rw [min_eq_right hs']
    field_simp
    ring
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, mul_one] at hs' ⊢
    rw [min_eq_right hs']
    field_simp
    ring

/-- For `p ≤ p'`, `Cov(U^λ(p'), U^λ(p)) = I^λ(p)` under `𝒩(0, 1/λ) ⊗ P`. -/
lemma covariance_statU_statU (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (hlam : 0 < lam)
    {p p' : Fin 2 → ℝ≥0} (hpp' : p ≤ p') :
    cov[fun x : ℝ × Ω ↦ statU lam p' (LimitGame.drift (Fin 2) ![x.1 + 0, x.1 - 0] (Y x.2)),
        fun x ↦ statU lam p (LimitGame.drift (Fin 2) ![x.1 + 0, x.1 - 0] (Y x.2));
        (gaussianReal 0 (1 / lam).toNNReal).prod P] =
      infoClock lam (p 0) (p 1) := by
  have := hP.isProbabilityMeasure
  have hp : 0 < (p 0 : ℝ) + p 1 + lam := by positivity
  rw [statU_meanPaths_eq hlam p, covariance_add_right (memLp_statU_meanPaths hP hlam p')
      ((memLp_meanPaths hP 0 (p 0)).mul_const _) ((memLp_meanPaths hP 1 (p 1)).mul_const _),
    covariance_mul_const_right, covariance_mul_const_right,
    covariance_statU_meanPaths_of_le hP hlam p' 0 (p 0) (hpp' 0),
    covariance_statU_meanPaths_of_le hP hlam p' 1 (p 1) (hpp' 1), infoClock]
  simp only [Fin.isValue, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_neg]
  field_simp
  ring

end MeanPaths

/-- [INC-P001, Lemma `lem:K2-gauss`(ii)] Let `λ > 0` and let `o ≤ o'` be deterministic observation
points. Let `ℙ_v` be the law of the data and of `ζ` when `m ∼ 𝒩(0, 1/λ)` and the half-gap is `v`,
and `ℚ := ℙ_0`. Then `dℙ_v/dℚ` on `𝒦_o` is `exp(2v U^λ(o) - 2v² I^λ(o))`; under `ℚ` the increment
`U^λ(o') - U^λ(o)` is independent of `𝒦_o`, with law `𝒩(0, I^λ(o') - I^λ(o))`; and
`U^λ(0) = I^λ(0) = 0`.

The density is `priorLaw_eq_setLIntegral`. For the increment, the paper's Step 2 uses the martingale
of likelihood ratios; here, as in its Step 3, the increment is uncorrelated with the observed values
of the jointly Gaussian paths (`covariance_statU_meanPaths_of_le`), hence independent of them, and
`ζ` is independent of the paths and of the common mean (LML's `IndepFun.snd_prod`). -/
theorem twoArm_reduction_prior
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (lam : ℝ) (hlam : 0 < lam) (o o' : Fin 2 → NNReal) (hoo' : o ≤ o') :
    (∀ (v : ℝ) (E : Set (ℝ × (Fin 2 → ContinuousMap NNReal ℝ))),
      @MeasurableSet _ (Incognita.StochasticBandits.TwoArm.obsSigma o) E →
        Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam v E =
          ∫⁻ x in E, ENNReal.ofReal
            (Real.exp (2 * v * Incognita.StochasticBandits.TwoArm.statU lam o x.2 -
              2 * v ^ 2 * Incognita.StochasticBandits.TwoArm.infoClock lam (o 0) (o 1)))
            ∂Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam 0) ∧
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun x : ℝ × (Fin 2 → ContinuousMap NNReal ℝ) ↦
        Incognita.StochasticBandits.TwoArm.statU lam o' x.2 -
          Incognita.StochasticBandits.TwoArm.statU lam o x.2) inferInstance)
      (Incognita.StochasticBandits.TwoArm.obsSigma o)
      (Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam 0) ∧
    (Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam 0).map
        (fun x ↦ Incognita.StochasticBandits.TwoArm.statU lam o' x.2 -
          Incognita.StochasticBandits.TwoArm.statU lam o x.2) =
      ProbabilityTheory.gaussianReal 0
        (Incognita.StochasticBandits.TwoArm.infoClock lam (o' 0) (o' 1) -
          Incognita.StochasticBandits.TwoArm.infoClock lam (o 0) (o 1)).toNNReal ∧
    (∀ᵐ x ∂Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam 0,
      Incognita.StochasticBandits.TwoArm.statU lam 0 x.2 = 0) ∧
    Incognita.StochasticBandits.TwoArm.infoClock lam 0 0 = 0 := by
  have := hP.isProbabilityMeasure
  set μ := (gaussianReal 0 (1 / lam).toNNReal).prod P with hμ
  set φ : ℝ × Ω → ℝ × (Fin 2 → C(ℝ≥0, ℝ)) :=
    fun x ↦ (U x.2, LimitGame.drift (Fin 2) ![x.1 + 0, x.1 - 0] (Y x.2)) with hφdef
  have hφ : Measurable φ := measurable_priorLaw_map hP 0
  have hQ : priorLaw P U Y lam 0 = μ.map φ := by
    simp only [priorLaw, meanPrior, hlam.ne', ite_false]
    rfl
  set F : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ := fun x ↦ statU lam o' x.2 - statU lam o x.2 with hFdef
  have hFm : Measurable F :=
    ((measurable_obsSigma_statU lam o').mono (obsSigma_le o') le_rfl).sub
      ((measurable_obsSigma_statU lam o).mono (obsSigma_le o) le_rfl)
  set SU : (Fin 2 → ℝ≥0) → ℝ × Ω → ℝ :=
    fun p x ↦ statU lam p (LimitGame.drift (Fin 2) ![x.1 + 0, x.1 - 0] (Y x.2)) with hSU
  have hFφ : F ∘ φ = fun x ↦ SU o' x - SU o x := rfl
  -- the past: the observed values `m s + W_k(s)`, `s ≤ o_k`
  set past : ℝ × Ω → {q : Fin 2 × ℝ≥0 // q.2 ≤ o q.1} → ℝ :=
    fun x q ↦ x.1 * q.val.2 + Y x.2 q.val.1 q.val.2 with hpast
  have hG := isGaussianProcess_meanPaths hP lam
  have hp : ∀ p : Fin 2 → ℝ≥0, 0 < (p 0 : ℝ) + p 1 + lam := fun p ↦ by positivity
  have hGS : IsGaussianProcess (Sum.elim (fun (_ : Unit) x ↦ SU o' x - SU o x)
      (fun (q : {q : Fin 2 × ℝ≥0 // q.2 ≤ o q.1}) x ↦ past x q)) μ :=
    hG.of_isGaussianProcess fun
      | .inl _ => ⟨{(0, o' 0), (1, o' 1), (0, o 0), (1, o 1)},
          { toFun v := v ⟨(0, o' 0), by simp⟩ * ((o' 1 + lam / 2) / (o' 0 + o' 1 + lam)) +
              v ⟨(1, o' 1), by simp⟩ * (-(o' 0 + lam / 2) / (o' 0 + o' 1 + lam)) -
              (v ⟨(0, o 0), by simp⟩ * ((o 1 + lam / 2) / (o 0 + o 1 + lam)) +
                v ⟨(1, o 1), by simp⟩ * (-(o 0 + lam / 2) / (o 0 + o 1 + lam)))
            map_add' v w := by simp only [Pi.add_apply]; ring
            map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
          fun x ↦ by
            simp only [Sum.elim_inl, hSU, statU_eq_add lam o' (hp o'), statU_eq_add lam o (hp o),
              drift_mean_apply]
            rfl⟩
      | .inr (q : {q : Fin 2 × ℝ≥0 // q.2 ≤ o q.1}) => ⟨{q.val},
          { toFun v := v ⟨q.val, by simp⟩
            map_add' v w := rfl
            map_smul' c v := rfl },
          fun x ↦ rfl⟩
  have hL : ∀ p, MemLp (SU p) 2 μ := memLp_statU_meanPaths hP hlam
  have hZ : HasGaussianLaw (fun x ↦ SU o' x - SU o x) μ := hGS.hasGaussianLaw_eval (.inl ())
  refine ⟨fun v E hE ↦ priorLaw_eq_setLIntegral hP hlam o v hE, ?_, ?_, ?_, by simp [infoClock]⟩
  · -- independence
    rw [hQ, indep_map_iff hφ hFm.comap_le (obsSigma_le o), MeasurableSpace.comap_comp, hFφ]
    have hcov : ∀ q : {q : Fin 2 × ℝ≥0 // q.2 ≤ o q.1},
        cov[fun x ↦ SU o' x - SU o x, fun x ↦ past x q; μ] = 0 := fun q ↦ by
      rw [covariance_fun_sub_left (hL o') (hL o) (memLp_meanPaths hP q.val.1 q.val.2),
        covariance_statU_meanPaths_of_le hP hlam o' q.val.1 q.val.2 (q.property.trans (hoo' _)),
        covariance_statU_meanPaths_of_le hP hlam o q.val.1 q.val.2 q.property, sub_self]
    have hind := (IndepFun_iff_Indep _ _ _).1 (hGS.indepFun_of_covariance_eq_zero
      (fun _ ↦ hGS.aemeasurable (.inl ())) (fun q ↦ hGS.aemeasurable (.inr q))
      fun _ q ↦ hcov q)
    have hZle : MeasurableSpace.comap (fun x ↦ SU o' x - SU o x) inferInstance ≤
        MeasurableSpace.comap (fun x ↦ fun (_ : Unit) ↦ SU o' x - SU o x) inferInstance := by
      rw [show (fun x ↦ SU o' x - SU o x) =
          (fun f ↦ f ()) ∘ (fun x (_ : Unit) ↦ SU o' x - SU o x) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply ()).comap_le
    have h1 := indep_of_indep_of_le_left hind hZle
    -- everything but `ζ` is a function of the mean and of the paths
    have hWm : Measurable fun x : ℝ × Ω ↦ (x.1, Y x.2) :=
      measurable_fst.prodMk (hP.measurable_Y.comp measurable_snd)
    have hζle := (show Measurable fun x : ℝ × Ω ↦ U x.2 from
      hP.measurable_U.comp measurable_snd).comap_le
    set mW := MeasurableSpace.comap (fun x : ℝ × Ω ↦ (x.1, Y x.2)) inferInstance with hmW
    have hX : ∀ k s, Measurable[mW] fun x : ℝ × Ω ↦ x.1 * s + Y x.2 k s := fun k s ↦
      ((measurable_fst.comp (comap_measurable _)).mul_const _).add
        ((((continuous_eval_const s).measurable.comp (measurable_pi_apply k)).comp
          measurable_snd).comp (comap_measurable _))
    have hpastW : MeasurableSpace.comap past inferInstance ≤ mW :=
      (show Measurable[mW] past from
        measurable_pi_iff.2 fun (q : {q : Fin 2 × ℝ≥0 // q.2 ≤ o q.1}) ↦
          hX q.val.1 q.val.2).comap_le
    have hZW : MeasurableSpace.comap (fun x ↦ SU o' x - SU o x) inferInstance ≤ mW := by
      have hSUW : ∀ p, Measurable[mW] (SU p) := fun p ↦ by
        simp only [hSU]
        rw [statU_meanPaths_eq hlam p]
        exact ((hX 0 (p 0)).mul_const _).add ((hX 1 (p 1)).mul_const _)
      exact ((hSUW o').sub (hSUW o)).comap_le
    have hWle := hWm.comap_le
    -- `ζ` is independent of the common mean and of the paths
    have h3 : Indep mW (MeasurableSpace.comap (fun x : ℝ × Ω ↦ U x.2) inferInstance) μ :=
      (IndepFun_iff_Indep _ _ _).1
        (hP.indep.snd_prod (μ := gaussianReal 0 (1 / lam).toNNReal) hP.measurable_U
          hP.measurable_Y).symm
    have h2 := (Indep.sup_left h1.symm (indep_of_indep_of_le_left h3 (sup_le hpastW hZW)).symm
      (hpastW.trans hWle) hζle (hZW.trans hWle)).symm
    refine indep_of_indep_of_le_right h2 ?_
    -- `𝒦_o` read on `(m, ω)` is generated by `ζ` and the past
    rw [obsSigma, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    refine sup_le le_sup_right ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun k ↦ ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun s ↦ ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hs ↦ le_sup_of_le_left ?_
    rw [MeasurableSpace.comap_comp]
    have heq : (fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦ x.2 k s) ∘ φ =
        (fun f ↦ f ⟨(k, s), hs⟩) ∘ past := by
      funext x
      simp only [Function.comp_apply, hφdef, hpast, drift_mean_apply]
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · -- the law of the increment
    rw [hQ, Measure.map_map hFm hφ, hFφ, hZ.map_eq_gaussianReal,
      integral_sub ((hL o').integrable one_le_two) ((hL o).integrable one_le_two),
      integral_statU_meanPaths hP hlam, integral_statU_meanPaths hP hlam, sub_self,
      ← covariance_self (X := fun x ↦ SU o' x - SU o x) ((hL o').sub (hL o)).aemeasurable,
      covariance_fun_sub_fun_sub (hL _) (hL _) (hL _) (hL _),
      covariance_comm (SU o), covariance_statU_statU hP hlam le_rfl,
      covariance_statU_statU hP hlam hoo', covariance_statU_statU hP hlam le_rfl]
    ring_nf
  · -- `U^λ(0) = 0`: the paths start at `0`
    have hU0 : Measurable fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦ statU lam 0 x.2 :=
      (measurable_obsSigma_statU lam 0).mono (obsSigma_le 0) le_rfl
    rw [hQ, ae_map_iff hφ.aemeasurable (measurableSet_eq_fun hU0 measurable_const)]
    have h0 : ∀ᵐ ω ∂P, Y ω 0 0 = 0 ∧ Y ω 1 0 = 0 :=
      ((hP.brownian 0).eval_zero_ae_eq_zero).and (hP.brownian 1).eval_zero_ae_eq_zero
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae h0] with x hx
    simp only [hφdef, statU, Pi.zero_apply, drift_mean_apply, hx.1, hx.2]
    simp

end Incognita.P001
