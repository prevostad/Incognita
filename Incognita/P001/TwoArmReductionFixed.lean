/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmData
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess

/-! # P001, `lem:K2-gauss`(iii): the statistic under a fixed instance

The proof of the frozen statement `Incognita.Statements.P001.twoArm_reduction_fixed`, following
the paper's Step 3. For a strong model `(P, U, Y)` with the two arms `Fin 2`:

* the identity `Ū(o) = 2v Ī(o) + N(o)` is algebra on the paths (`statU_drift_eq`);
* the paths `(k, s) ↦ Y_k(s)` form a Gaussian process (`isGaussianProcess_paths`: independent
  Brownian motions, Tau Ceti's `iIndepFun.isGaussianProcess_prod`), hence so do the noises
  `p ↦ N(p)` (`isGaussianProcess_noiseStat`), which are linear in finitely many values of it;
* `Cov(N(a), N(p)) = (a_2 p_2 min(a_1, p_1) + a_1 p_1 min(a_2, p_2)) / (t(a) t(p))`
  (`covariance_noiseStat`), which is `Ī(p)` for `p ≤ a`;
* so `N(o') - N(o)` is uncorrelated with every `N(p)`, `p ≤ o`, and jointly Gaussian with them:
  independent (Mathlib's `IsGaussianProcess.indepFun_of_covariance_eq_zero`); it is centered with
  variance `Ī(o') - Ī(o)`, hence of law `𝒩(0, Ī(o') - Ī(o))` (`HasGaussianLaw.map_eq_gaussianReal`).

## Main statements

* `Incognita.P001.twoArm_reduction_fixed` [INC-P001, Lemma `lem:K2-gauss`(iii)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace Incognita.P001

open Incognita.StochasticBandits

section Noise

variable {α : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}

/-- The paths of a strong model form a Gaussian process indexed by `α × ℝ≥0`: independent
Brownian motions are jointly Gaussian. -/
lemma isGaussianProcess_paths {Y : Ω → α → C(ℝ≥0, ℝ)} (hP : LimitGame.IsStrongModel α P U Y) :
    IsGaussianProcess (fun (p : α × ℝ≥0) ω ↦ Y ω p.1 p.2) P :=
  iIndepFun.isGaussianProcess_prod (X := fun k s ω ↦ Y ω k s)
    (fun k ↦ (hP.brownian k).isGaussianProcess)
    (hP.iIndep.comp (fun _ f ↦ (f : ℝ≥0 → ℝ))
      fun _ ↦ Measurable.of_eval fun s ↦ (continuous_eval_const s).measurable)

/-- Under the instance `h = (m + v, m - v)`, the statistic `Ū(o) = U^0(o)` of the observed paths is
`2v Ī(o) + N(o)` [INC-P001, Lemma `lem:K2-gauss`(iii)]. -/
lemma statU_drift_eq (o : Fin 2 → ℝ≥0) (ho : 0 < (o 0 : ℝ) + o 1) (m v : ℝ)
    (w : Fin 2 → C(ℝ≥0, ℝ)) :
    TwoArm.statU 0 o (LimitGame.drift (Fin 2) ![m + v, m - v] w) =
      2 * v * TwoArm.infoClock 0 (o 0) (o 1) + TwoArm.noiseStat o w := by
  simp only [TwoArm.statU, TwoArm.infoClock, TwoArm.noiseStat, LimitGame.drift,
    ContinuousMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, zero_mul]
  field_simp
  ring

/-- The paths of a strong model are square integrable. -/
lemma memLp_paths {Y : Ω → α → C(ℝ≥0, ℝ)} (hP : LimitGame.IsStrongModel α P U Y) (k : α)
    (s : ℝ≥0) : MemLp (fun ω ↦ Y ω k s) 2 P :=
  ((hP.brownian k).isGaussianProcess.hasGaussianLaw_eval s).memLp_two

/-- `Cov(W_k(s), W_k(t)) = min(s, t)` for the paths of a strong model. -/
lemma covariance_paths_self {Y : Ω → α → C(ℝ≥0, ℝ)} (hP : LimitGame.IsStrongModel α P U Y)
    (k : α) (s t : ℝ≥0) : cov[fun ω ↦ Y ω k s, fun ω ↦ Y ω k t; P] = min (s : ℝ) t := by
  rw [(hP.brownian k).covariance_fun_eval s t, NNReal.coe_min]

/-- `Cov(W_k(s), W_l(t)) = 0` for two arms `k ≠ l` of a strong model (independence). -/
lemma covariance_paths_of_ne {Y : Ω → α → C(ℝ≥0, ℝ)} (hP : LimitGame.IsStrongModel α P U Y)
    {k l : α} (hkl : k ≠ l) (s t : ℝ≥0) : cov[fun ω ↦ Y ω k s, fun ω ↦ Y ω l t; P] = 0 :=
  ((hP.iIndep.indepFun hkl).comp (continuous_eval_const s).measurable
    (continuous_eval_const t).measurable).covariance_eq_zero (memLp_paths hP k s)
    (memLp_paths hP l t)

variable {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)}

/-- The noises `p ↦ N(p)` of a strong model form a Gaussian process: each is a linear function of
the values of the two paths at `p_1` and `p_2`. -/
lemma isGaussianProcess_noiseStat (hP : LimitGame.IsStrongModel (Fin 2) P U Y) :
    IsGaussianProcess (fun p ω ↦ TwoArm.noiseStat p (Y ω)) P := by
  classical
  refine (isGaussianProcess_paths hP).of_isGaussianProcess fun p ↦
    ⟨{(0, p 0), (1, p 1)},
      { toFun x := (x ⟨(0, p 0), by simp⟩ * p 1 - x ⟨(1, p 1), by simp⟩ * p 0) / (p 0 + p 1)
        map_add' x y := by simp only [Pi.add_apply]; ring
        map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }, ?_⟩
  intro ω
  simp [TwoArm.noiseStat, Finset.restrict_def]

/-- The covariance of the noises of a strong model:
`Cov(N(a), N(p)) = (a_2 p_2 min(a_1, p_1) + a_1 p_1 min(a_2, p_2)) / (t(a) t(p))`, from
`Cov(W_k(s), W_k(s')) = min(s, s')` and the independence of `W_1, W_2`. -/
lemma covariance_noiseStat (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (a p : Fin 2 → ℝ≥0) :
    cov[fun ω ↦ TwoArm.noiseStat a (Y ω), fun ω ↦ TwoArm.noiseStat p (Y ω); P] =
      ((a 1 : ℝ) * p 1 * min (a 0 : ℝ) (p 0) + a 0 * p 0 * min (a 1 : ℝ) (p 1)) /
        ((a 0 + a 1) * (p 0 + p 1)) := by
  have := hP.isProbabilityMeasure
  have h0 : ∀ c s, MemLp (fun ω ↦ Y ω 0 s * c) 2 P := fun c s ↦ (memLp_paths hP 0 s).mul_const c
  have h1 : ∀ c s, MemLp (fun ω ↦ Y ω 1 s * c) 2 P := fun c s ↦ (memLp_paths hP 1 s).mul_const c
  simp only [TwoArm.noiseStat]
  rw [covariance_fun_div_left, covariance_fun_div_right,
    covariance_fun_sub_fun_sub (h0 _ _) (h1 _ _) (h0 _ _) (h1 _ _)]
  simp only [covariance_mul_const_left, covariance_mul_const_right, covariance_paths_self hP,
    covariance_paths_of_ne hP (show (0 : Fin 2) ≠ 1 by decide),
    covariance_paths_of_ne hP (show (1 : Fin 2) ≠ 0 by decide)]
  rw [div_div]
  ring

/-- For `p ≤ a` with `t(p) > 0`, `Cov(N(a), N(p)) = Ī(p)`, whatever `a`. -/
lemma covariance_noiseStat_of_le (hP : LimitGame.IsStrongModel (Fin 2) P U Y)
    {a p : Fin 2 → ℝ≥0} (hpa : p ≤ a) (hp : 0 < (p 0 : ℝ) + p 1) :
    cov[fun ω ↦ TwoArm.noiseStat a (Y ω), fun ω ↦ TwoArm.noiseStat p (Y ω); P] =
      TwoArm.infoClock 0 (p 0) (p 1) := by
  have ha : 0 < (a 0 : ℝ) + a 1 := hp.trans_le (add_le_add (hpa 0) (hpa 1))
  rw [covariance_noiseStat hP, min_eq_right (NNReal.coe_le_coe.2 (hpa 0)),
    min_eq_right (NNReal.coe_le_coe.2 (hpa 1)), TwoArm.infoClock]
  field_simp
  ring

/-- The noises are centered. -/
lemma integral_noiseStat (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (p : Fin 2 → ℝ≥0) :
    ∫ ω, TwoArm.noiseStat p (Y ω) ∂P = 0 := by
  have hI : ∀ k s, Integrable (fun ω ↦ Y ω k s) P := fun k s ↦ (hP.brownian k).integrable_eval s
  have hE : ∀ k s, ∫ ω, Y ω k s ∂P = 0 := fun k s ↦ (hP.brownian k).integral_eval s
  simp only [TwoArm.noiseStat]
  rw [integral_div, integral_sub ((hI 0 _).mul_const _) ((hI 1 _).mul_const _),
    integral_mul_const, integral_mul_const, hE, hE]
  simp

/-- The increment `N(o') - N(o)` and the noises `N(p)`, `p ≤ o` with `t(p) > 0`, are jointly
Gaussian and uncorrelated, hence independent. -/
lemma indepFun_noiseStat_sub (hP : LimitGame.IsStrongModel (Fin 2) P U Y)
    {o o' : Fin 2 → ℝ≥0} (hoo' : o ≤ o') :
    IndepFun (fun ω (_ : Unit) ↦ TwoArm.noiseStat o' (Y ω) - TwoArm.noiseStat o (Y ω))
      (fun ω (p : {p : Fin 2 → ℝ≥0 // p ≤ o ∧ 0 < (p 0 : ℝ) + p 1}) ↦
        TwoArm.noiseStat p.val (Y ω)) P := by
  classical
  have hG := isGaussianProcess_noiseStat hP
  have hGS : IsGaussianProcess (Sum.elim
      (fun (_ : Unit) ω ↦ TwoArm.noiseStat o' (Y ω) - TwoArm.noiseStat o (Y ω))
      (fun (p : {p : Fin 2 → ℝ≥0 // p ≤ o ∧ 0 < (p 0 : ℝ) + p 1}) ω ↦
        TwoArm.noiseStat p.val (Y ω))) P :=
    hG.of_isGaussianProcess fun
      | .inl _ => ⟨{o', o},
          { toFun x := x ⟨o', by simp⟩ - x ⟨o, by simp⟩
            map_add' x y := by simp only [Pi.add_apply]; ring
            map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
          fun ω ↦ rfl⟩
      | .inr p => ⟨{p.val},
          { toFun x := x ⟨p.val, by simp⟩
            map_add' x y := rfl
            map_smul' c x := rfl },
          fun ω ↦ rfl⟩
  refine hGS.indepFun_of_covariance_eq_zero (fun _ ↦ hGS.aemeasurable (.inl ()))
    (fun p ↦ hGS.aemeasurable (.inr p)) fun _ p ↦ ?_
  have := hP.isProbabilityMeasure
  have hL : ∀ q, MemLp (fun ω ↦ TwoArm.noiseStat q (Y ω)) 2 P := fun q ↦
    (hG.hasGaussianLaw_eval q).memLp_two
  rw [covariance_fun_sub_left (hL _) (hL _) (hL _),
    covariance_noiseStat_of_le hP (p.property.1.trans hoo') p.property.2,
    covariance_noiseStat_of_le hP p.property.1 p.property.2, sub_self]

end Noise

/-- [INC-P001, Lemma `lem:K2-gauss`(iii)] Let `λ = 0` and let `o ≤ o'` be deterministic observation
points with `t(o) > 0`. For every instance `h = (m + v, m - v)`, `Ū(o) = 2v Ī(o) + N(o)`, where
`N(o) = (W_1(o_1) o_2 - W_2(o_2) o_1)/t(o)` does not depend on `h`. Moreover `N(o') - N(o)` is
independent of `σ(N(p) : p ≤ o, t(p) > 0)`, with law `𝒩(0, Ī(o') - Ī(o))`.

The proof follows the paper's Step 3: the noises are jointly Gaussian, `Cov(N(o'), N(p)) = Ī(p)`
for `p ≤ o'` with `t(p) > 0`, so the increment is uncorrelated with the past noises. -/
theorem twoArm_reduction_fixed
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (o o' : Fin 2 → NNReal) (ho : 0 < (o 0 : ℝ) + o 1) (hoo' : o ≤ o') :
    (∀ (m v : ℝ) (ω : Ω),
      Incognita.StochasticBandits.TwoArm.statU 0 o
          (Incognita.StochasticBandits.LimitGame.drift (Fin 2) ![m + v, m - v] (Y ω)) =
        2 * v * Incognita.StochasticBandits.TwoArm.infoClock 0 (o 0) (o 1) +
          Incognita.StochasticBandits.TwoArm.noiseStat o (Y ω)) ∧
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ Incognita.StochasticBandits.TwoArm.noiseStat o' (Y ω) -
        Incognita.StochasticBandits.TwoArm.noiseStat o (Y ω)) inferInstance)
      (⨆ (p : Fin 2 → NNReal) (_ : p ≤ o ∧ 0 < (p 0 : ℝ) + p 1),
        MeasurableSpace.comap (fun ω ↦ Incognita.StochasticBandits.TwoArm.noiseStat p (Y ω))
          inferInstance) P ∧
    P.map (fun ω ↦ Incognita.StochasticBandits.TwoArm.noiseStat o' (Y ω) -
        Incognita.StochasticBandits.TwoArm.noiseStat o (Y ω)) =
      ProbabilityTheory.gaussianReal 0
        (Incognita.StochasticBandits.TwoArm.infoClock 0 (o' 0) (o' 1) -
          Incognita.StochasticBandits.TwoArm.infoClock 0 (o 0) (o 1)).toNNReal := by
  have := hP.isProbabilityMeasure
  have hG := isGaussianProcess_noiseStat hP
  refine ⟨fun m v ω ↦ statU_drift_eq o ho m v (Y ω), ?_, ?_⟩
  · have hind := (IndepFun_iff_Indep _ _ _).1 (indepFun_noiseStat_sub hP hoo')
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind ?_) ?_
    · rw [show (fun ω ↦ TwoArm.noiseStat o' (Y ω) - TwoArm.noiseStat o (Y ω)) =
          (fun f ↦ f ()) ∘ (fun ω (_ : Unit) ↦ TwoArm.noiseStat o' (Y ω) - TwoArm.noiseStat o (Y ω))
          from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply ()).comap_le
    · refine iSup_le fun p ↦ iSup_le fun hp ↦ ?_
      rw [show (fun ω ↦ TwoArm.noiseStat p (Y ω)) = (fun f ↦ f ⟨p, hp⟩) ∘
          (fun ω (q : {p : Fin 2 → ℝ≥0 // p ≤ o ∧ 0 < (p 0 : ℝ) + p 1}) ↦
            TwoArm.noiseStat q.val (Y ω)) from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · have hL : ∀ q, MemLp (fun ω ↦ TwoArm.noiseStat q (Y ω)) 2 P := fun q ↦
      (hG.hasGaussianLaw_eval q).memLp_two
    have ho' : 0 < (o' 0 : ℝ) + o' 1 := ho.trans_le (add_le_add (hoo' 0) (hoo' 1))
    rw [(hG.hasGaussianLaw_fun_sub (s := o') (t := o)).map_eq_gaussianReal,
      integral_sub ((hL _).integrable one_le_two) ((hL _).integrable one_le_two),
      integral_noiseStat hP, integral_noiseStat hP, sub_self,
      ← covariance_self (X := fun ω ↦ TwoArm.noiseStat o' (Y ω) - TwoArm.noiseStat o (Y ω))
        ((hL o').sub (hL o)).aemeasurable,
      covariance_fun_sub_fun_sub (hL _) (hL _) (hL _) (hL _),
      covariance_comm (X := fun ω ↦ TwoArm.noiseStat o (Y ω)),
      covariance_noiseStat_of_le hP le_rfl ho', covariance_noiseStat_of_le hP hoo' ho,
      covariance_noiseStat_of_le hP le_rfl ho]
    ring_nf

end Incognita.P001
