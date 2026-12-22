/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.Witnesses
public import LeanMachineLearning.SequentialLearning.Algorithms.RoundRobin

/-! # Joint satisfiability for the frozen statements on the lower bounds and on the stacks of P009

This file continues `Incognita.P009.Witnesses` (same conventions) for the statements of
`lem:stack-U`, `lem:stopping`, `thm:lower`, `lem:explosion`, `lem:ghosts`, `lem:reduction`,
`lem:2b-pn` and `lem:2b-pf`. The family is the Gaussian one, with the parameter set `ℝ` and the
segment `[-4, 1]` (`gaussian_segment_hyps`); the conditions on a large horizon hold together at the
horizon of `exists_large_horizon`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Incognita.StochasticBandits

namespace Incognita.P009

/-! ### The lower bounds on a segment and their lemmas (`thm:lower`, `lem:explosion`, …) -/

/-- The setting of `thm:lower` for the Gaussian family: `𝒜 = ℝ`, `ϑ₀ = 0`, `w₀ = 1`, and
`v₋ = v₊ = 1` (`ψ'' = 1`). -/
lemma gaussian_segment_hyps :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
      IsParameterSet (gaussianReal 0 1) Set.univ) ∧
    (0 : ℝ) < 1 ∧ Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1) ⊆ Set.univ ∧
    sInf (iteratedDeriv 2 (cgf id (gaussianReal 0 1)) '' Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1)) = 1 ∧
    sSup (iteratedDeriv 2 (cgf id (gaussianReal 0 1)) '' Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1)) =
      1 := by
  have h : iteratedDeriv 2 (cgf id (gaussianReal 0 1)) '' Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1) =
      {1} := by
    rw [funext gaussian_window_hyps.2.2, Set.Nonempty.image_const ⟨0, by norm_num⟩]
  exact ⟨gaussian_hyps, one_pos, Set.subset_univ _, by rw [h, csInf_singleton],
    by rw [h, csSup_singleton]⟩

/-- `Incognita.Statements.P009.lower_segment`: `Bool`, and `gaussian_segment_hyps` (which also
gives the constants `v₋ = v₊ = 1` of `lower_constant_gaussian`). -/
lemma lower_segment_satisfiable :
    Nontrivial Bool ∧ (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
      IsParameterSet (gaussianReal 0 1) Set.univ) ∧
    (0 : ℝ) < 1 ∧ Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1) ⊆ Set.univ ∧
    sInf (iteratedDeriv 2 (cgf id (gaussianReal 0 1)) '' Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1)) = 1 ∧
    sSup (iteratedDeriv 2 (cgf id (gaussianReal 0 1)) '' Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1)) = 1 :=
  ⟨inferInstance, gaussian_segment_hyps⟩

/-- `Incognita.Statements.P009.lower_constant_gaussian` has no hypothesis. -/
lemma lower_constant_gaussian_satisfiable : True :=
  trivial

/-- `Incognita.Statements.P009.lower_segment_anytime`: `Bool`, `c = -1` and
`gaussian_segment_hyps`. -/
lemma lower_segment_anytime_satisfiable :
    Nontrivial Bool ∧ (-1 : ℝ) < -1 / 2 ∧ (SigmaFinite (gaussianReal 0 1) ∧
      NeZero (gaussianReal 0 1) ∧ (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
      IsParameterSet (gaussianReal 0 1) Set.univ) ∧
    (0 : ℝ) < 1 ∧ Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1) ⊆ Set.univ ∧
    sInf (iteratedDeriv 2 (cgf id (gaussianReal 0 1)) '' Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1)) = 1 ∧
    sSup (iteratedDeriv 2 (cgf id (gaussianReal 0 1)) '' Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1)) = 1 :=
  ⟨inferInstance, by norm_num, gaussian_segment_hyps⟩

/-- `Incognita.Statements.P009.lower_segment_anytime_third`: the arms `Bool`, `i₁ = true`,
`i₂ = false`. -/
lemma lower_segment_anytime_third_satisfiable : Nontrivial Bool ∧ true ≠ false :=
  ⟨inferInstance, by simp⟩

/-- A run with a randomization, for `stacks_indep_randomization` and `counts_stopping_time`: on the
product of the laws `𝒩(0, 1)` on `ℕ → ℝ`, `U` is the coordinate `0`, the learner pulls at every
round the arm `1{U ≥ 0}` of `Bool`, and the reward of the round `t` is the coordinate `t + 1`; the
instance is `θ = 0`, whose two arms have the law `𝒩(0, 1)`. -/
lemma exists_randomized_run_gaussian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U : Ω → ℝ) (f : (t : ℕ) → ℝ × Hist Unit Bool ℝ t → Bool) (hf : ∀ t, Measurable (f t))
      (A : ℕ → Ω → Bool) (R : ℕ → Ω → ℝ), Measurable U ∧ (∀ t, Measurable (R t)) ∧
      (∀ t ω, A t ω = f t (U ω, history (noObs Ω) A R t ω)) ∧
      ∀ t, HasCondDistrib (R t) (fun ω ↦ (U ω, history (noObs Ω) A R t ω))
        ((expFamilyBandit (gaussianReal 0 1) fun _ : Bool ↦ 0).comap (f t) (hf t)) P := by
  obtain ⟨Ω, mΩ, P, hP, ξ, hξm, hξ, hind⟩ := exists_iid_gaussian
  have hsgn : Measurable fun x : ℝ ↦ decide (0 ≤ x) :=
    measurable_to_bool (by simpa [Set.preimage, Set.Ici] using measurableSet_Ici (a := (0 : ℝ)))
  refine ⟨Ω, mΩ, P, hP, ξ 0, fun _ p ↦ decide (0 ≤ p.1), fun t ↦ hsgn.comp measurable_fst,
    fun _ ω ↦ decide (0 ≤ ξ 0 ω), fun t ↦ ξ (t + 1), hξm 0, fun t ↦ hξm _, fun _ _ ↦ rfl,
    fun t ↦ ?_⟩
  have hκ : (expFamilyBandit (gaussianReal 0 1) fun _ : Bool ↦ 0).comap
      (fun p : ℝ × Hist Unit Bool ℝ t ↦ decide (0 ≤ p.1)) (hsgn.comp measurable_fst) =
      Kernel.const _ (gaussianReal 0 1) := by
    ext p : 1
    rw [Kernel.comap_apply, expFamilyBandit_gaussian, Kernel.const_apply]
  rw [hκ]
  have hi := hind.indepFun_finset (Finset.range (t + 1)) {t + 1} (by simp) hξm
  let g : (Finset.range (t + 1) → ℝ) → ℝ × Hist Unit Bool ℝ t := fun x ↦
    (x ⟨0, by simp⟩, fun i ↦ ((), decide (0 ≤ x ⟨0, by simp⟩), x ⟨i + 1, by simp⟩))
  have hg : Measurable g := by
    refine (measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun i ↦ ?_)
    exact measurable_const.prodMk
      ((hsgn.comp (measurable_pi_apply _)).prodMk (measurable_pi_apply _))
  have hi' := hi.comp hg (measurable_pi_apply (⟨t + 1, by simp⟩ : ({t + 1} : Finset ℕ)))
  refine IndepFun.hasCondDistrib_const hi' ?_ (hξ _)
  exact (hg.comp (measurable_pi_iff.2 fun i ↦ hξm i)).aemeasurable

/-- `Incognita.Statements.P009.stacks_indep_randomization`: `𝒩(0, 1)`, the instance `θ = 0` on
`Bool`, and the run of `exists_randomized_run_gaussian`. -/
lemma stacks_indep_randomization_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c)) ∧
    (∀ _ : Bool, (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    IsMarkovKernel (expFamilyBandit (gaussianReal 0 1) fun _ : Bool ↦ 0) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U : Ω → ℝ) (f : (t : ℕ) → ℝ × Hist Unit Bool ℝ t → Bool) (hf : ∀ t, Measurable (f t))
      (A : ℕ → Ω → Bool) (R : ℕ → Ω → ℝ), Measurable U ∧ (∀ t, Measurable (R t)) ∧
      (∀ t ω, A t ω = f t (U ω, history (noObs Ω) A R t ω)) ∧
      ∀ t, HasCondDistrib (R t) (fun ω ↦ (U ω, history (noObs Ω) A R t ω))
        ((expFamilyBandit (gaussianReal 0 1) fun _ : Bool ↦ 0).comap (f t) (hf t)) P :=
  ⟨⟨inferInstance, inferInstance, gaussian_not_ae_eq_const⟩, fun _ ↦ gaussian_window_hyps.1,
    inferInstance, exists_randomized_run_gaussian⟩

/-- `Incognita.Statements.P009.counts_stopping_time`: the instance of
`stacks_indep_randomization_satisfiable` (the same hypotheses), any arm and any horizon. -/
lemma counts_stopping_time_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c)) ∧
    (∀ _ : Bool, (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    IsMarkovKernel (expFamilyBandit (gaussianReal 0 1) fun _ : Bool ↦ 0) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U : Ω → ℝ) (f : (t : ℕ) → ℝ × Hist Unit Bool ℝ t → Bool) (hf : ∀ t, Measurable (f t))
      (A : ℕ → Ω → Bool) (R : ℕ → Ω → ℝ), Measurable U ∧ (∀ t, Measurable (R t)) ∧
      (∀ t ω, A t ω = f t (U ω, history (noObs Ω) A R t ω)) ∧
      ∀ t, HasCondDistrib (R t) (fun ω ↦ (U ω, history (noObs Ω) A R t ω))
        ((expFamilyBandit (gaussianReal 0 1) fun _ : Bool ↦ 0).comap (f t) (hf t)) P :=
  stacks_indep_randomization_satisfiable

/-- A horizon for `lem:explosion` (at `v₋ = w₀ = 1`), `lem:2b-pn` and `lem:2b-pf`
(at `p = 0`, `κ = 2`): `log T ≥ 10⁴`, `(3/2) log log T + 2 ≤ √(log T) / 100` and
`16 e⁴ (log T)⁴ + 1 ≤ T / 2`. -/
lemma exists_large_horizon :
    ∃ T : ℕ, 3 ≤ T ∧ 10000 ≤ Real.log T ∧
      3 / 2 * Real.log (Real.log T) + 2 ≤ √(Real.log T) / 100 ∧
      16 * Real.exp 4 * Real.log T ^ 4 / (1 * 1 ^ 2) + 1 ≤ T / 2 := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hcast
  have h1 := hlog.eventually_ge_atTop 100000000
  have h2 := hlog.eventually ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 200 by norm_num))
  have h3 := hcast.eventually ((Real.isLittleO_pow_log_id_atTop (n := 4)).bound
    (show (0 : ℝ) < 1 / (64 * Real.exp 4) by positivity))
  obtain ⟨T, h1, h2, h3, hT⟩ := (h1.and (h2.and (h3.and (Filter.eventually_ge_atTop 4)))).exists
  have hT' : (4 : ℝ) ≤ T := by exact_mod_cast hT
  simp only [Function.comp_apply] at h1 h2 h3
  refine ⟨T, by omega, by linarith, ?_, ?_⟩
  · rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h2
    have hs : (10000 : ℝ) ≤ √(Real.log T) := Real.le_sqrt_of_sq_le (by linarith)
    linarith [le_abs_self (Real.log (Real.log T))]
  · rw [id, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h3
    have he : 16 * Real.exp 4 * Real.log T ^ 4 ≤
        16 * Real.exp 4 * (1 / (64 * Real.exp 4) * T) := by gcongr
    have : 16 * Real.exp 4 * (1 / (64 * Real.exp 4) * T) = (T : ℝ) / 4 := by
      field_simp; norm_num
    linarith

/-- The number `ℓ_1` of `lem:explosion` is at most `24`: for `y ≥ 24`, `4 y ≤ e^{y/4}`. -/
lemma sInf_lr_le :
    sInf {y₀ : ℝ | 4 * (1 / 1 : ℝ) ≤ y₀ ∧
      ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * (1 / 1 : ℝ)))} ≤ 24 := by
  refine csInf_le ⟨4 * (1 / 1), fun _ h ↦ h.1⟩ ⟨by norm_num, fun y hy ↦ ?_⟩
  have h6 : (96 : ℝ) ≤ Real.exp 6 := by
    have h := Real.exp_one_gt_d9
    calc (96 : ℝ) ≤ 2.7 ^ 6 := by norm_num
      _ ≤ Real.exp 1 ^ 6 := by gcongr; linarith
      _ = Real.exp 6 := by rw [← Real.exp_natCast_mul]; norm_num
  have h1 : Real.exp 6 * (y / 4 - 5) ≤ Real.exp (y / 4) := by
    have : Real.exp (y / 4) = Real.exp 6 * Real.exp (y / 4 - 6) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    gcongr
    linarith [Real.add_one_le_exp (y / 4 - 6)]
  have h2 : 4 * y ≤ Real.exp (y / 4) := by nlinarith
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_natCast_mul]
  calc 2 ^ 2 * y = 4 * y := by norm_num
    _ ≤ _ := h2
    _ = _ := by congr 1; push_cast; ring

/-- Under the learner that always pulls `true`, the arm `false` is never pulled. -/
lemma integral_pullCount_const_true (ν : Kernel Bool ℝ) [IsMarkovKernel ν] (T : ℕ) :
    ∫ ω, (pullCount IT.action false T ω : ℝ) ∂(trajMeasure
      (Algorithm.deterministic (𝓞 := Unit) (𝓨 := ℝ) (fun _ _ ↦ true) fun _ ↦ measurable_const)
      (Environment.bandit ν)) = 0 := by
  have h := ae_all_iff.2 (IT.isAlgEnvSeq_trajMeasure
    (Algorithm.deterministic (𝓞 := Unit) (𝓨 := ℝ) (fun _ _ ↦ true) fun _ ↦ measurable_const)
    (Environment.bandit ν)).action_ae_eq_deterministic
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with ω hω
  simp [pullCount_eq_sum, hω]

/-- `Incognita.Statements.P009.explosion`: `gaussian_segment_hyps`, `i₁ = true` and `i₂ = false`
in `Bool`, the horizon of `exists_large_horizon`, the learner that always pulls `i₁`, `λ̃ = 0` and
`E_x = ∅` for every `x`: `N_{i₂}(T) = 0` almost surely and `P(E_x) = 0`. -/
lemma explosion_satisfiable :
    ((SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
      IsParameterSet (gaussianReal 0 1) Set.univ) ∧
    (0 : ℝ) < 1 ∧ Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1) ⊆ Set.univ ∧
    sInf (iteratedDeriv 2 (cgf id (gaussianReal 0 1)) '' Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1)) = 1 ∧
    sSup (iteratedDeriv 2 (cgf id (gaussianReal 0 1)) '' Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1)) = 1) ∧
    true ≠ false ∧ ∃ (T : ℕ) (alg : Algorithm Unit Bool ℝ), 3 ≤ T ∧ (0 : ℝ) ≤ Real.log T - 1 ∧
      sInf {y₀ : ℝ | 4 * (1 / 1 : ℝ) ≤ y₀ ∧
        ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * (1 / 1 : ℝ)))} ≤ Real.log T / 2 ∧
      1 ≤ 4 * Real.exp 4 * Real.log T ^ 2 / (1 * 1 ^ 2) ∧
      16 * Real.exp 4 * Real.log T ^ 4 / (1 * 1 ^ 2) + 1 ≤ T / 2 ∧
      ∀ x : ℝ, let P := trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1)
          fun k ↦ if k = true then 0 else if k = false then 0 - x else 0 - 4 * 1))
        (InformationTheory.klDiv ((gaussianReal 0 1).expFamily id (0 - x))
            ((gaussianReal 0 1).expFamily id 0)).toReal *
          ∫ ω in (∅ : Set (ℕ → Round Unit Bool ℝ))ᶜ, (pullCount IT.action false T ω : ℝ) ∂P ≤ 0 ∧
        (InformationTheory.klDiv ((gaussianReal 0 1).expFamily id (0 - x))
            ((gaussianReal 0 1).expFamily id 0)).toReal *
          ((⌊16 * Real.exp 4 * Real.log T ^ 4 / (1 * 1 ^ 2)⌋₊ : ℝ) + 1) * P.real ∅ ≤ 1 := by
  obtain ⟨T, hT, hL, -, hn⟩ := exists_large_horizon
  refine ⟨gaussian_segment_hyps, by simp, T, Algorithm.deterministic (fun _ _ ↦ true)
    fun _ ↦ measurable_const, hT, by linarith, by linarith [sInf_lr_le], ?_, hn, fun x ↦ ⟨?_, ?_⟩⟩
  · have h4 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    rw [one_pow, mul_one, div_one]
    nlinarith
  · rw [Set.compl_empty, Measure.restrict_univ, integral_pullCount_const_true, mul_zero]
  · simp

/-- `Incognita.Statements.P009.ghosts`: `gaussian_segment_hyps`, the arms `Fin 3`, `i₁ = 0`,
`i₂ = 1`, `T = 3`, `t = 0`, and any learner; for these values the hypothesis of (ii) holds on every
instance (`N_j(0) = 0`). -/
lemma ghosts_satisfiable :
    ((SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
      IsParameterSet (gaussianReal 0 1) Set.univ) ∧
    (0 : ℝ) < 1 ∧ Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1) ⊆ Set.univ ∧
    sInf (iteratedDeriv 2 (cgf id (gaussianReal 0 1)) '' Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1)) = 1 ∧
    sSup (iteratedDeriv 2 (cgf id (gaussianReal 0 1)) '' Set.Icc ((0 : ℝ) - 4 * 1) (0 + 1)) = 1) ∧
    3 ≤ Fintype.card (Fin 3) ∧ (0 : Fin 3) ≠ 1 ∧ 3 ≤ 3 ∧ 0 ≤ 3 ∧
    ∃ alg : Algorithm Unit (Fin 3) ℝ, ∀ (θ : Fin 3 → ℝ) (j : Fin 3),
      (expFamilyKinf (gaussianReal 0 1) θ j).toReal *
        (∫ ω, (pullCount IT.action j 0 ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
        Real.log (3 : ℕ) := by
  refine ⟨gaussian_segment_hyps, by simp, by simp, le_rfl, by norm_num, Algorithm.roundRobin 3,
    fun θ j ↦ ?_⟩
  have h : 0 ≤ Real.log (3 : ℕ) := Real.log_natCast_nonneg 3
  have h' : 0 ≤ (expFamilyKinf (gaussianReal 0 1) θ j).toReal := ENNReal.toReal_nonneg
  simp only [pullCount_zero_apply, Nat.cast_zero, integral_zero]
  linarith

/-- `Incognita.Statements.P009.frozen_index_reduction`: `𝒩(0, 1)`, the instance `θ = 0` on
`Fin 2`, `T = 2 = K`, a run of the round robin (`A_0 = 0`, `A_1 = 1`), the frozen index `J = 0`,
the optimal arm `s = 0` and `a = 1`. -/
lemma frozen_index_reduction_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c)) ∧
    (∀ _ : Fin 2, (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    IsMarkovKernel (expFamilyBandit (gaussianReal 0 1) fun _ : Fin 2 ↦ 0) ∧
    Fintype.card (Fin 2) ≤ 2 ∧
    (0 : ℝ) = (⨆ _ : Fin 2, (0 : ℝ)) ∧ (1 : Fin 2) ≠ 0 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (alg : Algorithm Unit (Fin 2) ℝ) (O : ℕ → Ω → Unit) (A : ℕ → Ω → Fin 2) (R : ℕ → Ω → ℝ)
      (J : Fin 2 → (n : ℕ) → (Fin n → ℝ) → ℝ), (∀ k n, Measurable (J k n)) ∧
      IsAlgEnvSeq O A R alg
        (Environment.bandit (expFamilyBandit (gaussianReal 0 1) fun _ : Fin 2 ↦ 0)) P ∧
      (∀ᵐ ω ∂(P.prod (streamMeasure (expFamilyBandit (gaussianReal 0 1) fun _ : Fin 2 ↦ 0))),
        ∀ t < Fintype.card (Fin 2), pullCount A (A t ω.1) t ω.1 = 0) ∧
      ∀ᵐ ω ∂(P.prod (streamMeasure (expFamilyBandit (gaussianReal 0 1) fun _ : Fin 2 ↦ 0))),
        ∀ t, Fintype.card (Fin 2) ≤ t → t < 2 → ∀ k,
          J k (pullCount A k t ω.1) (fun i ↦ rewardByCount A R k (i + 1) ω) ≤
            J (A t ω.1) (pullCount A (A t ω.1) t ω.1)
              fun i ↦ rewardByCount A R (A t ω.1) (i + 1) ω := by
  have h := IT.isAlgEnvSeq_trajMeasure (Algorithm.roundRobin (𝓞 := Unit) (𝓨 := ℝ) 2)
    (Environment.bandit (expFamilyBandit (gaussianReal 0 1) fun _ : Fin 2 ↦ 0))
  refine ⟨⟨inferInstance, inferInstance, gaussian_not_ae_eq_const⟩, fun _ ↦ gaussian_window_hyps.1,
    inferInstance, by simp, by simp, by simp,
    ℕ → Round Unit (Fin 2) ℝ, inferInstance, trajMeasure (Algorithm.roundRobin 2)
      (Environment.bandit (expFamilyBandit (gaussianReal 0 1) fun _ : Fin 2 ↦ 0)), inferInstance,
    Algorithm.roundRobin 2, IT.obs, IT.action, IT.feedback,
    fun _ _ _ ↦ 0, fun _ _ ↦ measurable_const, h,
    (Measure.quasiMeasurePreserving_fst (μ := trajMeasure (Algorithm.roundRobin 2)
      (Environment.bandit (expFamilyBandit (gaussianReal 0 1) fun _ : Fin 2 ↦ 0)))).ae
      (p := fun ω ↦ ∀ t < Fintype.card (Fin 2),
        pullCount IT.action (IT.action t ω) t ω = 0) ?_,
    Filter.Eventually.of_forall fun _ _ _ _ _ ↦ le_rfl⟩
  filter_upwards [RoundRobin.action_ae_eq 0 (h.isAlgEnvSeqUntil 1),
    RoundRobin.action_ae_eq 1 (h.isAlgEnvSeqUntil 2)] with ω h0 h1 t ht
  have ht' : t = 0 ∨ t = 1 := by simp at ht; omega
  rcases ht' with rfl | rfl
  · simp
  · rw [pullCount_one, h0, h1]
    simp [RoundRobin.nextAction]

/-- `Incognita.Statements.P009.ucbP_normal_term`: `p = 0`, `κ = 2`, `c₀ = 1/500`, the horizon of
`exists_large_horizon` and an i.i.d. `𝒩(0, 1)` sequence. With `L = log T` and `s = √L ≥ 100`, the
raise `L - ℓ_C = (3/2) log L + 2` is at most `s / 100`, and `b_C ≥ 1.4 s`. -/
lemma ucbP_normal_term_satisfiable :
    (0 : ℝ) ≤ 0 ∧ (2 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 / 500 ∧ (1 / 500 : ℝ) ≤ 1 / 500 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) ∧
    ∃ T : ℕ, 3 ≤ T ∧
      let L := Real.log T
      let ℓC := L - (3 / 2 + 0) * Real.log L - 2
      let bC := √(2 * ℓC)
      max 78 (L / 2) ≤ ℓC ∧ L - ℓC ≤ 1 / 500 * L ∧ (1 + √(2 * L)) / bC ≤ 1.1 ∧
        2.5 * (L - ℓC) ≤ 0.0604 * bC ∧ (L - ℓC) * Real.exp (-ℓC / 4) ≤ 1 := by
  obtain ⟨T, hT, hL, hll, -⟩ := exists_large_horizon
  refine ⟨le_rfl, le_rfl, by norm_num, le_rfl, exists_iid_gaussian, T, hT, ?_⟩
  intro L ℓC bC
  have hs2 : √L ^ 2 = L := Real.sq_sqrt (by linarith)
  have hs : 100 ≤ √L := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hℓ : ℓC = L - (3 / 2 * Real.log L + 2) := by ring
  have hε : L - ℓC ≤ √L / 100 := by linarith
  have hℓL : 0.98 * L ≤ ℓC := by nlinarith
  have hb : 1.4 * √L ≤ bC := Real.le_sqrt_of_sq_le (by nlinarith)
  have h2L : √(2 * L) ≤ 1.415 * √L := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  refine ⟨max_le (by linarith) (by linarith), by nlinarith, ?_, by linarith, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    linarith
  · rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (ℓC / 4)]

/-- `Incognita.Statements.P009.ucbP_failure_term`: the instance of `ucbP_normal_term_satisfiable`;
`n_r = c₀ L / (L - ℓ_C) ≥ 2` because `L - ℓ_C ≤ s / 100` and `s ≥ 100`. -/
lemma ucbP_failure_term_satisfiable :
    (0 : ℝ) ≤ 0 ∧ (2 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 / 500 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) ∧
    ∃ T : ℕ, 3 ≤ T ∧
      let L := Real.log T
      let ℓC := L - (3 / 2 + 0) * Real.log L - 2
      L / 2 ≤ ℓC ∧ 2 ≤ 1 / 500 * L / (L - ℓC) := by
  obtain ⟨T, hT, hL, hll, -⟩ := exists_large_horizon
  refine ⟨le_rfl, le_rfl, by norm_num, exists_iid_gaussian, T, hT, ?_⟩
  intro L ℓC
  have hs2 : √L ^ 2 = L := Real.sq_sqrt (by linarith)
  have hs : 100 ≤ √L := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hℓ : ℓC = L - (3 / 2 * Real.log L + 2) := by ring
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  refine ⟨by nlinarith, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  nlinarith

end Incognita.P009
