/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.FamilyRegularity
public import LMLExplore.Probability.Martingale.L2Convergence

/-! # P015, `lem:llr`: the log-likelihood ratio of two paths of means

Proofs of the frozen statements `Incognita.Statements.P015.llr_deviation` and
`Incognita.Statements.P015.llr_change_measure` [INC-P015, Lemma `lem:llr`].

* `sum_pull_lt_le`: at most `n` of the pulls of an arm after the round `u` have fewer than `n`
  pulls between `u` and them.
* `measureReal_le_abs_sum_le`: Chebyshev's inequality along a run, for a sum over the pulls of one
  arm, on the event that there are at most `n` pulls. Only the first `n` pulls are kept, and the
  increments are orthogonal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits
open Incognita.BatchedBandits Incognita.P012

open scoped ENNReal

namespace Incognita.P015

/-- Among the pulls of `a` in the rounds `u, …, t - 1`, at most `n` come after fewer than `n` pulls
since the round `u`. -/
lemma sum_pull_lt_le {α Ω : Type*} [DecidableEq α] (A : ℕ → Ω → α) (a : α) (ω : Ω) (n : ℕ)
    {u t : ℕ} (hut : u ≤ t) :
    ∑ s ∈ Finset.Ico u t,
      (if A s ω = a ∧ pullCount A a s ω < pullCount A a u ω + n then 1 else 0) ≤ n := by
  suffices h : ∑ s ∈ Finset.Ico u t,
      (if A s ω = a ∧ pullCount A a s ω < pullCount A a u ω + n then 1 else 0) ≤ n ∧
      ∑ s ∈ Finset.Ico u t,
        (if A s ω = a ∧ pullCount A a s ω < pullCount A a u ω + n then 1 else 0) +
          pullCount A a u ω ≤ pullCount A a t ω from h.1
  induction t, hut using Nat.le_induction with
  | base => simp
  | succ t hut ih =>
    rw [Finset.sum_Ico_succ_top hut, pullCount_add_one]
    split_ifs <;> first | omega | simp_all

section Run

variable {α : Type*} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Chebyshev's inequality along a run** [INC-P015, proof of Lemma `lem:llr`(i)]. Let the reward
of a pull of `a` at the round `s` have the law `ν s a`, under which `f s` has mean `0` and a
second moment of at most `V`. The probability that the sum of the `f s (Y_s)` over the pulls of
`a` in the rounds `u, …, v - 1` is at least `y` in absolute value, and that there are at most `n`
of these pulls, is at most `n V / y²`. -/
lemma measureReal_le_abs_sum_le (alg : Algorithm Unit α ℝ) {ν : ℕ → Kernel α ℝ}
    [∀ n, IsMarkovKernel (ν n)] (a : α) {u v : ℕ} (huv : u ≤ v) (n : ℕ) {f : ℕ → ℝ → ℝ}
    (hf : ∀ s, Measurable (f s)) {V : ℝ} (hV : 0 ≤ V)
    (hf2 : ∀ s ∈ Finset.Ico u v, MemLp (f s) 2 (ν s a))
    (hf0 : ∀ s ∈ Finset.Ico u v, ∫ y, f s y ∂(ν s a) = 0)
    (hfV : ∀ s ∈ Finset.Ico u v, ∫ y, f s y ^ 2 ∂(ν s a) ≤ V) {y : ℝ} (hy : 0 < y) :
    (trajMeasure alg (Environment.banditSeq ν)).real
      {ω | y ≤ |∑ s ∈ Finset.Ico u v, if IT.action s ω = a then f s (IT.feedback s ω) else 0| ∧
        pullCount IT.action a v ω ≤ pullCount IT.action a u ω + n} ≤ n * V / y ^ 2 := by
  set P := trajMeasure alg (Environment.banditSeq ν) with hP
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.banditSeq ν)
  have hYm : ∀ s, Measurable (IT.feedback (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ) s) := fun s ↦ by fun_prop
  -- the pulls that are kept
  let B : ℕ → Set (ℕ → Round Unit α ℝ) := fun s ↦ {ω | s ∈ Finset.Ico u v ∧ IT.action s ω = a ∧
    pullCount IT.action a s ω < pullCount IT.action a u ω + n}
  have hBempty : ∀ s ∉ Finset.Ico u v, B s = ∅ := fun s hs ↦
    Set.eq_empty_of_forall_notMem fun ω hω ↦ hs hω.1
  have hN : ∀ {t s : ℕ}, t ≤ s → Measurable[h.filtrationAction s]
      (pullCount (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) a t) := fun {t s} hts ↦ by
    have h1 : pullCount (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) a t =
        fun ω ↦ ∑ i ∈ Finset.range t, if IT.action i ω = a then 1 else 0 :=
      funext fun ω ↦ pullCount_eq_sum a t ω
    rw [h1]
    refine Finset.measurable_fun_sum _ fun i hi ↦ ?_
    have h2 : Measurable fun b : α ↦ if b = a then 1 else 0 :=
      Measurable.ite (measurableSet_singleton a) measurable_const measurable_const
    exact h2.comp ((h.adapted_action_filtrationAction i).mono
      (h.filtrationAction.mono ((Finset.mem_range.1 hi).le.trans hts)) le_rfl)
  have hBm : ∀ s, MeasurableSet[h.filtrationAction s] (B s) := fun s ↦ by
    by_cases hs : s ∈ Finset.Ico u v
    · have h1 : B s = IT.action s ⁻¹' {a} ∩
          {ω | pullCount IT.action a s ω < pullCount IT.action a u ω + n} := by
        ext ω
        simp only [B, Set.mem_ofPred_eq, hs, true_and, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
      rw [h1]
      exact (h.adapted_action_filtrationAction s (measurableSet_singleton a)).inter
        (((hN le_rfl).prodMk (hN (Finset.mem_Ico.1 hs).1))
          (.of_discrete (s := {p : ℕ × ℕ | p.1 < p.2 + n})))
    · rw [hBempty s hs]
      exact @MeasurableSet.empty _ (h.filtrationAction s)
  have hBm' : ∀ s, MeasurableSet (B s) := fun s ↦ h.filtrationAction.le s _ (hBm s)
  -- the law of the reward of a pull that is kept
  have hlaw : ∀ s F, MeasurableSet[h.filtrationAction s] F → F ⊆ B s →
      (P.restrict F).map (IT.feedback s) = P F • ν s a := fun s F hF hFB ↦ by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply (hYm s) hS, Measure.restrict_apply (hYm s hS), Set.inter_comm,
      (h.hasCondLaw_feedback s).measure_inter_preimage (h.filtrationAction.le s)
        (hYm s).aemeasurable hF hS, smul_apply, smul_eq_mul, mul_comm, ← setLIntegral_const]
    refine setLIntegral_congr_fun (h.filtrationAction.le s _ hF) fun ω hω ↦ ?_
    simp [Environment.feedbackKernel, feedback_banditSeq, (hFB hω).2.1]
  -- the increments
  let ζ : ℕ → (ℕ → Round Unit α ℝ) → ℝ := fun s ↦ (B s).indicator fun ω ↦ f s (IT.feedback s ω)
  have hζ0 : ∀ s ∉ Finset.Ico u v, ζ s = 0 := fun s hs ↦ by
    simp only [ζ, hBempty s hs, Set.indicator_empty]
    rfl
  have hζm : ∀ s, Measurable[h.filtrationAction (s + 1)] (ζ s) := fun s ↦
    ((hf s).comp (h.measurable_feedback_filtrationAction_of_lt (Nat.lt_succ_self s))).indicator
      (h.filtrationAction.mono (Nat.le_succ s) _ (hBm s))
  have hζ2 : ∀ s, MemLp (ζ s) 2 P := fun s ↦ by
    by_cases hs : s ∈ Finset.Ico u v
    · refine (memLp_indicator_iff_restrict (hBm' s).nullMeasurableSet).2 ?_
      refine (memLp_map_measure_iff (hf s).aestronglyMeasurable (hYm s).aemeasurable).1 ?_
      rw [hlaw s _ (hBm s) subset_rfl]
      exact (hf2 s hs).smul_measure (measure_ne_top _ _)
    · rw [hζ0 s hs]
      exact MemLp.zero
  have hζmean : ∀ s, P[ζ s | h.filtrationAction s] =ᵐ[P] 0 := fun s ↦ by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (h.filtrationAction.le s)
      ((hζ2 s).integrable one_le_two) (fun _ _ _ ↦ integrableOn_zero) (fun F hF _ ↦ ?_)
      aestronglyMeasurable_zero).symm
    by_cases hs : s ∈ Finset.Ico u v
    · rw [setIntegral_indicator (hBm' s), ← integral_map (f := f s) (hYm s).aemeasurable
        (hf s).aestronglyMeasurable, hlaw s _ (hF.inter (hBm s)) Set.inter_subset_right,
        integral_smul_measure, hf0 s hs]
      simp
    · rw [hζ0 s hs]
      rfl
  have hζsq : ∀ s ∈ Finset.Ico u v, ∫ ω, ζ s ω ^ 2 ∂P ≤ P.real (B s) * V := fun s hs ↦ by
    have h1 : (fun ω ↦ ζ s ω ^ 2) = (B s).indicator fun ω ↦ f s (IT.feedback s ω) ^ 2 := by
      ext ω
      by_cases hω : ω ∈ B s <;> simp [ζ, hω]
    rw [h1, integral_indicator (hBm' s), ← integral_map (f := fun y ↦ f s y ^ 2)
      (hYm s).aemeasurable ((hf s).pow_const 2).aestronglyMeasurable, hlaw s _ (hBm s) subset_rfl,
      integral_smul_measure, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hfV s hs) ENNReal.toReal_nonneg
  -- at most `n` pulls are kept
  have hcount : ∑ s ∈ Finset.Ico u v, P.real (B s) ≤ n := by
    have h1 : ∀ s, P.real (B s) = ∫ ω, (B s).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := fun s ↦
      (integral_indicator_one (hBm' s)).symm
    simp only [h1]
    rw [← integral_finsetSum _ fun s _ ↦ (integrable_const (1 : ℝ)).indicator (hBm' s)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun s _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) (integrable_const (n : ℝ))
      (ae_of_all _ fun ω ↦ ?_)).trans_eq (by simp)
    have h2 := sum_pull_lt_le IT.action a ω n huv
    refine le_trans (le_of_eq ?_) (Nat.cast_le (α := ℝ).2 h2)
    push_cast
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Set.indicator_apply, B, Set.mem_ofPred_eq, hs, true_and]
  -- the second moment
  have horth : ∫ ω, (∑ s ∈ Finset.Ico u v, ζ s ω) ^ 2 ∂P ≤ n * V := by
    have h1 := LMLExplore.integral_sq_sum_range_of_condExp_eq_zero hζm hζ2 hζmean v
    have h2 : ∀ F : ℕ → ℝ, (∀ s ∉ Finset.Ico u v, F s = 0) →
        ∑ s ∈ Finset.range v, F s = ∑ s ∈ Finset.Ico u v, F s := fun F hF ↦
      (Finset.sum_subset (fun s hs ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hs).2)
        fun s _ hs ↦ hF s hs).symm
    rw [h2 _ fun s hs ↦ by simp [hζ0 s hs]] at h1
    simp only [fun ω ↦ h2 (fun s ↦ ζ s ω) fun s hs ↦ by simp [hζ0 s hs]] at h1
    rw [h1]
    refine (Finset.sum_le_sum hζsq).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hcount hV
  -- Chebyshev's inequality
  have hint : Integrable (fun ω ↦ (∑ s ∈ Finset.Ico u v, ζ s ω) ^ 2) P :=
    (memLp_finsetSum _ fun s _ ↦ hζ2 s).integrable_sq
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦
    sq_nonneg (∑ s ∈ Finset.Ico u v, ζ s ω)) hint (y ^ 2)
  rw [le_div_iff₀' (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)) (h1.trans horth)
  rintro ω ⟨hω1, hω2⟩
  have h2 : ∑ s ∈ Finset.Ico u v, ζ s ω =
      ∑ s ∈ Finset.Ico u v, if IT.action s ω = a then f s (IT.feedback s ω) else 0 := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    by_cases ha : IT.action s ω = a
    · have h3 := pullCount_mono (A := IT.action) a (Nat.succ_le_of_lt (Finset.mem_Ico.1 hs).2) ω
      rw [Nat.succ_eq_add_one, pullCount_add_one, ite_eq_left ha] at h3
      have h4 : ω ∈ B s := ⟨hs, ha, by omega⟩
      simp [ζ, h4, ha]
    · have h4 : ω ∉ B s := fun h ↦ ha h.2.1
      simp [ζ, h4, ha]
  change y ^ 2 ≤ (∑ s ∈ Finset.Ico u v, ζ s ω) ^ 2
  rw [h2, ← sq_abs (∑ s ∈ Finset.Ico u v, _)]
  gcongr

end Run

/-- [INC-P015, Lemma `lem:llr`(i)] The log-likelihood ratio is close to its compensator, on the
event that there are at most `n` pulls. The hypotheses on the number of arms, on the means of the
other arms and `n ≥ 1` are not used (frozen type). -/
@[nolint unusedArguments]
theorem llr_deviation {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ r ∈ Set.Icc j₀ j₁, ∀ m ∈ Set.Icc j₀ j₁, ∀ m' ∈ Set.Icc j₀ j₁,
      variance (llr (ρ.expFamily id (ρ.natParam id m)) (ρ.expFamily id (ρ.natParam id m')))
        (ρ.expFamily id (ρ.natParam id r)) ≤ C * (m - m') ^ 2)
    (alg : Algorithm Unit α ℝ) {μ : α → ℝ} (_hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁) (a : α)
    {r m : ℕ → ℝ} (hr : ∀ n, r n ∈ Set.Icc j₀ j₁) (hm : ∀ n, m n ∈ Set.Icc j₀ j₁)
    [∀ n, IsMarkovKernel (meanBandit ρ (Function.update μ a (r n)))]
    {u v : ℕ} (huv : u < v) {n : ℕ} (_hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    (trajMeasure alg (Environment.banditSeq fun n ↦
        meanBandit ρ (Function.update μ a (r n)))).real
      {ω | y ≤ |(∑ s ∈ Finset.Ico u v, if IT.action s ω = a then
              llr (ρ.expFamily id (ρ.natParam id (r s))) (ρ.expFamily id (ρ.natParam id (m s)))
                (IT.feedback s ω) else 0) -
            ∑ s ∈ Finset.Ico u v, if IT.action s ω = a then
              ρ.expFamilyDiv id (r s) (m s) else 0| ∧
          pullCount IT.action a v ω ≤ pullCount IT.action a u ω + n} ≤
      C * n * (⨆ s : Set.Ico u v, (r s - m s) ^ 2) / y ^ 2 := by
  have := neZero_of_Icc_subset hj hJ
  have hlaw : ∀ s, meanBandit ρ (Function.update μ a (r s)) a =
      ρ.expFamily id (ρ.natParam id (r s)) := fun s ↦ by
    rw [meanBandit_apply, Function.update_self]
  have hprob : ∀ s, IsProbabilityMeasure (ρ.expFamily id (ρ.natParam id (r s))) := fun s ↦
    hlaw s ▸ inferInstance
  have hfam := fun s ↦ llr_expFamily_natParam (hJ (hr s)) (hJ (hr s)) (hJ (hm s))
  simp only [Measure.expFamilyDiv_self, sub_zero] at hfam
  set S := ⨆ s : Set.Ico u v, (r s - m s) ^ 2
  have hS : 0 ≤ S := Real.iSup_nonneg fun _ ↦ sq_nonneg _
  have h := measureReal_le_abs_sum_le alg (ν := fun n ↦ meanBandit ρ (Function.update μ a (r n)))
    a huv.le n (f := fun s y ↦ llr (ρ.expFamily id (ρ.natParam id (r s)))
      (ρ.expFamily id (ρ.natParam id (m s))) y - ρ.expFamilyDiv id (r s) (m s))
    (fun s ↦ (measurable_llr _ _).sub_const _) (V := C * S) (by positivity)
    (fun s _ ↦ by rw [hlaw]; exact (hfam s).1.sub (memLp_const _))
    (fun s _ ↦ by
      rw [hlaw, integral_sub ((hfam s).1.integrable one_le_two) (integrable_const _), (hfam s).2.1]
      simp)
    (fun s hs ↦ by
      have h1 := hC _ (hr s) _ (hr s) _ (hm s)
      rw [variance_eq_integral (measurable_llr _ _).aemeasurable, (hfam s).2.1] at h1
      rw [hlaw]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact le_ciSup (f := fun s : Set.Ico u v ↦ (r s - m s) ^ 2)
        (Set.finite_range _).bddAbove ⟨s, Finset.mem_Ico.1 hs⟩) hy
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, ← Finset.sum_sub_distrib, ite_sub_ite, sub_zero]

/-- [INC-P015, Lemma `lem:llr`(ii)] The change of measure at a batch end. The hypotheses on the
number of arms, on the means of the other arms and `1 ≤ j` are not used (frozen type). -/
@[nolint unusedArguments]
theorem llr_change_measure {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    (g : Grid (Fintype.card α)) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    {μ : α → ℝ} (_hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁) (a : α)
    {r m : ℕ → ℝ} (hr : ∀ n, r n ∈ Set.Icc j₀ j₁) (hm : ∀ n, m n ∈ Set.Icc j₀ j₁)
    [∀ n, IsMarkovKernel (meanBandit ρ (Function.update μ a (r n)))]
    [∀ n, IsMarkovKernel (meanBandit ρ (Function.update μ a (m n)))]
    {j : ℕ} (_hj1 : 1 ≤ j) {E : Set (ℕ → Round Unit α ℝ)}
    (hE : MeasurableSet[MeasurableSpace.comap
      (batchObs IT.action IT.feedback (g.t j) (g.t (j + 1))) inferInstance] E) (y : ℝ) :
    (trajMeasure alg (Environment.banditSeq fun n ↦
        meanBandit ρ (Function.update μ a (r n)))).real
      (E ∩ {ω | (∑ s ∈ Finset.range (g.t j), if IT.action s ω = a then
        llr (ρ.expFamily id (ρ.natParam id (r s))) (ρ.expFamily id (ρ.natParam id (m s)))
          (IT.feedback s ω) else 0) ≤ y}) ≤
      Real.exp y * (trajMeasure alg (Environment.banditSeq fun n ↦
        meanBandit ρ (Function.update μ a (m n)))).real E := by
  have := neZero_of_Icc_subset hj hJ
  have hmem : ∀ x ∈ Set.Icc j₀ j₁, ρ.natParam id x ∈ integrableExpSet id ρ := fun x hx ↦
    interior_subset (Measure.natParam_mem_interior_integrableExpSet (hJ hx))
  refine measureReal_inter_sum_le_le_exp_mul alg (g.strictMono.monotone j.le_succ)
    (fun n hn ↦ hb.seesRewardsUpTo_of_lt hn) (L := fun s c y ↦ if c = a then
      llr (ρ.expFamily id (ρ.natParam id (r s))) (ρ.expFamily id (ρ.natParam id (m s))) y else 0)
    (fun s c ↦ ?_) (fun s _ c ↦ ?_) hE y
  · split_ifs
    exacts [measurable_llr _ _, measurable_const]
  · rw [meanBandit_apply, meanBandit_apply]
    by_cases hc : c = a
    · subst hc
      simp only [Function.update_self, ↓reduceIte]
      have := Measure.isProbabilityMeasure_expFamily (hmem _ (hr s))
      have := Measure.isProbabilityMeasure_expFamily (hmem _ (hm s))
      have hac : ρ.expFamily id (ρ.natParam id (r s)) ≪ ρ.expFamily id (ρ.natParam id (m s)) :=
        Measure.expFamily_absolutelyContinuous_expFamily _ (hmem _ (hm s))
      refine le_trans (le_of_eq (withDensity_congr_ae ?_)) (Measure.withDensity_rnDeriv_le _ _)
      filter_upwards [exp_neg_llr hac, Measure.rnDeriv_ne_top (ρ.expFamily id (ρ.natParam id (m s)))
        (ρ.expFamily id (ρ.natParam id (r s)))] with x hx hx'
      rw [hx, ENNReal.ofReal_toReal hx']
    · simp only [hc, ↓reduceIte, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
        Function.update_of_ne hc]
      exact withDensity_one.le

end Incognita.P015
