/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Moments.Hoeffding
public import Incognita.P005.Decomp
public import Incognita.P007.Kurtosis
public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.UCB
public import LMLExplore.Bandits.IndexAlgorithm
public import LeanMachineLearning.SequentialLearning.Comap
public import LeanMachineLearning.SequentialLearning.SumRewards

/-! # A learner consistent on all the bandits whose rewards have a mean

The learner `truncatedMeanLearner` explores every arm more than `ℓ(n)⁴` times before the round `n`,
`ℓ(n) = ⌊log₂ n⌋`, and otherwise pulls the arm with the largest mean of the rewards truncated to
`(-ℓ(n), ℓ(n)]` (a reward outside counts as `0`: Mathlib's `ProbabilityTheory.truncation`). It is
given no bound on the moments of the rewards.

## Main statements

* `isUniformlyFastConvergent_truncatedMeanLearner`, `isConsistent_truncatedMeanLearner`: the learner
  is uniformly fast convergent, hence consistent, on all the bandits with integrable rewards: a
  suboptimal arm is pulled at most `ℓ(T)⁴ + C` times in expectation before the round `T`, with `C`
  depending on the instance.

So a learner consistent over `𝓗_κ^α` for every `κ > 1` exists: the hypothesis of the paragraph "Why
`κ` must be known" of [INC-P005, Section `sec:upper`] can hold (`Incognita/P005/Witnesses.lean`).

## The proof

At a round `t` where both the suboptimal arm `a` and an optimal arm `b` have been pulled more than
`ℓ(t)⁴` times, pulling `a` asks that one of the two truncated means is at a distance at least
`Δ_a / 4` from its expectation, once the bias of the truncation, which tends to `0`, is at most
`Δ_a / 4`. By
Hoeffding's inequality on `[-ℓ(t), ℓ(t)]` and a union bound on the number of pulls, this has
probability at most `2 t e^{-Δ_a² ℓ(t)² / 32} ≤ 2 / t²` for `t` large.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits Bandits.ArrayModel

open scoped ENNReal NNReal Topology

namespace Incognita.StochasticBandits

/-! ### The learner -/

section Learner

variable {α : Type*} [DecidableEq α]

/-- The **index of `truncatedMeanLearner`** at the round `n`, with `ℓ = ⌊log₂ n⌋`: `⊤` if the arm
has been pulled at most `ℓ⁴` times, and otherwise its truncated mean at the level `ℓ`, the empirical
mean (LML's `empMean'`) of the history whose rewards are truncated to `(-ℓ, ℓ]` (LML's
`Hist.mapFeedback`). -/
noncomputable def truncatedMeanIndex (n : ℕ) (h : Hist Unit α ℝ n) (a : α) : EReal :=
  if pullCount' n h a ≤ Nat.log 2 n ^ 4 then ⊤
  else (empMean' n (h.mapFeedback (truncation id (Nat.log 2 n))) a : EReal)

variable [MeasurableSpace α] [MeasurableSingletonClass α]

@[fun_prop]
lemma measurable_truncation_id (c : ℝ) : Measurable (truncation id c : ℝ → ℝ) :=
  (measurable_id.indicator measurableSet_Ioc).comp measurable_id

lemma measurable_truncatedMeanIndex (n : ℕ) : Measurable (truncatedMeanIndex (α := α) n) := by
  refine Measurable.of_eval fun a ↦ ?_
  unfold truncatedMeanIndex
  exact Measurable.ite (measurableSet_le (measurable_pullCount' n a) measurable_const)
    measurable_const (Measurable.coe_real_ereal (by fun_prop))

/-- The learner that pulls an arm of maximal `truncatedMeanIndex`: LMLExplore's index policy. -/
noncomputable def truncatedMeanLearner [Fintype α] [Nonempty α] : Algorithm Unit α ℝ :=
  LMLExplore.Bandits.indexAlgorithm (fun n x ↦ truncatedMeanIndex n x.1)
    fun n ↦ (measurable_truncatedMeanIndex n).comp measurable_fst

end Learner

/-! ### The empirical mean of the transformed rewards -/

/-- Along an array-model run, the empirical mean of the rewards of an arm transformed by `f` is that
of the first `N_a(n)` entries of its row of the array (`Incognita.P005.sum_dirac_hist_eq`,
integrated; `Incognita.P004.empMean'_hist_eq` is the case `f = id`). -/
lemma empMean'_mapFeedback_hist_eq {α : Type*} [DecidableEq α] [MeasurableSpace α] [Nonempty α]
    [StandardBorelSpace α] (alg : Algorithm Unit α ℝ) (ω : ProbSpace α ℝ) (f : ℝ → ℝ) (n : ℕ)
    (a : α) :
    empMean' n ((hist alg ω n).mapFeedback f) a =
      (∑ l ∈ range (pullCount (action alg) a n ω), f (ω.2 l a)) /
        pullCount (action alg) a n ω := by
  have h := congrArg (fun μ : Measure ℝ ↦ ∫ x, f x ∂μ) (P005.sum_dirac_hist_eq alg ω a n)
  rw [integral_finsetSum_measure fun _ _ ↦ integrable_dirac (by simp),
    integral_finsetSum_measure fun _ _ ↦ integrable_dirac (by simp)] at h
  simp only [integral_dirac] at h
  rw [← h, pullCount_action_eq, sum_filter]
  rfl

/-! ### The deviations -/

section Deviation

variable {α : Type*}

/-- The event that, for some number `s ∈ (ℓ⁴, t]` of entries, the mean of the first `s` entries of
the row `a` truncated at `ℓ` is at least `u`, or that of the row `b` is at most `v`. -/
def truncatedDeviation (a b : α) (ℓ t : ℕ) (u v : ℝ) : Set (ProbSpace α ℝ) :=
  ⋃ s ∈ Finset.Ioc (ℓ ^ 4) t,
    ({ω | s * u ≤ ∑ l ∈ range s, truncation id ℓ (ω.2 l a)} ∪
      {ω | ∑ l ∈ range s, truncation id ℓ (ω.2 l b) ≤ s * v})

lemma measurableSet_truncatedDeviation (a b : α) (ℓ t : ℕ) (u v : ℝ) :
    MeasurableSet (truncatedDeviation a b ℓ t u v) := by
  refine Finset.measurableSet_biUnion _ fun s _ ↦ MeasurableSet.union ?_ ?_
  · exact measurableSet_le measurable_const (by fun_prop)
  · exact measurableSet_le (by fun_prop) measurable_const

/-- Hoeffding's inequality and a union bound: at the distance `δ` of the expectations of the
truncated rewards, `truncatedDeviation` has probability at most `2 t e^{-δ² ℓ² / 2}`. -/
lemma measureReal_truncatedDeviation_le [MeasurableSpace α] {ν : Kernel α ℝ}
    [IsMarkovKernel ν] (a b : α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (t : ℕ) {δ u v : ℝ} (hδ : 0 ≤ δ)
    (hu : ∫ x, truncation id ℓ x ∂(ν a) + δ ≤ u)
    (hv : v ≤ ∫ x, truncation id ℓ x ∂(ν b) - δ) :
    (arrayMeasure ν).real (truncatedDeviation a b ℓ t u v) ≤
      2 * t * Real.exp (-(δ ^ 2 * ℓ ^ 2 / 2)) := by
  set f : ℝ → ℝ := truncation id ℓ with hf
  have hfm : Measurable f := measurable_truncation_id _
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hmem : ∀ x, f x ∈ Set.Icc (-(ℓ : ℝ)) ℓ := fun x ↦
    abs_le.1 ((abs_truncation_le_bound id ℓ x).trans_eq (abs_of_pos hℓ0))
  have hind : ∀ c : α, iIndepFun (fun l (ω : ProbSpace α ℝ) ↦ f (ω.2 l c)) (arrayMeasure ν) :=
    fun c ↦ ((iIndepFun_snd_apply_prod_streamMeasure _ ν).precomp
      (show Function.Injective (fun l : ℕ ↦ (l, c)) from fun _ _ h ↦ (Prod.mk.inj h).1)).comp
        (fun _ ↦ f) fun _ ↦ hfm
  have hmean : ∀ (c : α) (l : ℕ), ∫ ω : ProbSpace α ℝ, f (ω.2 l c) ∂(arrayMeasure ν) =
      ∫ x, f x ∂(ν c) := fun c l ↦
    (hasLaw_snd_apply_arrayMeasure ν l c).integral_comp hfm.aestronglyMeasurable
  have hexp : ∀ s ∈ Finset.Ioc (ℓ ^ 4) t,
      Real.exp (-2 * (s * δ) ^ 2 / (s * ((ℓ : ℝ) - -ℓ) ^ 2)) ≤
        Real.exp (-(δ ^ 2 * ℓ ^ 2 / 2)) := fun s hs ↦ by
    have hs1 : (ℓ : ℝ) ^ 4 ≤ s := by exact_mod_cast (Finset.mem_Ioc.1 hs).1.le
    have hs0 : (0 : ℝ) < s := (by positivity : (0 : ℝ) < (ℓ : ℝ) ^ 4).trans_le hs1
    refine Real.exp_le_exp.2 ?_
    have h1 : -2 * (s * δ) ^ 2 / (s * ((ℓ : ℝ) - -ℓ) ^ 2) = -(δ ^ 2 * (s / ℓ ^ 2) / 2) := by
      field_simp
      ring
    have h2 : (ℓ : ℝ) ^ 2 ≤ s / ℓ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact (by ring : (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 = (ℓ : ℝ) ^ 4).trans_le hs1
    rw [h1, neg_le_neg_iff]
    gcongr
  have hterm : ∀ s ∈ Finset.Ioc (ℓ ^ 4) t, (arrayMeasure ν).real
      ({ω | s * u ≤ ∑ l ∈ range s, f (ω.2 l a)} ∪ {ω | ∑ l ∈ range s, f (ω.2 l b) ≤ s * v}) ≤
        2 * Real.exp (-(δ ^ 2 * ℓ ^ 2 / 2)) := fun s hs ↦ by
    have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
    have h1 := measureReal_add_le_sum_range_le_of_mem_Icc (hind a)
      (fun l ↦ by fun_prop) (fun l ↦ .of_forall fun ω ↦ hmem _) (hmean a) s
      (y := s * δ) (by positivity)
    have h2 := measureReal_sum_range_le_sub_le_of_mem_Icc (hind b)
      (fun l ↦ by fun_prop) (fun l ↦ .of_forall fun ω ↦ hmem _) (hmean b) s
      (y := s * δ) (by positivity)
    refine (measureReal_union_le _ _).trans ?_
    rw [two_mul]
    refine add_le_add ((measureReal_mono fun ω hω ↦ ?_).trans (h1.trans (hexp s hs)))
      ((measureReal_mono fun ω hω ↦ ?_).trans (h2.trans (hexp s hs)))
    · have := mul_le_mul_of_nonneg_left hu hs0
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    · have := mul_le_mul_of_nonneg_left hv hs0
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
  have : ((t - ℓ ^ 4 : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le _ _
  calc ((t - ℓ ^ 4 : ℕ) : ℝ) * (2 * Real.exp (-(δ ^ 2 * ℓ ^ 2 / 2)))
      ≤ t * (2 * Real.exp (-(δ ^ 2 * ℓ ^ 2 / 2))) := by gcongr
    _ = _ := by ring

/-- `⌊log₂ n⌋ → ∞`. -/
lemma tendsto_natLog_two_atTop : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop.2 fun k ↦ by
    filter_upwards [eventually_ge_atTop (2 ^ k)] with n hn
    exact Nat.le_log_of_pow_le one_lt_two hn

/-- `2 t e^{-c ⌊log₂ t⌋²} ≤ 2 / t²` for `t` large. -/
lemma eventually_two_mul_exp_natLog_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℕ in atTop, 2 * t * Real.exp (-(c * (Nat.log 2 t : ℝ) ^ 2)) ≤ 2 * (1 / (t : ℝ) ^ 2) := by
  have hlog : Tendsto (fun t : ℕ ↦ (Nat.log 2 t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_natLog_two_atTop
  filter_upwards [hlog.eventually_ge_atTop (6 / c), hlog.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with t h1 h2 ht
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  set ℓ : ℝ := (Nat.log 2 t : ℝ)
  have hlt : Real.log t ≤ 2 * ℓ := by
    have h : (t : ℝ) ≤ 2 ^ (Nat.log 2 t + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two t).le
    have h' := Real.log_le_log ht0 h
    rw [Real.log_pow] at h'
    push_cast at h'
    nlinarith [Real.log_two_lt_d9, Real.log_pos one_lt_two]
  have h3 : 3 * Real.log t ≤ c * ℓ ^ 2 := by
    rw [div_le_iff₀ hc] at h1
    nlinarith
  have h4 : Real.exp (-(c * ℓ ^ 2)) ≤ 1 / (t : ℝ) ^ 3 := by
    calc Real.exp (-(c * ℓ ^ 2)) ≤ Real.exp (-(3 * Real.log t)) :=
          Real.exp_le_exp.2 (neg_le_neg h3)
      _ = 1 / (t : ℝ) ^ 3 := by
          rw [Real.exp_neg, show 3 * Real.log t = ((3 : ℕ) : ℝ) * Real.log t by norm_num,
            Real.exp_natCast_mul, Real.exp_log ht0, one_div]
  calc 2 * t * Real.exp (-(c * ℓ ^ 2)) ≤ 2 * t * (1 / (t : ℝ) ^ 3) := by gcongr
    _ = 2 * (1 / (t : ℝ) ^ 2) := by field_simp

end Deviation

/-! ### The number of pulls of a suboptimal arm -/

section PullCount

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- Along almost every run, the pulls of `a` before the round `T` are at most `ℓ(T)⁴ + 1` pulls at a
round `t` with `N_a(t) ≤ ℓ(t)⁴`, the pulls before the round `n₀`, and the rounds `t ∈ [n₀, T)` where
`truncatedDeviation` holds at a level `u` between the two arms. -/
lemma ae_pullCount_truncatedMeanLearner_le (ν : Kernel α ℝ) [IsMarkovKernel ν] (a b : α) (u : ℝ)
    (n₀ T : ℕ) : ∀ᵐ ω ∂(arrayMeasure ν),
      pullCount (action (truncatedMeanLearner (α := α))) a T ω ≤ Nat.log 2 T ^ 4 + 1 + n₀ +
        ∑ t ∈ Finset.Ico n₀ T,
          (truncatedDeviation a b (Nat.log 2 t) t u u).indicator (fun _ ↦ 1) ω := by
  classical
  have : StandardBorelSpace α := inferInstance
  set alg := truncatedMeanLearner (α := α) with halg
  have hseq := LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit alg ν
  filter_upwards [LMLExplore.Bandits.IndexAlgorithm.index_le_index_action hseq] with ω hω
  set N : ℕ → ℕ := fun t ↦ pullCount (action alg) a t ω with hN
  set S₁ := (range T).filter fun t ↦ action alg t ω = a ∧ N t ≤ Nat.log 2 t ^ 4
  set S₂ := (Ico n₀ T).filter fun t ↦ ω ∈ truncatedDeviation a b (Nat.log 2 t) t u u
  have hS₁ : S₁.card ≤ Nat.log 2 T ^ 4 + 1 := by
    rw [← Finset.card_range (Nat.log 2 T ^ 4 + 1)]
    refine card_le_card_of_injOn N (fun t ht ↦ ?_) fun t₁ h₁ t₂ h₂ h ↦ ?_
    · obtain ⟨htT, -, ht⟩ := mem_filter.1 (Finset.mem_coe.1 ht)
      refine Finset.mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (ht.trans ?_)))
      exact Nat.pow_le_pow_left (Nat.log_mono_right (mem_range.1 htT).le) 4
    · have h1 := (mem_filter.1 (Finset.mem_coe.1 h₁)).2.1
      have h2 := (mem_filter.1 (Finset.mem_coe.1 h₂)).2.1
      exact LMLExplore.injective_pullCount_action (action alg) ω <|
        Prod.ext (by dsimp only; rw [h1, h2]; exact h) (h1.trans h2.symm)
  have hsub : (range T).filter (fun t ↦ action alg t ω = a) ⊆ S₁ ∪ range n₀ ∪ S₂ := by
    intro t ht
    obtain ⟨htT, hta⟩ := mem_filter.1 ht
    by_cases h1 : N t ≤ Nat.log 2 t ^ 4
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨htT, hta, h1⟩))
    by_cases h2 : t < n₀
    · exact mem_union_left _ (mem_union_right _ (mem_range.2 h2))
    refine mem_union_right _ (mem_filter.2 ⟨mem_Ico.2 ⟨not_lt.1 h2, mem_range.1 htT⟩, ?_⟩)
    have hle := hω t b
    rw [← hist_eq_history, hta] at hle
    have hNa : ¬ pullCount' t (hist alg ω t) a ≤ Nat.log 2 t ^ 4 := by
      rwa [← pullCount_action_eq]
    have hNb : ¬ pullCount' t (hist alg ω t) b ≤ Nat.log 2 t ^ 4 := fun hb ↦ by
      simp only [truncatedMeanIndex, hb, hNa, ↓reduceIte, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    simp only [truncatedMeanIndex, hNa, hNb, ↓reduceIte, EReal.coe_le_coe_iff,
      empMean'_mapFeedback_hist_eq] at hle
    rw [← pullCount_action_eq, not_le] at hNa hNb
    simp only [truncatedDeviation, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
    have ha0 : (0 : ℝ) < pullCount (action alg) a t ω := by
      exact_mod_cast (Nat.zero_le _).trans_lt hNa
    have hb0 : (0 : ℝ) < pullCount (action alg) b t ω := by
      exact_mod_cast (Nat.zero_le _).trans_lt hNb
    rcases le_total u ((∑ l ∈ range (pullCount (action alg) a t ω),
      truncation id (Nat.log 2 t) (ω.2 l a)) / pullCount (action alg) a t ω)
      with h | h
    · exact ⟨_, mem_Ioc.2 ⟨hNa, pullCount_le a t ω⟩, Or.inl (by rwa [le_div_iff₀' ha0] at h)⟩
    · exact ⟨_, mem_Ioc.2 ⟨hNb, pullCount_le b t ω⟩,
        Or.inr (by have := hle.trans h; rwa [div_le_iff₀' hb0] at this)⟩
  calc pullCount (action alg) a T ω = ((range T).filter fun t ↦ action alg t ω = a).card := rfl
    _ ≤ S₁.card + n₀ + S₂.card := by
        refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
        gcongr
        exact (card_union_le _ _).trans_eq (by rw [card_range])
    _ ≤ _ := by
        have : S₂.card = ∑ t ∈ Finset.Ico n₀ T,
            (truncatedDeviation a b (Nat.log 2 t) t u u).indicator (fun _ ↦ 1) ω := by
          simp only [S₂, card_filter, Set.indicator_apply]
        rw [this]
        gcongr

/-- **The number of pulls of a suboptimal arm**: on a bandit whose rewards have a mean,
`truncatedMeanLearner` pulls a suboptimal arm at most `⌊log₂ T⌋⁴ + C` times in expectation before
the round `T`, for some `C` that does not depend on `T`. -/
lemma exists_integral_pullCount_truncatedMeanLearner_le {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ∀ a, Integrable id (ν a)) {a : α} (ha : 0 < gap ν a) :
    ∃ C : ℝ, ∀ T : ℕ, ∫ ω, (pullCount IT.action a T ω : ℝ)
      ∂(trajMeasure truncatedMeanLearner (Environment.bandit ν)) ≤ (Nat.log 2 T : ℝ) ^ 4 + C := by
  have : StandardBorelSpace α := inferInstance
  set alg := truncatedMeanLearner (α := α)
  set b := bestArm ν
  set Δ := gap ν a with hΔ
  have hgap : ∫ x, id x ∂(ν b) - ∫ x, id x ∂(ν a) = Δ := by
    have h1 : gap ν b = 0 := gap_bestArm
    rw [gap] at h1
    rw [hΔ, gap]
    linarith
  set u := ∫ x, id x ∂(ν a) + Δ / 2 with hu
  have hlog := tendsto_natLog_two_atTop
  have hbias : ∀ c : α, ∀ᶠ t : ℕ in atTop,
      |∫ x, truncation id (Nat.log 2 t) x ∂(ν c) - ∫ x, id x ∂(ν c)| < Δ / 4 :=
    fun c ↦ by
      have h := ((tendsto_integral_truncation (hν c)).comp
        (tendsto_natCast_atTop_atTop.comp hlog)).eventually
        (Metric.ball_mem_nhds _ (by positivity : 0 < Δ / 4))
      simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_apply] using h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hbias a).and ((hbias b).and
    ((hlog.eventually_ge_atTop 1).and
      (eventually_two_mul_exp_natLog_le (c := (Δ / 4) ^ 2 / 2) (by positivity)))))
  have hprob : ∀ t, n₀ ≤ t → (arrayMeasure ν).real
      (truncatedDeviation a b (Nat.log 2 t) t u u) ≤ 2 * (1 / (t : ℝ) ^ 2) := fun t ht ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hn₀ t ht
    rw [abs_lt] at h1 h2
    refine (measureReal_truncatedDeviation_le a b h3 t (δ := Δ / 4) (by positivity)
      (by rw [hu]; linarith) (by rw [hu]; linarith)).trans (le_trans (le_of_eq ?_) h4)
    congr 3
    ring
  have hsum : Summable fun t : ℕ ↦ 2 * (1 / (t : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left 2
  set C₀ := ∑' t : ℕ, 2 * (1 / (t : ℝ) ^ 2)
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun t ↦ by positivity
  refine ⟨1 + n₀ + C₀, fun T ↦ ?_⟩
  have hlint : ∫⁻ ω, (pullCount (action alg) a T ω : ℝ≥0∞) ∂(arrayMeasure ν) ≤
      ENNReal.ofReal ((Nat.log 2 T : ℝ) ^ 4 + (1 + n₀ + C₀)) := by
    have hae : ∀ᵐ ω ∂(arrayMeasure ν), (pullCount (action alg) a T ω : ℝ≥0∞) ≤
        ((Nat.log 2 T ^ 4 + 1 + n₀ : ℕ) : ℝ≥0∞) + ∑ t ∈ Finset.Ico n₀ T,
          (truncatedDeviation a b (Nat.log 2 t) t u u).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
      filter_upwards [ae_pullCount_truncatedMeanLearner_le ν a b u n₀ T] with ω hω
      refine (Nat.cast_le.2 hω).trans_eq ?_
      rw [Nat.cast_add, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases h : ω ∈ truncatedDeviation a b (Nat.log 2 t) t u u <;> simp [h]
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ fun t _ ↦
        measurable_const.indicator (measurableSet_truncatedDeviation _ _ _ _ _ _)]
    simp_rw [lintegral_indicator_const (measurableSet_truncatedDeviation _ _ _ _ _ _), one_mul]
    have hE : ∑ t ∈ Finset.Ico n₀ T, arrayMeasure ν (truncatedDeviation a b (Nat.log 2 t) t u u) ≤
        ENNReal.ofReal C₀ := by
      calc _ ≤ ∑ t ∈ Finset.Ico n₀ T, ENNReal.ofReal (2 * (1 / (t : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun t ht ↦ by
              rw [← ofReal_measureReal]
              exact ENNReal.ofReal_le_ofReal (hprob t (mem_Ico.1 ht).1)
        _ = ENNReal.ofReal (∑ t ∈ Finset.Ico n₀ T, 2 * (1 / (t : ℝ) ^ 2)) :=
            (ENNReal.ofReal_sum_of_nonneg fun t _ ↦ by positivity).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (hsum.sum_le_tsum _ fun t _ ↦ by positivity)
    refine (add_le_add_right hE _).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity) hC₀]
    congr 1
    push_cast
    ring
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  rw [← hseq.lintegral_pullCount_eq_arrayMeasure alg ν a T] at hlint
  refine (LMLExplore.integral_pullCount_le_toReal hseq.measurable_action hlint
    ENNReal.ofReal_ne_top).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- `truncatedMeanLearner` is **uniformly fast convergent on all the bandits whose rewards have a
mean**. -/
lemma isUniformlyFastConvergent_truncatedMeanLearner :
    IsUniformlyFastConvergent (truncatedMeanLearner (α := α))
      (productClass fun _ : α ↦ {Q | Integrable id Q}) := by
  intro ν hν _ a ha p hp _
  obtain ⟨C, hC⟩ := exists_integral_pullCount_truncatedMeanLearner_le hν ha
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T ^ (4 : ℝ) / (T : ℝ) ^ p) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop 4 hp).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun T : ℕ ↦ C / (T : ℝ) ^ p) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).const_div_atTop C
  have hup := (hlog.const_mul ((Real.log 2 ^ 4)⁻¹)).add hconst
  rw [mul_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards with T
    exact div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    have hl : (Nat.log 2 T : ℝ) ^ 4 ≤ (Real.log 2 ^ 4)⁻¹ * Real.log T ^ (4 : ℝ) := by
      have h := Real.natLog_le_logb T 2
      rw [Real.logb, Nat.cast_ofNat] at h
      calc (Nat.log 2 T : ℝ) ^ 4 ≤ (Real.log T / Real.log 2) ^ 4 := by gcongr
        _ = _ := by
          rw [div_pow, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
    calc _ ≤ ((Nat.log 2 T : ℝ) ^ 4 + C) / (T : ℝ) ^ p := by gcongr; exact hC T
      _ ≤ ((Real.log 2 ^ 4)⁻¹ * Real.log T ^ (4 : ℝ) + C) / (T : ℝ) ^ p := by gcongr
      _ = _ := by ring

/-- `truncatedMeanLearner` is **consistent on all the bandits whose rewards have a mean**, without
any bound on their moments. -/
lemma isConsistent_truncatedMeanLearner :
    LMLExplore.Bandits.IsConsistent (truncatedMeanLearner (α := α))
      (productClass fun _ : α ↦ {Q | Integrable id Q}) :=
  isUniformlyFastConvergent_truncatedMeanLearner.isConsistent

/-- `truncatedMeanLearner` is consistent over `𝓗_κ^α` for every `κ`: a law of `𝓗_κ` has a finite
fourth moment, hence a mean. -/
lemma isConsistent_truncatedMeanLearner_kurtosisLaws (κ : ℝ) :
    LMLExplore.Bandits.IsConsistent (truncatedMeanLearner (α := α))
      (productClass fun _ : α ↦ kurtosisLaws κ) := by
  have h : IsUniformlyFastConvergent (truncatedMeanLearner (α := α))
      (productClass fun _ : α ↦ kurtosisLaws κ) := by
    intro ν hν _
    refine isUniformlyFastConvergent_truncatedMeanLearner ν fun a ↦ ?_
    exact P007.integrable_id_of_integrable_pow_four (hν a).2.1
  exact h.isConsistent

end PullCount

end Incognita.StochasticBandits
