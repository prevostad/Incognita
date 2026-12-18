/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.Decomp
public import Incognita.P005.TermC
public import Incognita.P005.UpperDeviation
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # P005, Lemma `lem:termA`: the rounds at which the optimal arm is underestimated

Proof of the frozen statement `Incognita.Statements.P005.klucbKurt_termA` ([INC-P005, Lemma
`lem:termA`]), following the paper, in LML's array model:

* `mem_devEvent_of_klucbKurtIndex_lt`: at a round `t ≥ K` where `U_{a⋆}(t) < m⋆`, the level `m⋆` is
  not in the set defining the index, so `N 𝒦(P̂_{a⋆,N}, m⋆) > g(t, N)` with `N = N_{a⋆}(t) ≥ 1`:
  the row `a⋆` of the array is in the event of `thm:deviation`(i) at the level
  `x_t = log (t ∨ 3) + 2 log log (t ∨ 3)` (the paper's three displayed inequalities, without the
  intermediate level `μ`: the contrapositive of `m⋆ ≤ sup` is direct);
* `exp_neg_devLevel`: `e^{-x_t} = 1 / ((t ∨ 3) log² (t ∨ 3))`;
* `sum_Ico_inv_mul_log_sq_le`: `∑_{t = K}^{T-1} e^{-x_t} ≤ 2/(3 log² 3) + 1/log 3 ≤ 3/2` for
  `K ≥ 2`, by the telescoping bound `1/(t log² t) ≤ 1/log (t - 1) - 1/log t` instead of the
  integral.
-/

@[expose] public section

open MeasureTheory Finset Real Learning Bandits Bandits.ArrayModel

open ProbabilityTheory (HasLaw iIndepFun)

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- The telescoping bound `1/(t log² t) ≤ 1/log (t - 1) - 1/log t` for real `t > 2`. -/
lemma one_div_mul_log_sq_le_sub {t : ℝ} (ht : 2 < t) :
    1 / (t * log t ^ 2) ≤ 1 / log (t - 1) - 1 / log t := by
  have hl1 : 0 < log (t - 1) := log_pos (by linarith)
  have hlt : log (t - 1) < log t := log_lt_log (by linarith) (by linarith)
  have hl : 0 < log t := hl1.trans hlt
  have hdiff : 1 ≤ t * (log t - log (t - 1)) := by
    have h := log_le_sub_one_of_pos (div_pos (by linarith : 0 < t - 1) (by linarith : 0 < t))
    rw [log_div (by linarith) (by linarith)] at h
    have he : (t - 1) / t - 1 = -(1 / t) := by field_simp; ring
    rw [he] at h
    have h' : 1 / t ≤ log t - log (t - 1) := by linarith
    rwa [div_le_iff₀ (by linarith), mul_comm] at h'
  rw [div_sub_div _ _ hl1.ne' hl.ne', one_mul, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1 : log t ^ 2 ≤ t * (log t - log (t - 1)) * log t ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hdiff
  nlinarith

/-- `∑_{t=2}^{T-1} 1/((t ∨ 3) log² (t ∨ 3)) ≤ 2/(3 log² 3) + 1/log 3 - 1/log (T - 1)` for
`T ≥ 4`. -/
lemma sum_Ico_two_inv_mul_log_sq_le {T : ℕ} (hT : 4 ≤ T) :
    ∑ t ∈ Ico 2 T, 1 / (((max t 3 : ℕ) : ℝ) * log ((max t 3 : ℕ) : ℝ) ^ 2) ≤
      2 / (3 * log 3 ^ 2) + 1 / log 3 - 1 / log ((T : ℝ) - 1) := by
  induction T, hT using Nat.le_induction with
  | base =>
    rw [show Ico 2 4 = {2, 3} by decide, sum_pair (by decide)]
    norm_num
    ring_nf
    rfl
  | succ T hT ih =>
    rw [sum_Ico_succ_top (by omega)]
    have hmax : max T 3 = T := max_eq_left (by omega)
    have hT' : (2 : ℝ) < T := by exact_mod_cast (show 2 < T by omega)
    have h := one_div_mul_log_sq_le_sub hT'
    rw [hmax, Nat.cast_succ, add_sub_cancel_right]
    linarith

/-- `∑_{t=K}^{T-1} 1/((t ∨ 3) log² (t ∨ 3)) ≤ 3/2` for `K ≥ 2`: the sum from `2` is at most
`2/(3 log² 3) + 1/log 3`, and `log 3 > 1.0986`. -/
lemma sum_Ico_inv_mul_log_sq_le {K : ℕ} (hK : 2 ≤ K) (T : ℕ) :
    ∑ t ∈ Ico K T, 1 / (((max t 3 : ℕ) : ℝ) * log ((max t 3 : ℕ) : ℝ) ^ 2) ≤ 3 / 2 := by
  have hpos : ∀ t : ℕ, 0 ≤ 1 / (((max t 3 : ℕ) : ℝ) * log ((max t 3 : ℕ) : ℝ) ^ 2) :=
    fun t ↦ by positivity
  have hsub : Ico K T ⊆ Ico 2 (max T 4) := fun t ht ↦ by
    simp only [mem_Ico] at ht ⊢; omega
  refine (sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ hpos t).trans ?_
  refine (sum_Ico_two_inv_mul_log_sq_le (le_max_right T 4)).trans ?_
  have hT : (3 : ℝ) ≤ ((max T 4 : ℕ) : ℝ) - 1 := by
    have : (4 : ℝ) ≤ ((max T 4 : ℕ) : ℝ) := by exact_mod_cast le_max_right T 4
    linarith
  have hlT : 0 ≤ 1 / log (((max T 4 : ℕ) : ℝ) - 1) :=
    one_div_nonneg.2 (log_nonneg (by linarith))
  have hL := log_three_gt_d9
  have hL0 : 0 < log 3 := by linarith
  have hmain : 2 / (3 * log 3 ^ 2) + 1 / log 3 ≤ 3 / 2 := by
    rw [div_add_div _ _ (by positivity) hL0.ne', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- The level of `thm:deviation`(i) at the round `t`: `x_t = log (t ∨ 3) + 2 log log (t ∨ 3)`,
with `e^{-x_t} = 1 / ((t ∨ 3) log² (t ∨ 3))`; and `x_t ≥ 0`. -/
lemma exp_neg_devLevel (t : ℕ) :
    0 ≤ log ((max t 3 : ℕ) : ℝ) + 2 * log (log ((max t 3 : ℕ) : ℝ)) ∧
      exp (-(log ((max t 3 : ℕ) : ℝ) + 2 * log (log ((max t 3 : ℕ) : ℝ)))) =
        1 / (((max t 3 : ℕ) : ℝ) * log ((max t 3 : ℕ) : ℝ) ^ 2) := by
  set c : ℝ := ((max t 3 : ℕ) : ℝ)
  have h3 : (3 : ℝ) ≤ c := by simp only [c]; exact_mod_cast le_max_right t 3
  have hlog3 : 1 < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    exact exp_one_lt_three
  have hlc : 1 < log c := hlog3.trans_le (log_le_log (by norm_num) h3)
  refine ⟨by linarith [log_nonneg hlc.le], ?_⟩
  have h2 : 2 * log (log c) = log (log c ^ 2) := by rw [log_pow]; norm_num
  rw [h2, ← log_mul (by positivity) (by positivity), exp_neg, exp_log (by positivity), one_div]

/-- [INC-P005, proof of Lemma `lem:termA`, the three displayed inequalities] At a round `t` where
the arm `a⋆` has been pulled `N = N_{a⋆}(t) ≥ 1` times and its index is below `μ`,
`g(t, N) < N 𝒦(P̂_{a⋆,N}, μ)`: otherwise `μ` is in the set defining the index. With
`g(t, N) = x_t + 1 + 2 log (N + 1)`, the row `a⋆` is in the event of `thm:deviation`(i) at the
level `x_t`. -/
lemma lt_mul_dInf_of_klucbKurtIndex_lt {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [Nonempty α] [StandardBorelSpace α]
    {κ : ℝ} {alg : Algorithm Unit α ℝ} {ω : ProbSpace α ℝ} {a : α} {t : ℕ}
    (hN : pullCount (action alg) a t ω ≠ 0) {μ : ℝ}
    (hU : klucbKurtIndex κ t (hist alg ω t) a < (μ : EReal)) :
    ENNReal.ofReal (log ((max t 3 : ℕ) : ℝ) + 2 * log (log ((max t 3 : ℕ) : ℝ)) + 1 +
        2 * log ((pullCount (action alg) a t ω : ℝ) + 1)) <
      (pullCount (action alg) a t ω : ℝ≥0∞) * LMLExplore.Bandits.dInf (kurtosisLaws κ)
        ((pullCount (action alg) a t ω : ℝ≥0∞)⁻¹ •
          ∑ l ∈ range (pullCount (action alg) a t ω), Measure.dirac (ω.2 l a)) μ := by
  have hN' : pullCount' t (hist alg ω t) a ≠ 0 := by rwa [← pullCount_action_eq]
  simp only [klucbKurtIndex, hN', ↓reduceIte] at hU
  rw [← pullCount_action_eq, empiricalLaw_hist_eq alg ω hN] at hU
  have hg : log ((max t 3 : ℕ) : ℝ) + 2 * log (log ((max t 3 : ℕ) : ℝ)) + 1 +
      2 * log ((pullCount (action alg) a t ω : ℝ) + 1) =
      klucbKurtThreshold t (pullCount (action alg) a t ω) := by
    unfold klucbKurtThreshold
    rw [add_comm ((pullCount (action alg) a t ω : ℝ)) 1]
    ring
  rw [hg]
  by_contra hle
  exact (not_le.2 hU) (le_sSup ⟨μ, not_lt.1 hle, rfl⟩)

/-- [INC-P005, Lemma `lem:termA`] Let `κ > 1`, `ν ∈ 𝓗_κ^α` and `a⋆` an arm with `m_{a⋆} = m⋆`. For
`T ≥ 3`, with `A = ∑_{t=K}^{T-1} 1{U_{a⋆}(t) < m⋆}` as in Lemma `lem:decomp`, `KL-UCB-Kurt`
satisfies `E[A] ≤ 3/2`. As in the paper: along almost every run every arm is pulled once in the
first `K` rounds (`ae_isKLUCBKurt_action`), so at every round `t ∈ [K, T)` with `U_{a⋆}(t) < m⋆`
the row `a⋆` of the array, an independent sequence of law `ν_{a⋆}` of mean `m⋆`, is in the event
of `thm:deviation`(i) at the level `x_t` (`lt_mul_dInf_of_klucbKurtIndex_lt`), of probability at
most `e^{-x_t}` (`kinf_upper_deviation`); and `∑_{t=K}^{T-1} e^{-x_t} ≤ 3/2`
(`sum_Ico_inv_mul_log_sq_le`). The hypothesis `T ≥ 3` is not used. -/
@[nolint unusedArguments]
theorem klucbKurt_termA {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    {aStar : α} (haStar : Bandits.gap ν aStar = 0) {T : ℕ} (_hT : 3 ≤ T)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsKLUCBKurt κ alg) :
    ∫⁻ ω, ((((Finset.Ico (Fintype.card α) T).filter fun t ↦
          Incognita.StochasticBandits.klucbKurtIndex κ t (Bandits.ArrayModel.hist alg ω t)
            aStar < (((⨆ b, ∫ x, id x ∂(ν b)) : ℝ) : EReal)).card : ℕ) : ENNReal)
        ∂(Bandits.ArrayModel.arrayMeasure ν) ≤ 3 / 2 := by
  have : StandardBorelSpace α := inferInstance
  set m := ⨆ b, ∫ x, id x ∂(ν b)
  set K := Fintype.card α
  have hm : ∫ y, id y ∂(ν aStar) = m := by
    have h := haStar
    rw [Bandits.gap] at h
    linarith
  set x : ℕ → ℝ := fun t ↦ log ((max t 3 : ℕ) : ℝ) + 2 * log (log ((max t 3 : ℕ) : ℝ))
  set d : ℕ → ProbSpace α ℝ → ℝ≥0∞ := fun n ω ↦ (n : ℝ≥0∞) *
    LMLExplore.Bandits.dInf (kurtosisLaws κ)
      ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (ω.2 l aStar)) m
  set E : ℕ → Set (ProbSpace α ℝ) := fun t ↦
    {ω | ∃ n : ℕ, 1 ≤ n ∧ ENNReal.ofReal (x t + 1 + 2 * log ((n : ℝ) + 1)) ≤ d n ω}
  -- the row `a⋆` is an independent sequence of law `ν_{a⋆}`
  have hlaw : ∀ l, HasLaw (fun ω : ProbSpace α ℝ ↦ ω.2 l aStar) (ν aStar) (arrayMeasure ν) :=
    fun l ↦ hasLaw_snd_apply_arrayMeasure ν l aStar
  have hind : iIndepFun (fun l (ω : ProbSpace α ℝ) ↦ ω.2 l aStar) (arrayMeasure ν) :=
    (iIndepFun_snd_apply_prod_streamMeasure _ ν).precomp
      (show Function.Injective (fun l : ℕ ↦ (l, aStar)) from fun _ _ h ↦ (Prod.mk.inj h).1)
  have hdev := (kinf_upper_deviation hκ (hν aStar) hlaw hind).1
  rw [hm] at hdev
  have hE_le : ∀ t, arrayMeasure ν (E t) ≤ ENNReal.ofReal (exp (-x t)) :=
    fun t ↦ hdev (x t) (exp_neg_devLevel t).1
  have hEmeas : ∀ t, MeasurableSet (E t) := fun t ↦ by
    have hEt : E t = ⋃ n : ℕ, {ω | 1 ≤ n ∧
        ENNReal.ofReal (x t + 1 + 2 * log ((n : ℝ) + 1)) ≤ d n ω} := by
      ext ω; simp [E]
    rw [hEt]
    refine MeasurableSet.iUnion fun n ↦ ?_
    by_cases hn : 1 ≤ n
    · have hd : Measurable (d n) :=
        measurable_const.mul ((measurable_dInf_empirical_range hκ hn m).comp
          (show Measurable fun ω : ProbSpace α ℝ ↦ fun l ↦ ω.2 l aStar by fun_prop))
      simp only [hn, true_and]
      exact measurableSet_le measurable_const hd
    · simp only [hn, false_and, Set.ofPred_false, MeasurableSet.empty]
  -- the pointwise bound, along almost every run
  have hpt : ∀ᵐ ω ∂(arrayMeasure ν),
      ((((Ico K T).filter fun t ↦ klucbKurtIndex κ t (hist alg ω t) aStar < (m : EReal)).card :
        ℕ) : ℝ≥0∞) ≤ ∑ t ∈ Ico K T, (E t).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    classical
    filter_upwards [ae_isKLUCBKurt_action hκ halg ν] with ω hω
    have hK : ∀ b, pullCount (action alg) b K ω = 1 :=
      LMLExplore.pullCount_card_eq_one_of_forall_pullCount_action_eq_zero fun t ht ↦ by
        obtain ⟨b, hb⟩ :=
          LMLExplore.exists_pullCount_eq_zero_of_lt_card (A := action alg) (ω := ω) ht
        rw [pullCount_action_eq] at hb ⊢
        exact (hω t).1 ⟨b, hb⟩
    have hsub : ((Ico K T).filter fun t ↦ klucbKurtIndex κ t (hist alg ω t) aStar < (m : EReal))
        ⊆ (Ico K T).filter fun t ↦ ω ∈ E t := by
      intro t ht
      obtain ⟨htI, hU⟩ := mem_filter.1 ht
      refine mem_filter.2 ⟨htI, ?_⟩
      have hN1 : 1 ≤ pullCount (action alg) aStar t ω :=
        (hK aStar).symm.le.trans (pullCount_mono (A := action alg) aStar (mem_Ico.1 htI).1 ω)
      exact ⟨_, hN1, (lt_mul_dInf_of_klucbKurtIndex_lt (by omega) hU).le⟩
    refine (Nat.cast_le.2 (card_le_card hsub)).trans_eq ?_
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases ht : ω ∈ E t <;> simp [ht]
  have hsum := sum_Ico_inv_mul_log_sq_le (show 2 ≤ K from Fintype.one_lt_card) T
  calc _ ≤ ∫⁻ ω, ∑ t ∈ Ico K T, (E t).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂(arrayMeasure ν) :=
        lintegral_mono_ae hpt
    _ = ∑ t ∈ Ico K T, arrayMeasure ν (E t) := by
        rw [lintegral_finsetSum _ fun t _ ↦ measurable_const.indicator (hEmeas t)]
        simp_rw [lintegral_indicator_const (hEmeas _) 1, one_mul]
    _ ≤ ∑ t ∈ Ico K T, ENNReal.ofReal (exp (-x t)) := sum_le_sum fun t _ ↦ hE_le t
    _ = ENNReal.ofReal (∑ t ∈ Ico K T, exp (-x t)) :=
        (ENNReal.ofReal_sum_of_nonneg fun t _ ↦ (exp_pos _).le).symm
    _ ≤ ENNReal.ofReal (3 / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp_rw [x, (exp_neg_devLevel _).2]
        exact hsum
    _ = 3 / 2 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num

end Incognita.P005
