/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P006.UCB
public import Incognita.P008.Alternative
public import Incognita.TransferBandits.BlockCappedUCB
public import Incognita.TransferBandits.OnlineKL

/-! # P010, `lem:termA`: the optimal arm is not underestimated online

Proof of [INC-P010, Lemma `lem:termA`]. The paper works in the stack model (Lemma `lem:stack`); the
Lean proof works instead in LML's canonical interaction: for a fixed source data `s`, the law
`Q^T_{π(s),ν}` of the online history is LML's law of the first `T` rounds of a bandit algorithm
playing `π(s)` (`onlineKernel_apply_eq_map_trajMeasure`), and LML's union bound over the count
with Hoeffding's inequality (`prob_exists_empMean_sub_le_neg_sqrt_le`) holds there for every
algorithm. The bound does not use the learner: it holds for every transfer learner, `BC-UCB`
included.

## Main statements

* `integral_onlineKernel_eq_integral_trajMeasure`: an expectation under `Q^T_{π(s),ν}` is an
  expectation under LML's law of the trajectory.
* `ucbIndex_history`, `pullCount_ne_zero_of_ucbIndex_lt`: the UCB1 index along a run; at a round
  `t ≥ 2` an arm whose index is below `1` has been pulled.
* `prob_underestimate_le_cube`: `P(UCB_k(t) ≤ μ_k, N_k(t) ≠ 0) ≤ t^{-3}`, for every algorithm.
* `sum_Ico_one_div_cube_le`: `∑_{t = K}^{T-1} t^{-3} ≤ 1/4` for `K ≥ 2`.
* `Incognita.P010.online_term`: the frozen statement `Incognita.Statements.P010.online_term`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning Bandits Incognita.TransferBandits

open scoped ENNReal NNReal

namespace Incognita.P010

section Steps

variable {α : Type*}

/-! ### From the online law to LML's trajectory -/

/-- An expectation under the online law `Q^T_{π(s),ν}` is the expectation, under LML's law of the
trajectory of any bandit algorithm playing `π(s)`, of the same function of the first `T` pairs. -/
lemma integral_onlineKernel_eq_integral_trajMeasure [MeasurableSpace α] {π : TransferAlgorithm α}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {s : Source α} {alg : Algorithm Unit α ℝ}
    (halg : ∀ n (x : Fin n → α × ℝ), alg.policy n (pairsHist x, ()) = π.policy n (s, x))
    {T : ℕ} {F : (Fin T → α × ℝ) → ℝ} (hF : Measurable F) :
    ∫ h, F h ∂(onlineKernel π ν T s) =
      ∫ ω, F (histPairs (IT.hist T ω)) ∂(trajMeasure alg (Environment.bandit ν)) := by
  rw [onlineKernel_apply_eq_map_trajMeasure π ν s alg halg T,
    integral_map (by fun_prop) hF.aestronglyMeasurable]

/-- The first `t` pairs of the first `T` pairs of an LML trajectory are its first `t` rounds. -/
lemma pairsHist_take_histPairs_hist {T t : ℕ} (ht : t ≤ T) (ω : ℕ → Round Unit α ℝ) :
    pairsHist (Fin.take t ht (histPairs (IT.hist T ω))) =
      history IT.obs IT.action IT.feedback t ω :=
  rfl

/-- Taking the first `t` rounds of an online history is measurable. -/
lemma measurable_take [MeasurableSpace α] {T t : ℕ} (ht : t ≤ T) :
    Measurable fun h : Fin T → α × ℝ ↦ Fin.take t ht h :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

/-! ### The UCB1 index along a run -/

variable [DecidableEq α] {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
  {ω : Ω} {n : ℕ} {b : α}

/-- Along a run, the UCB1 index is the empirical mean plus `√(2 log n / max(N_b(n), 1))`. -/
lemma ucbIndex_history :
    BatchedBandits.ucbIndex (history O A R n ω) b =
      empMean A R b n ω + √(2 * Real.log n / max (pullCount A b n ω : ℝ) 1) := by
  rw [BatchedBandits.ucbIndex, ← empMean_eq_empMean' (O := O),
    ← pullCount_eq_pullCount' (O := O) (R' := R)]

/-- At a round `n ≥ 2`, an arm never pulled has the index `√(2 log n) > 1`: an arm whose index is
below a level `m ≤ 1` has been pulled. -/
lemma pullCount_ne_zero_of_ucbIndex_lt (hn : 2 ≤ n) {m : ℝ} (hm : m ≤ 1)
    (h : BatchedBandits.ucbIndex (history O A R n ω) b < m) : pullCount A b n ω ≠ 0 := by
  intro h0
  have he : empMean A R b n ω = 0 := by simp [empMean, h0]
  rw [ucbIndex_history, he, h0] at h
  have hlog : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h2 := Real.log_two_gt_d9
  have h1 : (1 : ℝ) < √(2 * Real.log n) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  simp only [Nat.cast_zero, zero_le_one, max_eq_right, div_one, zero_add] at h
  linarith

/-! ### Concentration -/

/-- For every natural `t`, `t e^(-4 log t) ≤ t^{-3}` (both sides are `0` at `t = 0`). -/
lemma mul_exp_neg_four_mul_log_le_cube (t : ℕ) :
    (t : ℝ) * Real.exp (-(4 * Real.log t)) ≤ 1 / (t : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · simp [h0]
  have ht : (0 : ℝ) < t := by exact_mod_cast h0
  rw [show 4 * Real.log t = Real.log ((t : ℝ) ^ 4) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_neg, Real.exp_log (by positivity)]
  apply le_of_eq
  field_simp

/-- [INC-P010, proof of Lemma `lem:termA`, display] For a law `ν_b` on `[0, 1]`, the probability
that `b` has been pulled before the round `t` and that `ȳ_b + √(2 log t / N_b(t))` is at most its
mean is at most `t^{-3}`, for every bandit algorithm: LML's union bound over the count with
Hoeffding's inequality at `x = √(2 log t / u)`. -/
lemma prob_underestimate_le_cube [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [Nonempty α] {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hνb : ν b ∈ BatchedBandits.unitLaws) (t : ℕ) :
    trajMeasure alg (Environment.bandit ν) {ω | pullCount IT.action b t ω ≠ 0 ∧
        empMean IT.action IT.feedback b t ω +
          √(2 * Real.log t / pullCount IT.action b t ω) ≤ (ν b)[id]} ≤
      ENNReal.ofReal (1 / (t : ℝ) ^ 3) := by
  have hsub : HasSubgaussianMGF (fun x ↦ x - (ν b)[id]) (1 / 4) (ν b) :=
    LMLExplore.hasSubgaussianMGF_of_mem_Icc_zero_one aemeasurable_id hνb.2
  have h := prob_exists_empMean_sub_le_neg_sqrt_le (IT.isAlgEnvSeq_trajMeasure alg _) hsub
    (by norm_num) (4 * Real.log t) (t + 1)
  refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨h0, hle⟩
    refine ⟨t, t.lt_add_one, h0, ?_⟩
    have : 2 * ((1 / 4 : ℝ≥0) : ℝ) * (4 * Real.log t) / pullCount IT.action b t ω =
        2 * Real.log t / pullCount IT.action b t ω := by
      push_cast
      ring
    rw [this]
    linarith
  · push_cast
    simpa using mul_exp_neg_four_mul_log_le_cube t

/-! ### The sum over the rounds -/

/-- For `t ≥ 2`, `t^{-3} ≤ 1 / (2 (t - 1) t) - 1 / (2 t (t + 1))`. -/
lemma one_div_cube_le_sub {t : ℝ} (ht : 2 ≤ t) :
    1 / t ^ 3 ≤ 1 / (2 * (t - 1) * t) - 1 / (2 * t * (t + 1)) := by
  have h1 : 0 < t - 1 := by linarith
  have h0 : 0 < t := by linarith
  rw [show 1 / (2 * (t - 1) * t) - 1 / (2 * t * (t + 1)) = 1 / ((t - 1) * t * (t + 1)) by
    field_simp
    ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `∑_{t = 2}^{n-1} t^{-3} ≤ 1/4 - 1 / (2 (n - 1) n)` for `n ≥ 2`, by telescoping. -/
lemma sum_Ico_two_one_div_cube_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ t ∈ Ico 2 n, 1 / (t : ℝ) ^ 3 ≤ 1 / 4 - 1 / (2 * ((n : ℝ) - 1) * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have h := one_div_cube_le_sub (t := (n : ℝ)) (by exact_mod_cast hn)
    push_cast
    have e : (n : ℝ) + 1 - 1 = n := by ring
    rw [e]
    linarith

/-- [INC-P010, proof of Lemma `lem:termA`, last line] `∑_{t = K}^{T-1} t^{-3} ≤ 1/4` for `K ≥ 2`
(the paper's `∑_{t ≥ 2} t^{-3} ≤ 0.21 ≤ 1/4`). -/
lemma sum_Ico_one_div_cube_le {K : ℕ} (hK : 2 ≤ K) (T : ℕ) :
    ∑ t ∈ Ico K T, 1 / (t : ℝ) ^ 3 ≤ 1 / 4 := by
  have hsub : Ico K T ⊆ Ico 2 (T + 2) := fun t ht ↦ by
    simp only [mem_Ico] at ht ⊢
    omega
  have h := sum_Ico_two_one_div_cube_le (n := T + 2) (by omega)
  have hpos : 0 ≤ 1 / (2 * (((T + 2 : ℕ) : ℝ) - 1) * (T + 2 : ℕ)) := by
    push_cast
    have : (0 : ℝ) ≤ T := T.cast_nonneg
    exact div_nonneg zero_le_one (by nlinarith)
  calc ∑ t ∈ Ico K T, 1 / (t : ℝ) ^ 3 ≤ ∑ t ∈ Ico 2 (T + 2), 1 / (t : ℝ) ^ 3 :=
        sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ by positivity
    _ ≤ 1 / 4 := by linarith

/-! ### The term `E_on` -/

variable [Fintype α]

/-- `E_on` is a measurable function of the online history. -/
lemma measurable_onlineTerm [MeasurableSpace α] [MeasurableSingletonClass α] (k : α) (m : ℝ)
    (T : ℕ) : Measurable fun h : Fin T → α × ℝ ↦ (onlineTerm k m h : ℝ) := by
  classical
  refine measurable_from_nat.comp ?_
  have : onlineTerm (T := T) k m = fun h ↦ ∑ t : Fin T,
      if Fintype.card α ≤ (t : ℕ) ∧
        BatchedBandits.ucbIndex (pairsHist (Fin.take t t.isLt.le h)) k < m then 1 else 0 := by
    funext h
    rw [onlineTerm, card_filter]
  rw [this]
  refine Finset.measurable_sum _ fun t _ ↦ Measurable.ite ?_ measurable_const measurable_const
  simp only [Set.ofPred_and]
  refine (MeasurableSet.const _).inter (measurableSet_lt ?_ measurable_const)
  exact (BatchedBandits.measurable_ucbIndex k).comp
    ((measurable_pairsHist t).comp (measurable_take _))

/-- [INC-P010, proof of Lemma `lem:termA`, pointwise] Along an LML trajectory, if the level `m` is
at most `1`, `E_on` is at most the number of rounds `t ∈ [K, T)` at which `k` has been pulled and
`ȳ_k + √(2 log t / N_k(t)) ≤ m`. -/
lemma onlineTerm_histPairs_le (hK : 2 ≤ Fintype.card α) (k : α) {m : ℝ} (hm : m ≤ 1) (T : ℕ)
    (ω : ℕ → Round Unit α ℝ) :
    (onlineTerm k m (histPairs (IT.hist T ω)) : ℝ) ≤
      ∑ t ∈ Ico (Fintype.card α) T, {ω | pullCount IT.action k t ω ≠ 0 ∧
        empMean IT.action IT.feedback k t ω +
          √(2 * Real.log t / pullCount IT.action k t ω) ≤ m}.indicator 1 ω := by
  classical
  set E : ℕ → Set (ℕ → Round Unit α ℝ) := fun t ↦ {ω | pullCount IT.action k t ω ≠ 0 ∧
    empMean IT.action IT.feedback k t ω + √(2 * Real.log t / pullCount IT.action k t ω) ≤ m}
    with hE
  have hind : ∀ t, 0 ≤ (E t).indicator (1 : (ℕ → Round Unit α ℝ) → ℝ) ω :=
    fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  rw [onlineTerm, card_filter]
  push_cast
  calc ∑ t : Fin T, (if Fintype.card α ≤ (t : ℕ) ∧ BatchedBandits.ucbIndex
        (pairsHist (Fin.take t t.isLt.le (histPairs (IT.hist T ω)))) k < m then (1 : ℝ) else 0)
      ≤ ∑ t : Fin T, (if Fintype.card α ≤ (t : ℕ) then (E t).indicator 1 ω else 0) := by
        refine sum_le_sum fun t _ ↦ ?_
        split_ifs with h1 h2
        · rw [pairsHist_take_histPairs_hist] at h1
          have h0 := pullCount_ne_zero_of_ucbIndex_lt (hK.trans h1.1) hm h1.2
          rw [ucbIndex_history, max_eq_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0)]
            at h1
          rw [Set.indicator_of_mem (show ω ∈ E t from ⟨h0, h1.2.le⟩), Pi.one_apply]
        · exact absurd h1.1 h2
        · exact hind t
        · exact le_rfl
    _ = ∑ t ∈ Ico (Fintype.card α) T, (E t).indicator 1 ω := by
        rw [Fin.sum_univ_eq_sum_range (fun t ↦ if Fintype.card α ≤ t then (E t).indicator
          (1 : (ℕ → Round Unit α ℝ) → ℝ) ω else 0), ← sum_filter]
        congr 1
        ext t
        simp only [mem_filter, mem_range, mem_Ico]
        omega

end Steps

/-- [INC-P010, Lemma `lem:termA`] Let `K ≥ 2`, `L ∈ (0,1)^K`, `(ν, ν') ∈ 𝒫_L`, `a` a suboptimal
arm, `k⋆` an optimal arm and `T ≥ 3`. For every source data `s`, `E_{π(s),ν}[E_on] ≤ 1/4`, where `π`
is `BC-UCB`. The proof reads `Q^T_{π(s),ν}` as LML's law of the trajectory of a bandit algorithm
playing `π(s)` (instead of the paper's stack model, Lemma `lem:stack`) and bounds the probability of
each round by `t^{-3}` (`prob_underestimate_le_cube`). It uses neither the learner, nor `L`, `ν'`,
`a` and `T ≥ 3`. -/
@[nolint unusedArguments]
theorem online_term {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ} (_hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L) {a k₀ : α}
    (_ha : ∃ b, (ν a)[id] < (ν b)[id]) (hk₀ : (ν k₀)[id] = bestMean ν) {T : ℕ} (_hT : 3 ≤ T)
    (s : Source α) :
    ∫ h, (onlineTerm k₀ (bestMean ν) h : ℝ)
        ∂(onlineKernel (TransferAlgorithm.bcucb e L) ν T s) ≤ 1 / 4 := by
  have hν := hνν'.1
  have : IsMarkovKernel ν := hν.1
  obtain ⟨alg, halg⟩ := exists_algorithm_section (TransferAlgorithm.bcucb e L) s
  rw [integral_onlineKernel_eq_integral_trajMeasure halg (measurable_onlineTerm k₀ _ T)]
  set P := trajMeasure alg (Environment.bandit ν) with hP
  set E : ℕ → Set (ℕ → Round Unit α ℝ) := fun t ↦ {ω | pullCount IT.action k₀ t ω ≠ 0 ∧
    empMean IT.action IT.feedback k₀ t ω +
      √(2 * Real.log t / pullCount IT.action k₀ t ω) ≤ bestMean ν} with hE
  have hEm : ∀ t, MeasurableSet (E t) := fun t ↦ by
    simp only [hE, measurableSet_setOfPred]
    fun_prop
  have hintE : ∀ t, Integrable ((E t).indicator (1 : (ℕ → Round Unit α ℝ) → ℝ)) P :=
    fun t ↦ (integrable_const 1).indicator (hEm t)
  have hbound := onlineTerm_histPairs_le hK k₀ (P008.bestMean_le_one hν) T
  calc ∫ ω, (onlineTerm k₀ (bestMean ν) (histPairs (IT.hist T ω)) : ℝ) ∂P
      ≤ ∫ ω, ∑ t ∈ Ico (Fintype.card α) T, (E t).indicator 1 ω ∂P :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
          (integrable_finsetSum _ fun t _ ↦ hintE t) (.of_forall hbound)
    _ = ∑ t ∈ Ico (Fintype.card α) T, P.real (E t) := by
        rw [integral_finsetSum _ fun t _ ↦ hintE t]
        simp only [integral_indicator_one (hEm _)]
    _ ≤ ∑ t ∈ Ico (Fintype.card α) T, 1 / (t : ℝ) ^ 3 := by
        refine sum_le_sum fun t _ ↦ ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        rw [hE, ← hk₀]
        exact prob_underestimate_le_cube
          (Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν k₀) t
    _ ≤ 1 / 4 := sum_Ico_one_div_cube_le hK T

end Incognita.P010
