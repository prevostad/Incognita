/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Moments.Hoeffding
public import Incognita.P002.Lower
public import Incognita.P008.ChangeOfMeasure
public import Incognita.P010.StackModel
public import Incognita.P013.RoundedHistory
public import Incognita.P016.UniformLLN
public import Incognita.TransferBandits.LawTransferUpper

/-! # P016: a learner that explores the arms in the order of their source caps

The proofs of [INC-P016, Corollary `cor:nobest` and Proposition `prop:peek`] need one learner each,
that pulls a bounded number of times the arms whose ceiling, read on the source data, is too low.
Both are instances of one explicit learner. It is given a *cap* `cap s k` of each arm, a function of
the source data `s`, an exploration length `m ≥ 1` and a bonus `τ`. At each round it pulls an arm
that maximises the index equal to `cap s k` while the arm `k` has fewer than `m` pulls, and to the
empirical mean of `k` plus `τ` afterwards. So the arms are explored in the decreasing order of their
caps, and an arm whose cap is below the index of an explored arm is never pulled.

* `exists_cappedExplore`: the learner exists; its choices are deterministic.
* `sumRewards'_stackHist`: in the stack model, the rewards of an arm are the first values of its
  stack.
* `onlineCount_le_of_index`, `onlineCount_eq_zero_of_index`: the two bounds on one path.
* `lintegral_onlineCount_le_of_mean`, `lintegral_onlineCount_le_of_cap`: the expected numbers of
  pulls, from the paths and Hoeffding's inequality.
* `eventually_mul_ofReal_exp_div_le_one`, `tendsto_integral_onlineCount_div_rpow`,
  `iSup_lintegral_onlineCount_lt_top`: from these bounds to consistency and to bounded pulls.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P016

/-- The learner of this file, with its choice functions `f s n`: at each round, it pulls an arm of
maximal index, the cap `cap s k` for an arm `k` pulled fewer than `m` times, the empirical mean plus
`τ` for the others. -/
lemma exists_cappedExplore {α : Type*} [Finite α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {cap : Source α → α → ℝ}
    (hcap : ∀ k, Measurable fun s ↦ cap s k) (m : ℕ) (τ : ℝ) :
    ∃ (π : TransferAlgorithm α) (f : Source α → (n : ℕ) → (Fin n → α × ℝ) → α),
      (∀ s n, Measurable (f s n)) ∧ (∀ s n h, π.policy n (s, h) = Measure.dirac (f s n h)) ∧
      ∀ s n h k, (if onlineCount k h < m then cap s k else empMean' n (pairsHist h) k + τ) ≤
        if onlineCount (f s n h) h < m then cap s (f s n h)
        else empMean' n (pairsHist h) (f s n h) + τ := by
  have := Fintype.ofFinite α
  let U : (n : ℕ) → Source α × (Fin n → α × ℝ) → α → ℝ := fun n p k ↦
    if onlineCount k p.2 < m then cap p.1 k else empMean' n (pairsHist p.2) k + τ
  have hU : ∀ n k, Measurable fun p ↦ U n p k := fun n k ↦
    Measurable.ite (measurableSet_lt ((measurable_onlineCount k).comp measurable_snd)
      measurable_const) ((hcap k).comp measurable_fst)
      ((((measurable_empMean' n k).comp (measurable_pairsHist n)).comp measurable_snd).add_const τ)
  let F : (n : ℕ) → Source α × (Fin n → α × ℝ) → α := fun n p ↦
    BatchedBandits.firstArgmax (Fintype.equivFin α).symm (U n p)
  have hF : ∀ n, Measurable (F n) := fun n ↦ BatchedBandits.measurable_firstArgmax _ (hU n)
  exact ⟨{ policy := fun n ↦ Kernel.deterministic (F n) (hF n) }, fun s n h ↦ F n (s, h),
    fun s n ↦ (hF n).comp measurable_prodMk_left, fun s n h ↦ Kernel.deterministic_apply (hF n) _,
    fun s n h k ↦ BatchedBandits.firstArgmax_spec _ (U n (s, h)) k⟩

/-! ### One path -/

section Path

variable {α : Type*} {f : (n : ℕ) → (Fin n → α × ℝ) → α} {X : α → ℕ → ℝ}

/-- In the stack model, the sum of the rewards of an arm is the sum of the first values of its
stack, as many as its pulls. -/
lemma sumRewards'_stackHist [DecidableEq α] (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ)
    (k : α) : ∀ n, sumRewards' n (pairsHist (stackHist f X n)) k =
      ∑ j ∈ Finset.range (onlineCount k (stackHist f X n)), X k j
  | 0 => by simp [sumRewards', onlineCount]
  | n + 1 => by
    have h : sumRewards' (n + 1) (pairsHist (stackHist f X (n + 1))) k =
        sumRewards' n (pairsHist (stackHist f X n)) k +
          if f n (stackHist f X n) = k then X k (onlineCount k (stackHist f X n)) else 0 := by
      rw [stackHist_succ]
      unfold sumRewards'
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [pairsHist]
      · by_cases hk : f n (stackHist f X n) = k <;> simp [pairsHist, hk]
    rw [h, sumRewards'_stackHist f X k n, stackHist_succ, P013.onlineCount_snoc]
    by_cases hk : f n (stackHist f X n) = k <;> simp [hk, Finset.sum_range_succ]

/-- In the stack model, the empirical mean of an arm is that of the first values of its stack. -/
lemma empMean'_stackHist [DecidableEq α] (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ)
    (k : α) (n : ℕ) : empMean' n (pairsHist (stackHist f X n)) k =
      (∑ j ∈ Finset.range (onlineCount k (stackHist f X n)), X k j) /
        onlineCount k (stackHist f X n) := by
  have hc : pullCount' n (pairsHist (stackHist f X n)) k = onlineCount k (stackHist f X n) := by
    simp only [pullCount', onlineCount, pairsHist]
    congr
  rw [empMean', sumRewards'_stackHist, hc]

variable [DecidableEq α] {c : α → ℝ} {m : ℕ} {τ v η μi μk : ℝ} {i k : α}

/-- On a path where the cap of `i` is at least `v`, and so is each of its empirical means plus `τ`
after `m` pulls, the arm pulled has an index at least `v`. -/
lemma le_index_of_le
    (hf : ∀ n h k, (if onlineCount k h < m then c k else empMean' n (pairsHist h) k + τ) ≤
      if onlineCount (f n h) h < m then c (f n h) else empMean' n (pairsHist h) (f n h) + τ)
    (hi : v ≤ c i)
    (hiX : ∀ n : ℕ, (m : ℝ) ≤ n → |(∑ j ∈ Finset.range n, X i j) / n - μi| ≤ η)
    (hv : v ≤ μi - η + τ) (n : ℕ) (hk : f n (stackHist f X n) = k) :
    v ≤ if onlineCount k (stackHist f X n) < m then c k
      else empMean' n (pairsHist (stackHist f X n)) k + τ := by
  subst hk
  refine le_trans ?_ (hf n (stackHist f X n) i)
  split_ifs with h
  · exact hi
  · rw [empMean'_stackHist]
    linarith [(abs_le.1 (hiX _ (Nat.cast_le.2 (not_lt.1 h)))).1]

/-- On such a path, an arm `k` whose empirical means after `m` pulls are too low is pulled at most
`m` times. -/
lemma onlineCount_le_of_index
    (hf : ∀ n h k, (if onlineCount k h < m then c k else empMean' n (pairsHist h) k + τ) ≤
      if onlineCount (f n h) h < m then c (f n h) else empMean' n (pairsHist h) (f n h) + τ)
    (hi : v ≤ c i)
    (hiX : ∀ n : ℕ, (m : ℝ) ≤ n → |(∑ j ∈ Finset.range n, X i j) / n - μi| ≤ η)
    (hv : v ≤ μi - η + τ)
    (hkX : ∀ n : ℕ, (m : ℝ) ≤ n → |(∑ j ∈ Finset.range n, X k j) / n - μk| ≤ η)
    (hkv : μk + η + τ < v) : ∀ n, onlineCount k (stackHist f X n) ≤ m
  | 0 => by simp [onlineCount]
  | n + 1 => by
    have ih := onlineCount_le_of_index hf hi hiX hv hkX hkv n
    rw [stackHist_succ, P013.onlineCount_snoc]
    by_cases hk : f n (stackHist f X n) = k
    · have h := le_index_of_le hf hi hiX hv n hk
      split_ifs at h with hm
      · simpa [hk] using hm
      · rw [empMean'_stackHist] at h
        linarith [(abs_le.1 (hkX _ (Nat.cast_le.2 (not_lt.1 hm)))).2]
    · simpa [hk] using ih

/-- On such a path, an arm `k` whose cap is below `v` is never pulled. -/
lemma onlineCount_eq_zero_of_index
    (hf : ∀ n h k, (if onlineCount k h < m then c k else empMean' n (pairsHist h) k + τ) ≤
      if onlineCount (f n h) h < m then c (f n h) else empMean' n (pairsHist h) (f n h) + τ)
    (hm : 1 ≤ m) (hi : v ≤ c i)
    (hiX : ∀ n : ℕ, (m : ℝ) ≤ n → |(∑ j ∈ Finset.range n, X i j) / n - μi| ≤ η)
    (hv : v ≤ μi - η + τ) (hkv : c k < v) : ∀ n, onlineCount k (stackHist f X n) = 0
  | 0 => by simp [onlineCount]
  | n + 1 => by
    have ih := onlineCount_eq_zero_of_index hf hm hi hiX hv hkv n
    rw [stackHist_succ, P013.onlineCount_snoc, ih]
    by_cases hk : f n (stackHist f X n) = k
    · have h := le_index_of_le hf hi hiX hv n hk
      rw [ih, ite_eq_left (by omega)] at h
      linarith
    · simp [hk]

end Path

/-! ### The expected numbers of pulls -/

section Expectation

variable {α : Type*} [MeasurableSpace α] {ν ν' : Kernel α ℝ}

/-- Hoeffding's inequality for the stack of an arm, uniformly over the numbers of values `≥ m`. -/
lemma measure_stack_exists_ge_le (hν : ν ∈ unitBandits α) (k : α) {m : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (hη : 0 < η) :
    sourceMeasure ν {ω | ∃ n : ℕ, (m : ℝ) ≤ n ∧
        η < |(∑ j ∈ Finset.range n, ω.2 k j) / n - (ν k)[id]|} ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * η ^ 2 * m)) / (1 - Real.exp (-(2 * η ^ 2)))) := by
  have hν1 : IsMarkovKernel ν := hν.1
  have hlaw : ∀ j, MeasurePreserving (fun ω : SourceSpace α ↦ ω.2 k j) (sourceMeasure ν) (ν k) :=
    fun j ↦ ⟨by fun_prop, map_eval_sourceMeasure ν k j⟩
  exact measure_exists_ge_abs_div_sub_gt_le (iIndepFun_stack_sourceMeasure ν k)
    (fun j ↦ (hlaw j).measurable.aemeasurable)
    (fun j ↦ (hlaw j).quasiMeasurePreserving.ae (hν.2 k))
    (fun j ↦ by
      rw [← (hlaw j).map_eq, integral_map (hlaw j).measurable.aemeasurable (by fun_prop)]
      rfl)
    hη (by exact_mod_cast hm)

variable [MeasurableSingletonClass α]
  {π : TransferAlgorithm α} {f : Source α → (n : ℕ) → (Fin n → α × ℝ) → α}

/-- The expected number of pulls of a learner with deterministic choices, when it is at most `b` on
the paths outside a set `A` of source points and a set `B` of target stacks. -/
lemma lintegral_onlineCount_le_add_measure [Finite α] [IsMarkovKernel ν] [IsMarkovKernel ν']
    (hfm : ∀ s n, Measurable (f s n)) (hπ : ∀ s n h, π.policy n (s, h) = Measure.dirac (f s n h))
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) (T : ℕ) (k : α) {b : ℕ}
    {A B : Set (SourceSpace α)} (h : ∀ ω ∉ A, ∀ ω' ∉ B,
      onlineCount k (stackHist (f (sourceData N ω)) ω'.2 T) ≤ b) :
    ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T) ≤
      b + T * (sourceMeasure ν' A + sourceMeasure ν B) := by
  classical
  have hsnd : (sourceMeasure ν).map Prod.snd =
      Measure.infinitePi fun a : α ↦ Measure.infinitePi fun _ : ℕ ↦ ν a := by
    rw [sourceMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  have hc : Measurable fun h : Fin T → α × ℝ ↦ (onlineCount k h : ℝ≥0∞) :=
    measurable_from_top.comp (measurable_onlineCount k)
  have hin : ∀ ω, ∫⁻ h, (onlineCount k h : ℝ≥0∞) ∂(onlineKernel π ν T (sourceData N ω)) ≤
      (b + T * sourceMeasure ν B) + A.indicator (fun _ ↦ (T : ℝ≥0∞)) ω := fun ω ↦ by
    have hs := P010.measurable_stackHist (hfm (sourceData N ω)) T
    rw [P010.onlineKernel_apply_eq_map_stackHist (hfm _) (hπ _) ν T, lintegral_map hc hs, ← hsnd,
      lintegral_map (f := fun X ↦ (onlineCount k (stackHist (f (sourceData N ω)) X T) : ℝ≥0∞))
        (hc.comp hs) measurable_snd]
    calc _ ≤ ∫⁻ ω', ((b + A.indicator (fun _ ↦ (T : ℝ≥0∞)) ω) +
          B.indicator (fun _ ↦ (T : ℝ≥0∞)) ω') ∂(sourceMeasure ν) := by
          refine lintegral_mono fun ω' ↦ ?_
          have hT : (onlineCount k (stackHist (f (sourceData N ω)) ω'.2 T) : ℝ≥0∞) ≤ T := by
            exact_mod_cast P002.onlineCount_le k _
          by_cases hA : ω ∈ A
          · simp only [hA, Set.indicator_of_mem]
            exact hT.trans (le_add_self.trans le_self_add)
          · by_cases hB : ω' ∈ B
            · simp only [hB, Set.indicator_of_mem]
              exact hT.trans le_add_self
            · refine le_trans ?_ (le_self_add.trans le_self_add)
              exact_mod_cast h ω hA ω' hB
      _ ≤ (b + A.indicator (fun _ ↦ (T : ℝ≥0∞)) ω) + T * sourceMeasure ν B := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
          exact add_le_add_right (lintegral_indicator_const_le _ _) _
      _ = _ := by ring
  rw [lintegral_onlineCount_gameMeasure hN]
  refine (lintegral_mono hin).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add_right (lintegral_indicator_const_le _ _) _).trans (le_of_eq ?_)
  ring

variable [Finite α] [DecidableEq α] {cap : Source α → α → ℝ} {m : ℕ} {τ v η : ℝ} {i k : α}

/-- **A suboptimal arm.** If the cap of `i` is at least `v` outside `A`, and `μ_k + η + τ < v ≤
μ_i - η + τ`, the arm `k` is pulled at most `m` times, except on `A` and on an event where
Hoeffding's inequality fails. -/
lemma lintegral_onlineCount_le_of_mean (hν : ν ∈ unitBandits α) [IsMarkovKernel ν']
    (hfm : ∀ s n, Measurable (f s n)) (hπ : ∀ s n h, π.policy n (s, h) = Measure.dirac (f s n h))
    (hf : ∀ s n h k, (if onlineCount k h < m then cap s k else empMean' n (pairsHist h) k + τ) ≤
      if onlineCount (f s n h) h < m then cap s (f s n h)
      else empMean' n (pairsHist h) (f s n h) + τ)
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) (T : ℕ) (hm : 1 ≤ m) (hη : 0 < η)
    (hv : v ≤ (ν i)[id] - η + τ) (hkv : (ν k)[id] + η + τ < v) :
    ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T) ≤
      m + T * (sourceMeasure ν' {ω | cap (sourceData N ω) i < v} +
        2 * ENNReal.ofReal
          (2 * Real.exp (-(2 * η ^ 2 * m)) / (1 - Real.exp (-(2 * η ^ 2))))) := by
  have hν1 : IsMarkovKernel ν := hν.1
  refine (lintegral_onlineCount_le_add_measure hfm hπ hN T k (b := m)
    (A := {ω | cap (sourceData N ω) i < v})
    (B := {ω | ∃ n : ℕ, (m : ℝ) ≤ n ∧ η < |(∑ j ∈ Finset.range n, ω.2 i j) / n - (ν i)[id]|} ∪
      {ω | ∃ n : ℕ, (m : ℝ) ≤ n ∧ η < |(∑ j ∈ Finset.range n, ω.2 k j) / n - (ν k)[id]|})
    fun ω hω ω' hω' ↦ ?_).trans ?_
  · simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hω hω'
    exact onlineCount_le_of_index (hf _) hω hω'.1 hv hω'.2 hkv T
  · gcongr
    rw [two_mul]
    exact (measure_union_le _ _).trans (add_le_add (measure_stack_exists_ge_le hν i hm hη)
      (measure_stack_exists_ge_le hν k hm hη))

/-- **An arm with a low cap.** If `v ≤ μ_i - η + τ`, the arm `k` is never pulled, except when the
cap of `i` is below `v`, when that of `k` is at least `v`, or on an event where Hoeffding's
inequality fails. -/
lemma lintegral_onlineCount_le_of_cap (hν : ν ∈ unitBandits α) [IsMarkovKernel ν']
    (hfm : ∀ s n, Measurable (f s n)) (hπ : ∀ s n h, π.policy n (s, h) = Measure.dirac (f s n h))
    (hf : ∀ s n h k, (if onlineCount k h < m then cap s k else empMean' n (pairsHist h) k + τ) ≤
      if onlineCount (f s n h) h < m then cap s (f s n h)
      else empMean' n (pairsHist h) (f s n h) + τ)
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) (T : ℕ) (hm : 1 ≤ m) (hη : 0 < η)
    (hv : v ≤ (ν i)[id] - η + τ) :
    ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T) ≤
      T * (sourceMeasure ν' {ω | cap (sourceData N ω) i < v} +
        sourceMeasure ν' {ω | v ≤ cap (sourceData N ω) k} + ENNReal.ofReal
          (2 * Real.exp (-(2 * η ^ 2 * m)) / (1 - Real.exp (-(2 * η ^ 2))))) := by
  have hν1 : IsMarkovKernel ν := hν.1
  refine (lintegral_onlineCount_le_add_measure hfm hπ hN T k (b := 0)
    (A := {ω | cap (sourceData N ω) i < v} ∪ {ω | v ≤ cap (sourceData N ω) k})
    (B := {ω | ∃ n : ℕ, (m : ℝ) ≤ n ∧ η < |(∑ j ∈ Finset.range n, ω.2 i j) / n - (ν i)[id]|})
    fun ω hω ω' hω' ↦ ?_).trans ?_
  · simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_and, not_lt, not_le]
      at hω hω'
    exact (onlineCount_eq_zero_of_index (hf _) hm hω.1 hω' hv hω.2 T).le
  · rw [Nat.cast_zero, zero_add]
    gcongr
    exacts [measure_union_le _ _, measure_stack_exists_ge_le hν i hm hη]

end Expectation

/-! ### Error terms and horizons -/

/-- The error term of Hoeffding's inequality, uniform over the numbers of values `≥ m`, is at most
`1/T` when `η² ≥ 1/(2T)` and `2 η² m ≥ 4 log T`. -/
lemma mul_ofReal_exp_div_le_one {T : ℕ} (hT : 2 ≤ T) {η m : ℝ} (h1 : 1 / (T : ℝ) ≤ 2 * η ^ 2)
    (h2 : 4 * Real.log T ≤ 2 * η ^ 2 * m) :
    (T : ℝ≥0∞) * ENNReal.ofReal
      (2 * Real.exp (-(2 * η ^ 2 * m)) / (1 - Real.exp (-(2 * η ^ 2)))) ≤ 1 := by
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  set x := 2 * η ^ 2
  have hx : 0 < x := (by positivity : (0 : ℝ) < 1 / T).trans_le h1
  have hTx : 1 ≤ T * x := by rwa [div_le_iff₀' hT0] at h1
  -- `1 - e^{-x} ≥ x / (1 + x) ≥ 1 / (T + 1)`
  have hd : 1 / ((T : ℝ) + 1) ≤ 1 - Real.exp (-x) := by
    have h3 : Real.exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp x])
    refine le_trans ?_ (sub_le_sub_left h3 1)
    rw [one_sub_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have he : Real.exp (-(x * m)) ≤ 1 / (T : ℝ) ^ 4 := by
    rw [one_div, ← Real.exp_log (pow_pos hT0 4), ← Real.exp_neg, Real.log_pow]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hT0.le, ENNReal.ofReal_le_one]
  calc (T : ℝ) * (2 * Real.exp (-(x * m)) / (1 - Real.exp (-x)))
      ≤ T * (2 * (1 / (T : ℝ) ^ 4) / (1 / ((T : ℝ) + 1))) := by gcongr
    _ = 2 * (T + 1) / (T : ℝ) ^ 3 := by field_simp
    _ ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith [mul_pos hT0 hT0])

/-- For a fixed error `η` and the exploration length `⌈(log T)²⌉ + 1`, the error term of Hoeffding's
inequality is at most `1/T` for large `T`. -/
lemma eventually_mul_ofReal_exp_div_le_one {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℕ in Filter.atTop, (T : ℝ≥0∞) * ENNReal.ofReal
      (2 * Real.exp (-(2 * η ^ 2 * ((⌈Real.log T ^ 2⌉₊ + 1 : ℕ) : ℝ))) /
        (1 - Real.exp (-(2 * η ^ 2)))) ≤ 1 := by
  have hη2 : 0 < η ^ 2 := by positivity
  have hTr : Filter.Tendsto (fun T : ℕ ↦ (T : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hTr
  filter_upwards [Filter.eventually_ge_atTop 2, hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (2 / η ^ 2), hTr.eventually_ge_atTop (1 / (2 * η ^ 2))]
    with T hT hl1 hlη hT2
  simp only [Function.comp_apply] at hl1 hlη
  refine mul_ofReal_exp_div_le_one hT ?_ ?_
  · rw [div_le_iff₀ (by positivity)] at hT2 ⊢
    linarith
  · have h1 := Nat.le_ceil (Real.log T ^ 2)
    rw [div_le_iff₀ hη2] at hlη
    push_cast
    calc 4 * Real.log T ≤ 2 * (Real.log T * η ^ 2) * Real.log T := by nlinarith
      _ = 2 * η ^ 2 * Real.log T ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

/-- The bound of `lintegral_onlineCount_le_of_mean` for the exploration length `⌈(log T)²⌉ + 1` and
error probabilities at most `1/T`. -/
lemma add_mul_add_le_ofReal_log_sq {T : ℕ} {p q : ℝ≥0∞} (hp : T * p ≤ 1) (hq : T * q ≤ 1) :
    ((⌈Real.log T ^ 2⌉₊ + 1 : ℕ) : ℝ≥0∞) + T * (p + 2 * q) ≤
      ENNReal.ofReal (Real.log T ^ 2 + 5) := by
  rw [mul_add, mul_left_comm]
  calc _ ≤ ((⌈Real.log T ^ 2⌉₊ + 1 : ℕ) : ℝ≥0∞) + (1 + 2 * 1) := by gcongr
    _ = ENNReal.ofReal (⌈Real.log T ^ 2⌉₊ + 4) := by
        rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast]
        push_cast
        rw [add_assoc]
        norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        linarith [Nat.ceil_lt_add_one (sq_nonneg (Real.log T))])

/-- `(log T)² + C` is negligible with respect to every power of `T`. -/
lemma tendsto_log_sq_add_div_rpow (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun T : ℕ ↦ (Real.log T ^ 2 + C) / (T : ℝ) ^ c) Filter.atTop (nhds 0) := by
  have h1 := ((isLittleO_log_rpow_rpow_atTop 2 hc).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := h1.add (h2.const_div_atTop C)
  rw [add_zero] at h
  refine h.congr fun T ↦ ?_
  simp [add_div]

section Horizons

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {Q : (T : ℕ) → Measure (Source α × (Fin T → α × ℝ))} [∀ T, IsProbabilityMeasure (Q T)] {k : α}

/-- Expected numbers of pulls at most `(log T)² + C` for large `T` are `o(T^c)` for every
`c > 0`. -/
lemma tendsto_integral_onlineCount_div_rpow {C : ℝ}
    (h : ∀ᶠ T : ℕ in Filter.atTop, ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(Q T) ≤
      ENNReal.ofReal (Real.log T ^ 2 + C)) (hC : 0 ≤ C) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun T : ℕ ↦ (∫ x, (onlineCount k x.2 : ℝ) ∂(Q T)) / (T : ℝ) ^ c)
      Filter.atTop (nhds 0) := by
  refine squeeze_zero' (.of_forall fun T ↦ div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (by positivity)) ?_ (tendsto_log_sq_add_div_rpow C hc)
  filter_upwards [h] with T hT
  rw [P008.lintegral_onlineCount_eq_ofReal,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (sq_nonneg _) hC)] at hT
  gcongr

omit [MeasurableSingletonClass α] in
/-- Expected numbers of pulls that are at most `C` for large `T` are bounded. -/
lemma iSup_lintegral_onlineCount_lt_top {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ᶠ T : ℕ in Filter.atTop, ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(Q T) ≤ C) :
    ⨆ T : ℕ, ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(Q T) < ∞ := by
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 h
  refine (iSup_le fun T ↦ ?_ : _ ≤ max C T₀).trans_lt (max_lt hC.lt_top (ENNReal.natCast_lt_top _))
  rcases le_total T₀ T with hT | hT
  · exact (hT₀ T hT).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    calc _ ≤ ∫⁻ _, (T₀ : ℝ≥0∞) ∂(Q T) := lintegral_mono fun x ↦ by
          exact_mod_cast (P002.onlineCount_le k x.2).trans hT
      _ = T₀ := by simp

end Horizons

end Incognita.P016
