/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P019.FutureEnds
public import Incognita.P019.SampleVariance
public import LMLExplore.Analysis.PSeries

/-! # P019, `cor:families`(c) and `cor:ends`(ii): the Gaussian laws with unknown variances

The bound of [CHK18, Theorem 5] at the first order, for every learner that follows the index
`chkIndex`, whatever the rule on the ties.

* `exists_measureReal_variance_ge_le`: the upper deviations of the empirical variance.
* `chkIndex_history`: the index as a function of the observations of the arm.
* `exists_sum_measureReal_chkIndex_le_le`: the index of an arm is below `m - ε` in a bounded
  expected number of rounds. After `s` pulls the probability at the round `t` is at most
  `e^{-s ε² / (2v)} t^{-(s-1)/(s-2)}` (`measureReal_student_le`), and the exponent of `t` is smaller
  than `-1`.
* `exists_sum_measureReal_lt_chkIndex_le`: an arm of mean `m` is pulled with an index larger than
  `m + ε + r` at most `2 log n / log (1 + r² / (v + ε)) + O(1)` times.
* `chkIndex_eventually_le`: the asymptotic bound.
* `families_gaussian`, `ends_gaussian`: the frozen statements. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

/-! ### The empirical variance -/

/-- The empirical variance of a sample of `𝒩(m, v)` of size `n ≥ 1` is at least `v + δ` with
probability at most `2 e^{-b n}`, for some `b > 0`: it is at most the mean of the `(y_i - m)²`,
which have exponential moments. -/
lemma exists_measureReal_variance_ge_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 1 ≤ n → (Measure.pi fun _ : Fin n ↦ gaussianReal m v).real
      {y | v + δ ≤ (∑ i, (y i - (∑ j, y j) / n) ^ 2) / n} ≤ 2 * Real.exp (-(b * n)) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hf : Measurable fun y : ℝ ↦ (y - m) ^ 2 := by fun_prop
  set P := (gaussianReal m v).map fun y ↦ (y - m) ^ 2 with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hmean : P[id] = (v : ℝ) := by
    rw [hP, integral_map hf.aemeasurable (by fun_prop)]
    simp
  have h0 : 0 ∈ interior (integrableExpSet id P) := by
    refine mem_interior.2 ⟨Set.Iio (1 / (2 * v)), fun t ht ↦ ?_, isOpen_Iio, by
      simpa using hv0⟩
    have hl : 2 * v * t < 1 := by
      have := (lt_div_iff₀ (by positivity)).1 (Set.mem_Iio.1 ht)
      linarith
    exact (integrable_map_measure (by fun_prop) hf.aemeasurable).2
      ((LMLExplore.integrable_exp_mul_sub_sq_gaussianReal_iff m v t).2 hl)
  obtain ⟨b, hb, h⟩ := exists_measureReal_abs_mean_sub_ge_le h0 hδ
  refine ⟨b, hb, fun n hn ↦ le_trans ?_ (h n hn)⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi : (Measure.pi fun _ : Fin n ↦ P) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal m v).map fun y i ↦ (y i - m) ^ 2 :=
    (Measure.pi_map_pi (f := fun (_ : Fin n) (y : ℝ) ↦ (y - m) ^ 2)
      fun _ ↦ hf.aemeasurable).symm
  rw [hpi, map_measureReal_apply (by fun_prop) (measurableSet_le measurable_const (by fun_prop)),
    hmean]
  refine measureReal_mono fun y hy ↦ ?_
  have h1 : (∑ i, (y i - (∑ j, y j) / n) ^ 2) / n ≤ (∑ i, (y i - m) ^ 2) / n := by
    refine div_le_div_of_nonneg_right ?_ hn0.le
    simpa using Finset.sum_sq_sub_mean_le Finset.univ y m
  have hy' : v + δ ≤ (∑ i, (y i - (∑ j, y j) / n) ^ 2) / n := hy
  exact (by linarith : δ ≤ (∑ i, (y i - m) ^ 2) / n - v).trans (le_abs_self _)

/-! ### The index along a run -/

section Run

variable {α : Type*} [DecidableEq α] {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α}
  {R : ℕ → Ω → ℝ}

/-- The index of [CHK18] of the arm `a` at the round `t` of a run, as a function of the observations
of `a` before `t`. -/
lemma chkIndex_history (a : α) (t : ℕ) (ω : Ω) :
    chkIndex t (history O A R t ω) a = if pullCount A a t ω < 3 then ⊤ else
      (((∑ i, LMLExplore.armObs A R a t ω i) / pullCount A a t ω +
        √((∑ i, (LMLExplore.armObs A R a t ω i -
          (∑ j, LMLExplore.armObs A R a t ω j) / pullCount A a t ω) ^ 2) / pullCount A a t ω) *
        √((t : ℝ) ^ (2 / ((pullCount A a t ω : ℝ) - 2)) - 1) : ℝ) : EReal) := by
  have hN := pullCount_eq_pullCount' (O := O) (A := A) (R' := R) (a := a) (n := t) (ω := ω)
  rw [chkIndex, ← hN]
  split_ifs with h
  · rfl
  have hm : empMean' t (history O A R t ω) a =
      (∑ i, LMLExplore.armObs A R a t ω i) / pullCount A a t ω := by
    rw [LMLExplore.sum_armObs, ← empMean_eq_empMean']
    rfl
  rw [variance_empiricalLaw_hist (by omega), ← hN, hm]
  set c := (∑ i, LMLExplore.armObs A R a t ω i) / (pullCount A a t ω : ℝ)
  have hsq := LMLExplore.sum_armObs (A := A) (fun n ω ↦ (R n ω - c) ^ 2) a t ω
  have hsum : (∑ s, if (history O A R t ω s).action = a then
      ((history O A R t ω s).feedback - c) ^ 2 else 0) =
        ∑ i, (LMLExplore.armObs A R a t ω i - c) ^ 2 := by
    refine Eq.trans ?_ (hsq.symm.trans ?_)
    · rw [sumRewards]
      exact Fin.sum_univ_eq_sum_range (fun s ↦ if A s ω = a then (R s ω - c) ^ 2 else 0) t
    · simp only [LMLExplore.armObs_def]
  rw [hsum]

end Run

section Policy

variable {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {alg : Algorithm Unit α ℝ} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
  {ν : Kernel α ℝ} [IsMarkovKernel ν]

/-- The underestimation for one round `t ≥ 1` and one number `s ≥ 3` of pulls: the factor
`(1 + x²)^{-(s-1)/2}` of `measureReal_student_le` is `t^{-(1 + 1/(s-2))}` for the width
`x = √(t^{2/(s-2)} - 1)`. -/
lemma measureReal_chk_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) {s t : ℕ}
    (hs : 3 ≤ s) (ht : 1 ≤ t) :
    (Measure.pi fun _ : Fin s ↦ gaussianReal m v).real
      {y | (∑ i, y i) / s + √((∑ i, (y i - (∑ j, y j) / s) ^ 2) / s) *
        √((t : ℝ) ^ (2 / ((s : ℝ) - 2)) - 1) ≤ m - ε} ≤
      Real.exp (-(ε ^ 2 / (2 * v) * s)) * (1 / (t : ℝ) ^ (1 + 1 / ((s : ℝ) - 2))) := by
  have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hT : 1 ≤ (t : ℝ) ^ (2 / ((s : ℝ) - 2)) :=
    Real.one_le_rpow ht1 (div_nonneg zero_le_two (by linarith))
  refine le_trans (measureReal_mono fun y hy ↦ ?_) ((measureReal_student_le m hv
    (by omega : s ≠ 0) hε (Real.sqrt_nonneg ((t : ℝ) ^ (2 / ((s : ℝ) - 2)) - 1))).trans_eq ?_)
  · have hy' : _ ≤ m - ε := hy
    rw [Set.mem_ofPred_eq, mul_comm]
    linarith
  · congr 1
    rw [one_div ((t : ℝ) ^ _), ← Real.rpow_neg ht0.le, Real.sq_sqrt (by linarith), add_sub_cancel,
      Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, ← Real.rpow_neg ht0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul ht0.le, Nat.cast_sub (by omega), Nat.cast_one]
    congr 1
    have : (s : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring

/-- **The underestimation of an arm by the index of [CHK18]**: if the law of `b` is `𝒩(m, v)`, its
index is at most `m - ε` in a bounded expected number of rounds. -/
lemma exists_sum_measureReal_chkIndex_le_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (b : α) {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hb : ν b = gaussianReal m v) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, ∑ t ∈ Finset.range n,
      P.real {ω | chkIndex t (history O A R t ω) b ≤ ((m - ε : ℝ) : EReal)} ≤ C := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  set c := ε ^ 2 / (2 * v) with hc
  have hc0 : 0 < c := by positivity
  let f : ℕ → ℕ → ℝ := fun s t ↦
    if 3 ≤ s then Real.exp (-(c * s)) * (1 / (t : ℝ) ^ (1 + 1 / ((s : ℝ) - 2))) else 0
  have hf0 (s t : ℕ) : 0 ≤ f s t := by
    simp only [f]
    split_ifs <;> positivity
  have hsumm : Summable fun s : ℕ ↦ (s : ℝ) ^ 1 * Real.exp (-c * s) := by
    simpa [mul_comm] using Real.summable_pow_mul_exp_neg_nat_mul 1 hc0
  refine ⟨∑' s : ℕ, (s : ℝ) ^ 1 * Real.exp (-c * s), fun n ↦ ?_⟩
  -- one round
  have hround (t : ℕ) (ht : t ∈ Finset.range n) :
      P.real {ω | chkIndex t (history O A R t ω) b ≤ ((m - ε : ℝ) : EReal)} ≤
        ∑ s ∈ Finset.range n, f s t := by
    let p : (s : ℕ) → (Fin s → ℝ) → Prop := fun s y ↦ 3 ≤ s ∧
      (∑ i, y i) / s + √((∑ i, (y i - (∑ j, y j) / s) ^ 2) / s) *
        √((t : ℝ) ^ (2 / ((s : ℝ) - 2)) - 1) ≤ m - ε
    have hsub : {ω | chkIndex t (history O A R t ω) b ≤ ((m - ε : ℝ) : EReal)} ⊆
        {ω | ∃ t' < t + 1, p (pullCount A b t' ω) (LMLExplore.armObs A R b t' ω)} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, chkIndex_history] at hω
      split_ifs at hω with h3
      · exact absurd (top_le_iff.1 hω) (EReal.coe_ne_top _)
      · exact ⟨t, Nat.lt_succ_self t, not_lt.1 h3, EReal.coe_le_coe_iff.1 hω⟩
    have hstream : P.real {ω | chkIndex t (history O A R t ω) b ≤ ((m - ε : ℝ) : EReal)} ≤
        (streamMeasure ν).real {x | ∃ s < t + 1, p s fun i ↦ x i b} :=
      ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono hsub).trans
        (LMLExplore.measure_exists_lt_pullCount_armObs_le h b (t + 1) p))
    have hunion : {x : ℕ → α → ℝ | ∃ s < t + 1, p s fun i ↦ x i b} =
        ⋃ s ∈ Finset.range (t + 1), {x | p s fun i ↦ x i b} := by
      ext x
      simp
    refine hstream.trans ?_
    rw [hunion]
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun s hs ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2
        (Finset.mem_range.1 ht)) fun s _ _ ↦ hf0 s t))
    simp only [f]
    split_ifs with h3
    · have hlaw := LMLExplore.hasLaw_arm_fin_streamMeasure ν b s
      have hst : s < t + 1 := Finset.mem_range.1 hs
      have hE : MeasurableSet {y : Fin s → ℝ | (∑ i, y i) / s +
          √((∑ i, (y i - (∑ j, y j) / s) ^ 2) / s) *
            √((t : ℝ) ^ (2 / ((s : ℝ) - 2)) - 1) ≤ m - ε} :=
        measurableSet_le (by fun_prop) measurable_const
      refine le_trans (le_of_eq ?_) (measureReal_chk_le m hv hε.le h3 (by omega : 1 ≤ t))
      rw [← hb, ← hlaw.map_eq, map_measureReal_apply (by fun_prop) hE]
      congr 1
      ext x
      simp [p, h3]
    · have : {x : ℕ → α → ℝ | p s fun i ↦ x i b} = ∅ := by
        ext x
        simp [p, h3]
      simp [this]
  -- the sum over the rounds, for a given number of pulls
  have hcount (s : ℕ) : ∑ t ∈ Finset.range n, f s t ≤ (s : ℝ) ^ 1 * Real.exp (-c * s) := by
    simp only [f]
    split_ifs with h3
    · have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast h3
      have hs2 : 0 < (s : ℝ) - 2 := by linarith
      have hser := Real.sum_range_one_div_nat_rpow_le (p := 1 + 1 / ((s : ℝ) - 2))
        (by linarith [one_div_pos.2 hs2]) n
      rw [add_sub_cancel_left, one_div_one_div] at hser
      rw [← Finset.mul_sum, mul_comm, pow_one, neg_mul]
      gcongr
      linarith
    · rw [Finset.sum_const_zero]
      positivity
  calc _ ≤ ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, f s t := Finset.sum_le_sum hround
    _ = ∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n, f s t := Finset.sum_comm
    _ ≤ ∑ s ∈ Finset.range n, (s : ℝ) ^ 1 * Real.exp (-c * s) :=
        Finset.sum_le_sum fun s _ ↦ hcount s
    _ ≤ _ := hsumm.sum_le_tsum _ fun s _ ↦ by positivity

/-- The overestimation for one sample: if the width `w` is at most `√(r² / (v + ε))`, the index
`ȳ + w √(V / s)` is larger than `m + ε + r` only if `ȳ ≥ m + ε` or `V / s ≥ v + ε`. -/
lemma measureReal_lt_chk_le (m : ℝ) (v : ℝ≥0) {ε r w q : ℝ} (hε : 0 < ε) (hr : 0 < r) {s : ℕ}
    (hs : 1 ≤ s) (hw : w ≤ √(r ^ 2 / (v + ε)))
    (hq : (Measure.pi fun _ : Fin s ↦ gaussianReal m v).real
      {y | v + ε ≤ (∑ i, (y i - (∑ j, y j) / s) ^ 2) / s} ≤ q) :
    (Measure.pi fun _ : Fin s ↦ gaussianReal m v).real
      {y | m + ε + r < (∑ i, y i) / s + √((∑ i, (y i - (∑ j, y j) / s) ^ 2) / s) * w} ≤
      Real.exp (-(ε ^ 2 / (2 * v) * s)) + q := by
  have hv0 : (0 : ℝ) ≤ v := v.coe_nonneg
  refine le_trans ?_ (add_le_add (measureReal_pi_gaussian_le m v hs hε.le (Or.inl rfl)) hq)
  refine le_trans (measureReal_mono fun y hy ↦ ?_) (measureReal_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, one_mul, not_or, not_le] at hcon hy
  obtain ⟨h1, h2⟩ := hcon
  have h3 : √((∑ i, (y i - (∑ j, y j) / s) ^ 2) / s) * w ≤ r := by
    calc _ ≤ √(v + ε) * √(r ^ 2 / (v + ε)) :=
          (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2.le) (Real.sqrt_nonneg _))
      _ = r := by
        rw [← Real.sqrt_mul (by positivity), mul_div_cancel₀ _ (by positivity), Real.sqrt_sq hr.le]
  linarith

/-- **The overestimation of an arm by the index of [CHK18]**: if the law of `a` is `𝒩(m, v)`, then
`a` is pulled with an index larger than `m + ε + r` at most
`2 log n / log (1 + r² / (v + ε)) + C` times in expectation before the round `n`. -/
lemma exists_sum_measureReal_lt_chkIndex_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (a : α) {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (ha : ν a = gaussianReal m v) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ C : ℝ, ∀ n : ℕ, ∑ t ∈ Finset.range n,
      P.real {ω | A t ω = a ∧ ((m + ε + r : ℝ) : EReal) < chkIndex t (history O A R t ω) a} ≤
        2 * Real.log n / Real.log (1 + r ^ 2 / (v + ε)) + C := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hρ : 0 < r ^ 2 / (v + ε) := by positivity
  set L := Real.log (1 + r ^ 2 / (v + ε)) with hL
  have hL0 : 0 < L := Real.log_pos (by linarith)
  obtain ⟨b, hb, hvar⟩ := exists_measureReal_variance_ge_le m hv hε
  set c := ε ^ 2 / (2 * v) with hc
  have hc0 : 0 < c := by positivity
  let g : ℕ → ℝ := fun s ↦ Real.exp (-(c * s)) + 2 * Real.exp (-(b * s))
  have hexp {x : ℝ} (hx : 0 < x) : Summable fun s : ℕ ↦ Real.exp (-(x * s)) := by
    simpa [mul_comm] using Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hx)
  have hg : Summable g := (hexp hc0).add ((hexp hb).mul_left 2)
  have hg0 (s : ℕ) : 0 ≤ g s := by positivity
  refine ⟨3 + ∑' s, g s, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using add_nonneg zero_le_three (tsum_nonneg hg0)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  set s₀ := 2 + 2 * Real.log n / L with hs₀
  have hs₀' : 2 ≤ s₀ := le_add_of_nonneg_right (by positivity)
  let p : (s : ℕ) → (Fin s → ℝ) → Prop := fun s y ↦ s < 3 ∨
    m + ε + r < (∑ i, y i) / s + √((∑ i, (y i - (∑ j, y j) / s) ^ 2) / s) *
      √((n : ℝ) ^ (2 / ((s : ℝ) - 2)) - 1)
  have hpm (s : ℕ) : MeasurableSet {y | p s y} := by
    have h1 : MeasurableSet {y : Fin s → ℝ | m + ε + r < (∑ i, y i) / s +
        √((∑ i, (y i - (∑ j, y j) / s) ^ 2) / s) * √((n : ℝ) ^ (2 / ((s : ℝ) - 2)) - 1)} :=
      measurableSet_lt measurable_const (by fun_prop)
    exact (MeasurableSet.const (s < 3)).union h1
  -- one number of pulls
  have hcount (s : ℕ) : (streamMeasure ν).real {x | p s fun i ↦ x i a} ≤
      (if (s : ℝ) ≤ s₀ then 1 else 0) + g s := by
    split_ifs with hs
    · exact measureReal_le_one.trans (le_add_of_nonneg_right (hg0 s))
    push Not at hs
    have hs2 : 0 < (s : ℝ) - 2 := by linarith
    have hs1 : 1 ≤ s := by
      have : (0 : ℝ) < s := by linarith
      exact_mod_cast this
    have hw : (n : ℝ) ^ (2 / ((s : ℝ) - 2)) - 1 ≤ r ^ 2 / (v + ε) := by
      have h1 : 2 / ((s : ℝ) - 2) * Real.log n ≤ L := by
        have h2 : 2 * Real.log n / L < (s : ℝ) - 2 := by linarith
        rw [div_lt_iff₀ hL0] at h2
        rw [div_mul_eq_mul_div, div_le_iff₀ hs2]
        linarith
      have h3 : (n : ℝ) ^ (2 / ((s : ℝ) - 2)) ≤ Real.exp L := by
        rw [Real.rpow_def_of_pos (by linarith), mul_comm]
        exact Real.exp_le_exp.2 h1
      rw [hL, Real.exp_log (by linarith)] at h3
      linarith
    have hlaw := LMLExplore.hasLaw_arm_fin_streamMeasure ν a s
    have h3 : ¬ s < 3 := by
      have : 2 < s := by exact_mod_cast (by linarith : (2 : ℝ) < s)
      omega
    have hE : MeasurableSet {y : Fin s → ℝ | m + ε + r < (∑ i, y i) / s +
        √((∑ i, (y i - (∑ j, y j) / s) ^ 2) / s) * √((n : ℝ) ^ (2 / ((s : ℝ) - 2)) - 1)} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [zero_add]
    refine le_trans (le_of_eq ?_) (measureReal_lt_chk_le m v hε hr hs1 (Real.sqrt_le_sqrt hw)
      (hvar s hs1))
    rw [← ha, ← hlaw.map_eq, map_measureReal_apply
      (f := fun (x : ℕ → α → ℝ) (i : Fin s) ↦ x i a) (by fun_prop) hE]
    congr 1
    ext x
    simp [p, h3]
  -- the numbers of pulls up to `s₀`
  have hcard : ∑ s ∈ Finset.range n, (if (s : ℝ) ≤ s₀ then (1 : ℝ) else 0) ≤ s₀ + 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.range n).filter (fun s : ℕ ↦ (s : ℝ) ≤ s₀) ⊆
        Finset.range (⌊s₀⌋₊ + 1) := fun s hs ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (Finset.mem_filter.1 hs).2))
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    calc _ ≤ ((⌊s₀⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ s₀ + 1 := by
        push_cast
        linarith [Nat.floor_le (by linarith : 0 ≤ s₀)]
  have htrans : ∑ t ∈ Finset.range n,
      P.real {ω | A t ω = a ∧ ((m + ε + r : ℝ) : EReal) < chkIndex t (history O A R t ω) a} ≤
        ∑ s ∈ Finset.range n, (streamMeasure ν).real {x | p s fun i ↦ x i a} := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
      ← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top _ _)
      ((Finset.sum_le_sum fun t ht ↦ measure_mono fun ω hω ↦ ?_).trans
        (LMLExplore.sum_measure_action_eq_and_pullCount_armObs_le h a n
          (p := p) fun s ↦ measurableSet_setOfPred.1 (hpm s)))
    obtain ⟨h1, h2⟩ := hω
    refine ⟨h1, ?_⟩
    rw [chkIndex_history] at h2
    split_ifs at h2 with h3
    · exact Or.inl h3
    · refine Or.inr ((EReal.coe_lt_coe_iff.1 h2).trans_le ?_)
      have h4 : (3 : ℝ) ≤ pullCount A a t ω := by exact_mod_cast not_lt.1 h3
      have h5 : (t : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.1 ht).le
      have h6 : 0 ≤ 2 / ((pullCount A a t ω : ℝ) - 2) := div_nonneg zero_le_two (by linarith)
      gcongr
  calc _ ≤ ∑ s ∈ Finset.range n, ((if (s : ℝ) ≤ s₀ then (1 : ℝ) else 0) + g s) :=
        htrans.trans (Finset.sum_le_sum fun s _ ↦ hcount s)
    _ ≤ (s₀ + 1) + ∑' s, g s := by
        rw [Finset.sum_add_distrib]
        exact add_le_add hcard (hg.sum_le_tsum _ fun s _ ↦ hg0 s)
    _ = _ := by rw [hs₀]; ring

/-- **The policy of [CHK18]** [CHK18, Theorem 5, at the first order]. Let the laws of the arms `a`
and `b` be `𝒩(m_a, v_a)` and `𝒩(m_b, v_b)` with `m_a < m_b` and positive variances. Every learner
that follows the index `chkIndex` pulls `a` at most `c log n` times in expectation, for `n` large,
for every `c > 1 / ((1/2) log (1 + (m_b - m_a)² / v_a))`. -/
lemma chkIndex_eventually_le (halg : IsIndexPolicy alg chkIndex) {a b : α} {ma mb : ℝ}
    {va vb : ℝ≥0} (hva : va ≠ 0) (hvb : vb ≠ 0) (ha : ν a = gaussianReal ma va)
    (hb : ν b = gaussianReal mb vb) (hab : ma < mb) {c : ℝ}
    (hc : (1 / 2 * Real.log (1 + (mb - ma) ^ 2 / va))⁻¹ < c) :
    ∀ᶠ n : ℕ in atTop, ∫ ω, (pullCount IT.action a n ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ c * Real.log n := by
  have hv0 : (0 : ℝ) < va := by exact_mod_cast pos_iff_ne_zero.2 hva
  have hgap : 0 < mb - ma := sub_pos.2 hab
  -- the margin `ε`, by continuity
  have hlogpos : 0 < Real.log (1 + (mb - ma) ^ 2 / va) :=
    Real.log_pos (by linarith [show 0 < (mb - ma) ^ 2 / va by positivity])
  have hcont : ContinuousAt (fun ε : ℝ ↦
      (1 / 2 * Real.log (1 + (mb - ma - 2 * ε) ^ 2 / (va + ε)))⁻¹) 0 := by
    have h1 : ContinuousAt (fun ε : ℝ ↦ 1 + (mb - ma - 2 * ε) ^ 2 / (va + ε)) 0 :=
      continuousAt_const.add (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hv0.ne'))
    refine ((continuousAt_const.mul (h1.log ?_))).inv₀ ?_
    · simp only [mul_zero, sub_zero, add_zero]
      positivity
    · simpa using hlogpos.ne'
  have hev := hcont.eventually_lt_const (u := c) (by simpa using hc)
  obtain ⟨ε, hεc, hε, hε2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (half_pos hgap))).exists
  have hr : 0 < mb - ma - 2 * ε := by linarith
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  obtain ⟨C₁, h₁⟩ := exists_sum_measureReal_chkIndex_le_le h b hvb hb hε
  obtain ⟨C₂, h₂⟩ := exists_sum_measureReal_lt_chkIndex_le h a hva ha hε hr
  have hthr : ma + ε + (mb - ma - 2 * ε) = mb - ε := by ring
  rw [hthr] at h₂
  set L := Real.log (1 + (mb - ma - 2 * ε) ^ 2 / (va + ε)) with hL
  have hεc' : 2 / L < c := by
    have : (1 / 2 * L)⁻¹ = 2 / L := by rw [mul_inv, one_div, inv_inv, div_eq_mul_inv]
    rwa [← this]
  have hlog : Tendsto (fun n : ℕ ↦ (c - 2 / L) * Real.log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (sub_pos.2 hεc')
  filter_upwards [hlog.eventually_ge_atTop (C₁ + C₂)] with n hn
  refine (integral_pullCount_le_of_isIndexPolicy halg measurable_chkIndex _ a b
    ((mb - ε : ℝ) : EReal) n).trans ((add_le_add (h₁ n) (h₂ n)).trans ?_)
  have h3 : 2 * Real.log n / L = 2 / L * Real.log n := by ring
  rw [h3]
  linarith

end Policy

/-! ### The frozen statements -/

/-- The policy of [CHK18], with any rule on the ties, is an optimal box on the Gaussian laws. -/
lemma isOptimalBox_chkIndex {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsIndexPolicy box chkIndex) :
    IsOptimalBox gaussianLaws box := by
  refine isOptimalBox_of_eventually_le fun P hP Q hQ _ _ hPQ ↦ ?_
  obtain ⟨m, v, hv, rfl⟩ := hP
  obtain ⟨u, w, hw, rfl⟩ := hQ
  have hmean (x : ℝ) (v : ℝ≥0) : (gaussianReal x v)[id] = x := integral_id_gaussianReal
  rw [hmean, hmean] at hPQ
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hgap : 0 < u - m := sub_pos.2 hPQ
  refine ⟨1 / 2 * Real.log (1 + (u - m) ^ 2 / v), mul_pos one_half_pos (Real.log_pos ?_), ?_,
    fun c hc ↦ ⟨?_, ?_⟩⟩
  · linarith [show 0 < (u - m) ^ 2 / v by positivity]
  · rw [hmean]
    exact (regular_gaussian hv hPQ).2
  · exact chkIndex_eventually_le (ν := pairBandit (gaussianReal m v) (gaussianReal u w)) hbox
      (a := 0) (b := 1) hv.ne' hw.ne' rfl rfl hPQ hc
  · exact chkIndex_eventually_le (ν := pairBandit (gaussianReal u w) (gaussianReal m v)) hbox
      (a := 1) (b := 0) hv.ne' hw.ne' rfl rfl hPQ hc

/-- The pairs `(P, m(Q))` with `m(P) < m(Q)` are regular in the class of the Gaussian laws. -/
lemma isRegularPair_gaussianLaws {P Q : Measure ℝ} (hP : P ∈ gaussianLaws) (hPQ : P[id] < Q[id]) :
    IsRegularPair gaussianLaws P Q[id] := by
  obtain ⟨m, v, hv, rfl⟩ := hP
  exact (regular_gaussian hv (by simpa using hPQ)).1

/-- **Corollary `cor:families`(c)** [INC-P019], with its sentence "In each case": for the Gaussian
laws of positive variance, the pairs `(P, m(Q))` with `m(P) < m(Q)` are regular,
`𝒦_a = (1/2) log(1 + Δ_a² / σ_a²)`, and the policy of [CHK18] is an optimal box. -/
theorem families_gaussian :
    (∀ P ∈ gaussianLaws, ∀ Q ∈ gaussianLaws, P[id] < Q[id] →
      IsRegularPair gaussianLaws P Q[id]) ∧
    (∀ {α : Type*} [Fintype α] [MeasurableSpace α] (ν : Kernel α ℝ),
      ν ∈ productClass (fun _ ↦ gaussianLaws) → ∀ a : α, 0 < gap ν a →
        LMLExplore.Bandits.dInf gaussianLaws (ν a) (⨆ b, (ν b)[id]) =
          ENNReal.ofReal (1 / 2 * Real.log (1 + gap ν a ^ 2 / Var[id; ν a]))) ∧
    (∃ box : Algorithm Unit (Fin 2) ℝ, IsIndexPolicy box chkIndex) ∧
    ∀ box : Algorithm Unit (Fin 2) ℝ, IsIndexPolicy box chkIndex →
      IsOptimalBox gaussianLaws box := by
  refine ⟨fun P hP Q _ hPQ ↦ isRegularPair_gaussianLaws hP hPQ, fun ν hν a ha ↦ ?_,
    families_gaussian_satisfiable.2, fun box hbox ↦ isOptimalBox_chkIndex hbox⟩
  obtain ⟨m, v, hv, hm⟩ := hν a
  have hgap : gap ν a = (⨆ b, (ν b)[id]) - m := by
    rw [gap, hm]
    congr 1
    exact integral_id_gaussianReal
  rw [hgap] at ha ⊢
  rw [hm, (regular_gaussian hv (sub_pos.1 ha)).2, variance_id_gaussianReal]

/-- **Corollary `cor:ends`(ii)** [INC-P019]: `k⋆ = 2` for the Gaussian laws of positive variance. -/
theorem ends_gaussian {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) :
    IsLeast (exactFutureEnds α gaussianLaws) 2 := by
  obtain ⟨⟨Ψ, hΨ⟩, hfr⟩ := guard_gaussian
  obtain ⟨box, hbox⟩ := families_gaussian_satisfiable.2
  exact isLeast_exactFutureEnds_two isLawClass_gaussianLaws hK (isOptimalBox_chkIndex hbox)
    (fun P hP Q _ hPQ ↦ isRegularPair_gaussianLaws hP hPQ) hΨ hfr

end Incognita.P019
