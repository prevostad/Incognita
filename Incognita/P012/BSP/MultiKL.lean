/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP
public import LMLExplore.SequentialLearning.RateFunctionDeviation

/-! # P012, `lem:multi-kl`: multi-arm concentration of the Bernoulli divergences

`multi_arm_klBer_tail`: for every learner on an instance of `Θ_B`,
`P_θ(∑_b N_b(t) kl(m̂_b(t), m_b) ≥ δ) ≤ (4K/c)^K (log t / log(1+c) + 2)^K e^{-(1-c)/(1+c) δ}`
[INC-P012, Lemma `lem:multi-kl`].

The levels of the terms are discretised and the counts peeled as in the paper. The paper's product
of one-arm tilts along the run is replaced by LMLExplore's independent reward sequences of the arms
(`measure_exists_pullCount_sumRewards_pi_le`): there, one arm is LMLExplore's two-sided bound on a
slice of counts, and the probability of a vector of levels is a product over the arms. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset LMLExplore Incognita.BatchedBandits

open scoped ENNReal

namespace Incognita.P012

/-- One arm, peeled over the slices `(1 + c)^k ≤ n < (1 + c)^(k + 1)` of the counts `n ≤ t`: in the
reward stream model, `P(∃ n ≤ t, z ≤ n I_b(μ̂_n)) ≤ 2 (log t / log(1 + c) + 1) e^{-z / (1 + c)}`,
with `I_b` the rate function of the arm [INC-P012, proof of Lemma `lem:multi-kl`, Steps 1 and 2]. -/
lemma streamMeasure_exists_le_mul_rateFunction_le {α : Type*} [Countable α] [MeasurableSpace α]
    {θ : Kernel α ℝ} [IsMarkovKernel θ] {b : α} (hb : Integrable id (θ b)) {t : ℕ} (ht : 1 ≤ t)
    {c z : ℝ} (hc : 0 < c) (hz : 0 ≤ z) :
    streamMeasure θ {x | ∃ n ≤ t, ENNReal.ofReal z ≤
        n * rateFunction id (θ b) ((∑ i ∈ range n, x i b) / n)} ≤
      ENNReal.ofReal (2 * (Real.log t / Real.log (1 + c) + 1) * Real.exp (-(z / (1 + c)))) := by
  have hl : 0 < Real.log (1 + c) := Real.log_pos (by linarith)
  have hL : 0 ≤ Real.log t / Real.log (1 + c) :=
    div_nonneg (Real.log_nonneg (mod_cast ht)) hl.le
  rcases hz.eq_or_lt with rfl | hz
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    simp only [zero_div, neg_zero, Real.exp_zero]
    linarith
  set J := ⌊Real.log t / Real.log (1 + c)⌋₊ + 1
  have hJ : (J : ℝ) ≤ Real.log t / Real.log (1 + c) + 1 := by
    have := Nat.floor_le hL
    push_cast [J]
    linarith
  calc _ ≤ streamMeasure θ (⋃ k ∈ range J, {x | ∃ n : ℕ, (1 + c) ^ k ≤ n ∧
          (n : ℝ) < (1 + c) ^ k * (1 + c) ∧
          ENNReal.ofReal z ≤ n * rateFunction id (θ b) ((∑ i ∈ range n, x i b) / n)}) := by
        refine measure_mono ?_
        rintro x ⟨n, hn, h⟩
        have hn0 : n ≠ 0 := by
          rintro rfl
          simp [hz.not_ge] at h
        have hn1 : (1 : ℝ) ≤ n := mod_cast Nat.one_le_iff_ne_zero.2 hn0
        obtain ⟨k, h1, h2⟩ := exists_nat_pow_near hn1 (show 1 < 1 + c by linarith)
        refine Set.mem_biUnion (x := k) (Finset.mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le
          (Nat.le_floor ?_)))) ⟨n, h1, by rwa [← pow_succ], h⟩
        rw [le_div_iff₀ hl, ← Real.log_pow]
        exact Real.log_le_log (by positivity) (h1.trans (mod_cast hn))
    _ ≤ ∑ _k ∈ range J, ENNReal.ofReal (2 * Real.exp (-(z / (1 + c)))) := by
        refine (measure_biUnion_finset_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
        have h_indep := iIndepFun_eval_streamMeasure'' θ b
        refine (h_indep.measure_exists_le_and_lt_and_le_mul_rateFunction_le (fun i ↦ by fun_prop)
          (fun i ↦ (identDistrib_eval_eval_id_streamMeasure θ i b).mgfDominatedOn) hb
          (by positivity) hz).trans_eq ?_
        congr 3
        field_simp
    _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [Real.exp_pos (-(z / (1 + c)))]

/-- The discretisation of the levels [INC-P012, proof of Lemma `lem:multi-kl`, Step 1]: if
`δ ≤ ∑_b z_b`, there are levels `k_b ≤ M` with `k_b ζ ≤ z_b` and `∑_b k_b ζ ≥ δ - K ζ`, as soon as
`M ζ ≥ δ`. -/
lemma exists_levels {α : Type*} [Fintype α] {z : α → ℝ≥0∞} {δ ζ : ℝ} (hζ : 0 < ζ) {M : ℕ}
    (hM : δ ≤ M * ζ) (h : ENNReal.ofReal δ ≤ ∑ b, z b) :
    ∃ k : α → Fin (M + 1), δ - Fintype.card α * ζ ≤ ∑ b, (k b : ℝ) * ζ ∧
      ∀ b, ENNReal.ofReal ((k b : ℝ) * ζ) ≤ z b := by
  classical
  let k (b : α) : ℕ := Nat.findGreatest (fun j ↦ ENNReal.ofReal ((j : ℝ) * ζ) ≤ z b) M
  have hk (b : α) : ENNReal.ofReal ((k b : ℝ) * ζ) ≤ z b :=
    Nat.findGreatest_spec (P := fun j ↦ ENNReal.ofReal ((j : ℝ) * ζ) ≤ z b) M.zero_le (by simp)
  refine ⟨fun b ↦ ⟨k b, Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩, ?_, hk⟩
  by_cases hex : ∃ b, k b = M
  · obtain ⟨b, hb⟩ := hex
    have h1 := single_le_sum (f := fun b ↦ (k b : ℝ) * ζ) (fun _ _ ↦ by positivity) (mem_univ b)
    simp only [hb] at h1
    have : 0 ≤ Fintype.card α * ζ := by positivity
    exact (by linarith : δ - Fintype.card α * ζ ≤ M * ζ).trans h1
  · have h1 (b : α) : z b ≤ ENNReal.ofReal ((k b + 1 : ℝ) * ζ) := by
      have hlt := lt_of_le_of_ne (Nat.findGreatest_le M) (not_exists.1 hex b)
      have := Nat.findGreatest_is_greatest (Nat.lt_succ_self (k b)) hlt
      push_cast at this
      exact (not_le.1 this).le
    have h2 := h.trans (sum_le_sum fun b _ ↦ h1 b)
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
      ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun _ _ ↦ by positivity)] at h2
    simp only [add_mul, one_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h2
    exact sub_le_iff_le_add.2 h2

/-- [INC-P012, Lemma `lem:multi-kl`] Let `θ ∈ Θ_B` with means `m_b`, let any learner interact with
`θ`, and let `t ≥ 2`, `δ > 0` and `c ∈ (0, 1)`. Then `P_θ(∑_b N_b(t) kl(m̂_b(t), m_b) ≥ δ)` is at
most `(4K/c)^K (log t / log(1 + c) + 2)^K exp(-(1 - c)/(1 + c) δ)`. -/
theorem multi_arm_klBer_tail {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (alg : Learning.Algorithm Unit α ℝ) (θ : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Incognita.BatchedBandits.bernoulliClass α)
    {t : ℕ} (ht : 2 ≤ t) {δ c : ℝ} (hδ : 0 < δ) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    (Learning.trajMeasure alg (Learning.Environment.bandit θ)).real
        {τ | ENNReal.ofReal δ ≤ ∑ b, (Learning.pullCount Learning.IT.action b t τ : ENNReal) *
          LMLExplore.klBer (Learning.empMean Learning.IT.action Learning.IT.feedback b t τ)
            (Incognita.BatchedBandits.meanVec θ b)} ≤
      (4 * Fintype.card α / c) ^ Fintype.card α *
        (Real.log t / Real.log (1 + c) + 2) ^ Fintype.card α *
        Real.exp (-((1 - c) / (1 + c) * δ)) := by
  obtain ⟨hc0, hc1⟩ := hc
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit θ)
  have hint (b : α) : Integrable id (θ b) := by
    obtain ⟨p, -, -, rfl⟩ := hθ
    exact LMLExplore.Bandits.integrable_id_bernoulliBandit p b
  have hkl (b : α) (x : ℝ) : klBer x (meanVec θ b) ≤ rateFunction id (θ b) x := by
    obtain ⟨p, -, -, rfl⟩ := hθ
    rw [meanVec, LMLExplore.Bandits.integral_id_bernoulliBandit,
      LMLExplore.Bandits.bernoulliBandit_apply]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [rateFunction_id_bernoulliMeasure _ hx]
    · rw [rateFunction_id_bernoulliMeasure_of_notMem _ hx]
      exact le_top
  set K := Fintype.card α
  have hK : (2 : ℝ) ≤ K := mod_cast Fintype.one_lt_card (α := α)
  set L := Real.log t / Real.log (1 + c)
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t)))
    (Real.log_nonneg (by linarith))
  set ζ := c * δ / K with hζ_def
  have hζ : 0 < ζ := by positivity
  set M := ⌈K / c⌉₊
  have hM : δ ≤ M * ζ := by
    calc δ = K / c * ζ := by rw [hζ_def]; field_simp
      _ ≤ M * ζ := by gcongr; exact Nat.le_ceil _
  have hM' : (M + 1 : ℝ) ≤ 2 * K / c := by
    have h1 : (M : ℝ) < K / c + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 ≤ K / c := by rw [le_div_iff₀ hc0]; nlinarith
    rw [mul_div_assoc]
    linarith
  -- the deviation of one arm at the level `z`, on its own reward sequence
  let B (b : α) (z : ℝ) : Set (ℕ → ℝ) := {f | ∃ n ≤ t, ENNReal.ofReal z ≤
    n * rateFunction id (θ b) ((∑ i ∈ range n, f i) / n)}
  have hBm (b : α) (z : ℝ) : MeasurableSet (B b z) := by
    have : B b z = ⋃ n ∈ Set.Iic t, {f | ENNReal.ofReal z ≤
        n * rateFunction id (θ b) ((∑ i ∈ range n, f i) / n)} := by ext; simp [B]
    rw [this]
    exact .biUnion (Set.to_countable _) fun n _ ↦ measurableSet_le measurable_const
      (((lowerSemicontinuous_rateFunction _ _).measurable.comp (by fun_prop)).const_mul _)
  -- the probability of a vector of levels is a product over the arms
  have hcell (k : α → Fin (M + 1)) (hk : δ - K * ζ ≤ ∑ b, (k b : ℝ) * ζ) :
      streamMeasure θ (⋂ b, (fun x i ↦ x i b) ⁻¹' B b (k b * ζ)) ≤
        ENNReal.ofReal ((2 * (L + 2)) ^ K * Real.exp (-((1 - c) / (1 + c) * δ))) := by
    rw [(iIndepFun_arm_streamMeasure θ).meas_iInter fun b ↦ ⟨_, hBm b _, rfl⟩]
    refine (prod_le_prod fun b _ ↦ streamMeasure_exists_le_mul_rateFunction_le (hint b)
      (by omega) hc0 (z := k b * ζ) (by positivity)).trans ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity, prod_mul_distrib, prod_const,
      card_univ, ← Real.exp_sum, sum_neg_distrib, ← sum_div]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 - c) * δ ≤ ∑ b, (k b : ℝ) * ζ := by
      refine le_trans (le_of_eq ?_) hk
      rw [hζ_def]
      field_simp
    rw [div_mul_eq_mul_div]
    gcongr
    norm_num
  -- the union over the levels
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc _ ≤ streamMeasure θ {x | ∃ s : α → ℕ, (∀ b, s b ≤ t) ∧ ENNReal.ofReal δ ≤
          ∑ b, s b * rateFunction id (θ b) ((∑ i ∈ range (s b), x i b) / s b)} := by
        refine (measure_mono fun τ hτ ↦ ?_).trans (measure_exists_pullCount_sumRewards_pi_le hseq
          fun s y ↦ (∀ b, s b ≤ t) ∧
            ENNReal.ofReal δ ≤ ∑ b, s b * rateFunction id (θ b) (y b / s b))
        refine ⟨t, fun b ↦ pullCount_le b t τ, le_trans hτ (sum_le_sum fun b _ ↦ ?_)⟩
        gcongr
        exact hkl b _
    _ ≤ streamMeasure θ (⋃ k ∈ univ.filter fun k : α → Fin (M + 1) ↦
          δ - K * ζ ≤ ∑ b, (k b : ℝ) * ζ, ⋂ b, (fun x i ↦ x i b) ⁻¹' B b (k b * ζ)) := by
        refine measure_mono ?_
        rintro x ⟨s, hs, h⟩
        obtain ⟨k, hk, hkz⟩ := exists_levels hζ hM h
        exact Set.mem_biUnion (x := k) (by simpa using hk)
          (Set.mem_iInter.2 fun b ↦ ⟨s b, hs b, hkz b⟩)
    _ ≤ ∑ _k : α → Fin (M + 1),
          ENNReal.ofReal ((2 * (L + 2)) ^ K * Real.exp (-((1 - c) / (1 + c) * δ))) :=
        (measure_biUnion_finset_le _ _).trans ((sum_le_sum fun k hk ↦
          hcell k (mem_filter.1 hk).2).trans (sum_le_sum_of_subset (filter_subset _ _)))
    _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        push_cast
        rw [← mul_assoc, ← mul_pow, ← mul_pow]
        gcongr ?_ ^ _ * _
        calc (M + 1 : ℝ) * (2 * (L + 2)) ≤ 2 * K / c * (2 * (L + 2)) := by gcongr
          _ = _ := by ring

end Incognita.P012
