/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP
public import Incognita.BatchedBandits.HY.Events

/-! # P012, `lem:hoeffding-stack`: Hoeffding's inequality at a random count

`empMean_deviation`: for every learner on an instance of `Θ_B`,
`P_θ(N_b(t) ≥ n_0, |m̂_b(t) - m_b(θ)| ≥ w) ≤ (2 + 1/w²) e^{-2 w² n_0}` [INC-P012, Lemma
`lem:hoeffding-stack`]: Hoeffding's inequality uniformly in the number of samples
(`Incognita.measure_exists_ge_abs_div_sub_gt_le`) on LML's reward stack `rewardByCount` of the arm,
at every `w' < w`, then `w' → w`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Filter Incognita.BatchedBandits

open scoped ENNReal Topology

namespace Incognita.P012

/-- [INC-P012, Lemma `lem:hoeffding-stack`] Let `θ ∈ Θ_B`, let a learner interact with `θ`, and let
`b` be an arm, `t ≥ 1`, `n_0 > 0` and `w > 0`. Then
`P_θ(N_b(t) ≥ n_0, |m̂_b(t) - m_b(θ)| ≥ w) ≤ (2 + 1/w²) e^{-2 w² n_0}`.
The hypotheses `t ≥ 1` and `[Nontrivial α]` are not used (frozen type). -/
@[nolint unusedArguments]
theorem empMean_deviation {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (alg : Learning.Algorithm Unit α ℝ) (θ : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Incognita.BatchedBandits.bernoulliClass α)
    (b : α) {t : ℕ} (_ht : 1 ≤ t) {n₀ w : ℝ} (hn₀ : 0 < n₀) (hw : 0 < w) :
    (Learning.trajMeasure alg (Learning.Environment.bandit θ)).real
        {τ | n₀ ≤ (Learning.pullCount Learning.IT.action b t τ : ℝ) ∧
          w ≤ |Learning.empMean Learning.IT.action Learning.IT.feedback b t τ -
            Incognita.BatchedBandits.meanVec θ b|} ≤
      (2 + 1 / w ^ 2) * Real.exp (-2 * w ^ 2 * n₀) := by
  set P := trajMeasure alg (Environment.bandit θ)
  set E := {τ | n₀ ≤ (pullCount IT.action b t τ : ℝ) ∧
    w ≤ |empMean IT.action IT.feedback b t τ - meanVec θ b|}
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit θ)
  have hlaw := fun i ↦ hasLaw_rewardByCount_add_one hseq b i
  have hIcc : ∀ᵐ y ∂(θ b), y ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨p, -, -, rfl⟩ := hθ
    exact LMLExplore.Bandits.ae_mem_Icc_bernoulliBandit p b
  -- the bound at every `v < w`, on the reward stack of `b`
  have key (v : ℝ) (hv : 0 < v) (hvw : v < w) :
      P.real E ≤ 2 * Real.exp (-(2 * v ^ 2 * n₀)) / (1 - Real.exp (-(2 * v ^ 2))) := by
    have h0 : 0 < 1 - Real.exp (-(2 * v ^ 2)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := pow_pos hv 2; linarith))
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [← mul_one (P E), ← measure_univ (μ := streamMeasure θ), ← Measure.prod_prod]
    refine (measure_mono ?_).trans (measure_exists_ge_abs_div_sub_gt_le
      (iIndepFun_rewardByCount_add_one_action hseq b) (fun i ↦ (hlaw i).aemeasurable)
      (fun i ↦ ((hlaw i).ae_iff (p := fun y : ℝ ↦ y ∈ Set.Icc (0 : ℝ) 1)
        (measurable_mem.mpr measurableSet_Icc)).mpr hIcc) (m := meanVec θ b)
      (fun i ↦ by simpa [meanVec] using (hlaw i).integral_eq) hv hn₀)
    rintro ⟨τ, z⟩ ⟨⟨h1, h2⟩, -⟩
    refine ⟨pullCount IT.action b t τ, h1, hvw.trans_le (h2.trans_eq ?_)⟩
    have h := HY.pseudoMean_zero_history_eq (O := IT.obs) (A := IT.action) (R := IT.feedback) t b
      (τ, z)
    rw [← h, HY.pseudoMean, HY.sum_ind_mul_feedback_history le_rfl, HY.count_history le_rfl,
      add_zero, empMean, sumRewards]
  -- `v → w`
  have h0 : 0 < 1 - Real.exp (-(2 * w ^ 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := pow_pos hw 2; linarith))
  have hlim : Tendsto (fun v : ℝ ↦ 2 * Real.exp (-(2 * v ^ 2 * n₀)) / (1 - Real.exp (-(2 * v ^ 2))))
      (𝓝[<] w) (𝓝 (2 * Real.exp (-(2 * w ^ 2 * n₀)) / (1 - Real.exp (-(2 * w ^ 2))))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) h0.ne'
  refine (ge_of_tendsto hlim ?_).trans ?_
  · filter_upwards [Ioo_mem_nhdsLT hw] with v hv using key v hv.1 hv.2
  -- `1 / (1 - e^{-y}) ≤ 1 + 1 / y`, `y = 2 w²`
  have hy : 0 < 2 * w ^ 2 := by positivity
  have h1 : Real.exp (-(2 * w ^ 2)) * (1 + 2 * w ^ 2) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one, add_comm]
    exact Real.add_one_le_exp _
  rw [show -2 * w ^ 2 * n₀ = -(2 * w ^ 2 * n₀) by ring, div_le_iff₀ h0]
  have h2 : 2 ≤ (2 + 1 / w ^ 2) * (1 - Real.exp (-(2 * w ^ 2))) := by
    rw [show (2 + 1 / w ^ 2) = (1 + 2 * w ^ 2) / w ^ 2 by field_simp; ring, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    linarith
  nlinarith [Real.exp_pos (-(2 * w ^ 2 * n₀))]

end Incognita.P012
