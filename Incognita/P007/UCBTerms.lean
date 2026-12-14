/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P007.UCB
public import LeanMachineLearning.Online.Bandit.RewardByCountMeasure

/-! # P007, `lem:ucb-terms`: the two random terms of the decomposition of `UCB`

Proof of the frozen statement `Incognita.Statements.P007.ucb_terms_le` of [INC-P007, Lemma
`lem:ucb-terms`], with exactly its type, on the enlarged run of Lemma `lem:stack`
(`trajMeasure ⊗ streamMeasure`, rewards by count `Y_{a,j}` from LML's `rewardByCount`):

* `E[A] ≤ 1/4`: the event `E_t` depends on the run only; its probability is at most
  `t / (t + 1)⁴` (`prob_underestimate_le`, Lemma `lem:ucb-basic`(b)), and
  `∑_{t ≥ 1} t / (t + 1)⁴ ≤ 1/4` (`sum_Ico_div_pow_four_le`);
* `E[B] ≤ 2 / Δ²`: Hoeffding's inequality for the i.i.d. rewards by count
  (`prob_le_sum_rewardByCount_sub_le`, from LML's `iIndepFun_rewardByCount_add_one_action` and
  `hasLaw_rewardByCount_add_one`) gives `P(Ȳ_{a,s} - m_a > Δ/2) ≤ e^{-sΔ²/2}`, and
  `∑_{s ≥ u} e^{-sΔ²/2} ≤ 2 / Δ²` (`sum_Ico_exp_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning Bandits Incognita.StochasticBandits

open scoped ENNReal NNReal

namespace Incognita.P007

/-- Hoeffding's inequality for the rewards by count [INC-P007, (`eq:hoeffding`), on the enlarged
run of Lemma `lem:stack`]: for a law `ν_a` on `[0, 1]`, `ε ≥ 0` and `s` samples,
`P(ε ≤ ∑_{j < s} (Y_{a,j+1} - m_a)) ≤ e^{-2ε²/s}`. -/
lemma prob_le_sum_rewardByCount_sub_le {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ}
    [IsMarkovKernel ν] {a : α} (hνa : ν a ∈ BatchedBandits.unitLaws) (s : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ((trajMeasure alg (Environment.bandit ν)).prod (streamMeasure ν))
        {ω | ε ≤ ∑ j ∈ range s, (rewardByCount IT.action IT.feedback a (j + 1) ω - (ν a)[id])} ≤
      ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / s)) := by
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have hsub : HasSubgaussianMGF (fun x ↦ x - (ν a)[id]) (1 / 4) (ν a) :=
    LMLExplore.hasSubgaussianMGF_of_mem_Icc_zero_one aemeasurable_id hνa.2
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    ((iIndepFun_rewardByCount_add_one_action h a).comp (fun _ x ↦ x - (ν a)[id])
      (fun _ ↦ by fun_prop)) (fun j _ ↦ hsub.congr_identDistrib
        (((hasLaw_rewardByCount_add_one h a j).identDistrib HasLaw.id).symm.sub_const _))
    hε).trans_eq ?_)
  congr 1
  push_cast
  ring

/-- [INC-P007, Lemma `lem:ucb-terms`] With the notation of Lemma `lem:ucb-decomp` (`UCB` with any
tie rule, `ν ∈ 𝒫[0, 1]^α`, a suboptimal arm `a` with `Δ = Δ_a`, an optimal arm `a⋆`, `T ≥ 1`,
`u = max {1, ⌈8 log T / Δ²⌉}`, the enlarged run of Lemma `lem:stack`), the terms
`A = ∑_{t=1}^{T-1} 1(E_t)` and `B = ∑_{s ≥ u} 1(Ȳ_{a,s} - m_a > Δ / 2)` satisfy `E[A] ≤ 1 / 4` and
`E[B] ≤ 2 / Δ²`. Neither the tie rule `_halg`, `T ≥ 1` nor `[Nontrivial α]` is used. -/
@[nolint unusedArguments]
theorem ucb_terms_le {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (_halg : Incognita.StochasticBandits.IsHoeffdingUCB alg)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.BatchedBandits.unitLaws)
    {a : α} (ha : 0 < Bandits.gap ν a) {aStar : α} (haStar : Bandits.gap ν aStar = 0)
    {T : ℕ} (_hT : 1 ≤ T) {u : ℕ} (hu : u = max 1 ⌈8 * Real.log T / Bandits.gap ν a ^ 2⌉₊) :
    ∫⁻ ω, ∑ t ∈ Finset.Ico 1 T, Set.indicator
        {ω' | 1 ≤ Learning.pullCount Learning.IT.action aStar t ω'.1 ∧
          Incognita.StochasticBandits.hoeffdingIndex t (Learning.history Learning.IT.obs
              Learning.IT.action Learning.IT.feedback t ω'.1) aStar ≤
            ((⨆ b, ∫ x, id x ∂(ν b) : ℝ) : EReal)} (fun _ ↦ (1 : ENNReal)) ω
        ∂((Learning.trajMeasure alg (Learning.Environment.bandit ν)).prod
          (Bandits.streamMeasure ν)) ≤ ENNReal.ofReal (1 / 4) ∧
      ∫⁻ ω, ∑' i : ℕ, Set.indicator
        {ω' | Bandits.gap ν a / 2 <
          (∑ j ∈ Finset.Icc 1 (u + i),
              Learning.rewardByCount Learning.IT.action Learning.IT.feedback a j ω') /
            ((u + i : ℕ) : ℝ) - ∫ x, id x ∂(ν a)} (fun _ ↦ (1 : ENNReal)) ω
        ∂((Learning.trajMeasure alg (Learning.Environment.bandit ν)).prod
          (Bandits.streamMeasure ν)) ≤ ENNReal.ofReal (2 / Bandits.gap ν a ^ 2) := by
  set P := trajMeasure alg (Environment.bandit ν) with hP
  have hA := (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).measurable_action
  have hR := (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).measurable_feedback
  have hmean : (⨆ b, ∫ x, id x ∂(ν b) : ℝ) = (ν aStar)[id] := sub_eq_zero.1 haStar
  constructor
  · -- the term `A`: the events depend on the run only
    set E : ℕ → Set (ℕ → Round Unit α ℝ) := fun t ↦ {ω | pullCount IT.action aStar t ω ≠ 0 ∧
      empMean IT.action IT.feedback aStar t ω +
        √(2 * Real.log (t + 1) / pullCount IT.action aStar t ω) ≤ (ν aStar)[id]} with hE
    have hEm : ∀ t, MeasurableSet (E t) := fun t ↦ by
      simp only [hE, measurableSet_setOfPred]
      fun_prop
    have hEeq : ∀ t, {ω' : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) |
        1 ≤ pullCount IT.action aStar t ω'.1 ∧ hoeffdingIndex t
          (history IT.obs IT.action IT.feedback t ω'.1) aStar ≤
            ((⨆ b, ∫ x, id x ∂(ν b) : ℝ) : EReal)} = Prod.fst ⁻¹' E t := by
      intro t
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hE, hmean, Nat.one_le_iff_ne_zero]
      refine and_congr_right fun h0 ↦ ?_
      rw [hoeffdingIndex_history_of_ne_zero h0, EReal.coe_le_coe_iff]
    simp_rw [hEeq]
    rw [lintegral_finsetSum (f := fun t ω ↦ (Prod.fst ⁻¹' E t).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω)
      _ fun t _ ↦ (measurable_const.indicator (measurable_fst (hEm t)))]
    have hterm : ∀ t, ∫⁻ ω, (Prod.fst ⁻¹' E t).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
        ∂(P.prod (streamMeasure ν)) = P (E t) := fun t ↦ by
      rw [lintegral_indicator_const (measurable_fst (hEm t)), one_mul, ← Set.prod_univ,
        Measure.prod_prod, measure_univ, mul_one]
    rw [sum_congr rfl fun t _ ↦ hterm t]
    calc ∑ t ∈ Ico 1 T, P (E t) ≤ ∑ t ∈ Ico 1 T, ENNReal.ofReal ((t : ℝ) / (t + 1) ^ 4) :=
          sum_le_sum fun t _ ↦ prob_underestimate_le (hν aStar) t
      _ = ENNReal.ofReal (∑ t ∈ Ico 1 T, (t : ℝ) / (t + 1) ^ 4) :=
          (ENNReal.ofReal_sum_of_nonneg fun t _ ↦ by positivity).symm
      _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal
          ((sum_Ico_div_pow_four_le le_rfl T).trans_eq (by norm_num))
  · -- the term `B`: Hoeffding's inequality for the rewards by count
    have hu1 : 1 ≤ u := hu ▸ le_max_left _ _
    set B : ℕ → Set ((ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)) := fun s ↦
      {ω' | gap ν a / 2 < (∑ j ∈ Icc 1 s, rewardByCount IT.action IT.feedback a j ω') / (s : ℝ) -
        (ν a)[id]} with hB
    have hBm : ∀ s, MeasurableSet (B s) := fun s ↦
      measurableSet_lt measurable_const (((Finset.measurable_sum _ fun j _ ↦
        measurable_rewardByCount hA hR a j).div_const _).sub_const _)
    have hBle : ∀ s, 1 ≤ s → (P.prod (streamMeasure ν)) (B s) ≤
        ENNReal.ofReal (Real.exp (-2 * (s * gap ν a / 2) ^ 2 / s)) := by
      intro s hs
      refine (measure_mono fun ω hω ↦ ?_).trans
        (prob_le_sum_rewardByCount_sub_le (hν a) s (by positivity))
      have hs' : (0 : ℝ) < s := by exact_mod_cast hs
      have hsum : ∑ j ∈ Icc 1 s, rewardByCount IT.action IT.feedback a j ω =
          ∑ j ∈ range s, rewardByCount IT.action IT.feedback a (j + 1) ω := by
        rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
        simp [add_comm]
      have hω' : gap ν a / 2 < (∑ j ∈ Icc 1 s, rewardByCount IT.action IT.feedback a j ω) /
          (s : ℝ) - (ν a)[id] := hω
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hs', hsum] at hω'
      change s * gap ν a / 2 ≤
        ∑ j ∈ range s, (rewardByCount IT.action IT.feedback a (j + 1) ω - (ν a)[id])
      rw [Finset.sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith
    change ∫⁻ ω, ∑' i, (B (u + i)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
      ∂(P.prod (streamMeasure ν)) ≤ _
    rw [lintegral_tsum fun i ↦ (measurable_const.indicator (hBm (u + i))).aemeasurable]
    simp only [lintegral_indicator_const (hBm _), one_mul]
    refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
    calc ∑ i ∈ range n, (P.prod (streamMeasure ν)) (B (u + i))
        ≤ ∑ i ∈ range n, ENNReal.ofReal
            (Real.exp (-2 * (((u + i : ℕ) : ℝ) * gap ν a / 2) ^ 2 / ((u + i : ℕ) : ℝ))) :=
          sum_le_sum fun i _ ↦ hBle (u + i) (by omega)
      _ = ENNReal.ofReal (∑ i ∈ range n,
            Real.exp (-2 * (((u + i : ℕ) : ℝ) * gap ν a / 2) ^ 2 / ((u + i : ℕ) : ℝ))) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (Real.exp_pos _).le).symm
      _ = ENNReal.ofReal (∑ s ∈ Ico u (u + n),
            Real.exp (-2 * ((s : ℝ) * gap ν a / 2) ^ 2 / s)) := by
          rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      _ ≤ ENNReal.ofReal (2 / gap ν a ^ 2) :=
          ENNReal.ofReal_le_ofReal (sum_Ico_exp_le ha hu1 (u + n))

end Incognita.P007
