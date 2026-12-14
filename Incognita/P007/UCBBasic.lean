/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P007.UCB

/-! # P007, `lem:ucb-basic`: the index of the pulled arm and the underestimation of `m⋆`

Proofs of the two frozen statements of [INC-P007, Lemma `lem:ucb-basic`], each with exactly the
type of `Incognita.Statements.P007.<name>`:

* `ucb_ae_action_mem_argmax` (item (a)): the lemma `ae_hoeffdingIndex_le_action` of
  `Incognita.P007.UCB` on the bandit environment of `ν`;
* `ucb_prob_underestimate_le` (item (b)): the lemma `prob_underestimate_le` (bound `t / (t + 1)⁴`)
  at an optimal arm, whose mean is `m⋆`, with the index unfolded
  (`hoeffdingIndex_history_of_ne_zero`), and `t / (t + 1)⁴ ≤ 1 / (t + 1)³`.

The laws on `[0, 1]` (for item (a)), `IsHoeffdingUCB` and `1 ≤ t` (for item (b)) and
`[Nontrivial α]` are not used; the theorems are marked `nolint unusedArguments`: their signature
is fixed by the frozen statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Incognita.P007

/-- [INC-P007, Lemma `lem:ucb-basic`(a)] Along almost every run of a Hoeffding `UCB` learner on an
instance `ν`, the arm pulled at every round `t` has maximal index `U_a(t)`. The laws on `[0, 1]`
(`_hν`) are not used. -/
@[nolint unusedArguments]
theorem ucb_ae_action_mem_argmax {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsHoeffdingUCB alg)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (_hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.BatchedBandits.unitLaws) :
    ∀ᵐ ω ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)), ∀ t : ℕ,
      Learning.IT.action t ω ∈ {a : α | ∀ b, Incognita.StochasticBandits.hoeffdingIndex t
          (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback t ω) b ≤
        Incognita.StochasticBandits.hoeffdingIndex t
          (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback t ω) a} :=
  ae_hoeffdingIndex_le_action halg _

/-- [INC-P007, Lemma `lem:ucb-basic`(b)] For an instance `ν` with laws on `[0, 1]`, an optimal arm
`a⋆` and a round `t ≥ 1`, the probability that `a⋆` has been pulled before `t` and that its index
`U_{a⋆}(t)` is at most `m⋆` is at most `1 / (t + 1)³`. Neither `halg` nor `1 ≤ t` is used. -/
@[nolint unusedArguments]
theorem ucb_prob_underestimate_le {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (_halg : Incognita.StochasticBandits.IsHoeffdingUCB alg)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.BatchedBandits.unitLaws)
    {aStar : α} (haStar : Bandits.gap ν aStar = 0) {t : ℕ} (_ht : 1 ≤ t) :
    Learning.trajMeasure alg (Learning.Environment.bandit ν)
        {ω | 1 ≤ Learning.pullCount Learning.IT.action aStar t ω ∧
          Incognita.StochasticBandits.hoeffdingIndex t
              (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback t ω) aStar ≤
            ((⨆ b, ∫ x, id x ∂(ν b) : ℝ) : EReal)} ≤
      ENNReal.ofReal (1 / ((t : ℝ) + 1) ^ 3) := by
  have hmean : (⨆ b, ∫ x, id x ∂(ν b) : ℝ) = ∫ x, id x ∂(ν aStar) :=
    sub_eq_zero.1 haStar
  refine (measure_mono ?_).trans ((prob_underestimate_le (alg := alg) (hν aStar) t).trans ?_)
  · rintro ω ⟨h1, hle⟩
    have h0 : Learning.pullCount Learning.IT.action aStar t ω ≠ 0 := by omega
    refine ⟨h0, ?_⟩
    rwa [hoeffdingIndex_history_of_ne_zero h0, hmean, EReal.coe_le_coe_iff] at hle
  · refine ENNReal.ofReal_le_ofReal ?_
    have ht : (0 : ℝ) < t + 1 := by positivity
    calc (t : ℝ) / (t + 1) ^ 4 ≤ (t + 1) / (t + 1) ^ 4 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / ((t : ℝ) + 1) ^ 3 := by field_simp

end Incognita.P007
