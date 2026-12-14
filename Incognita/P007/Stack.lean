/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LeanMachineLearning.Online.Bandit.RewardByCountMeasure
public import LeanMachineLearning.SequentialLearning.SumRewards

/-! # P007, `lem:stack`: the stack of rewards

Proof of the frozen statement `Incognita.Statements.P007.rewardByCount_stack` [INC-P007, Lemma
`lem:stack`], with exactly its type. On the enlarged run `P.prod (streamMeasure ν)`, the three
claims are LML's `Bandits.iIndepFun_rewardByCount` (independence), `Bandits.hasLaw_rewardByCount`
(laws) and `Learning.sum_rewardByCount_eq_sumRewards` (the empirical mean is the mean of the first
`N_a(t)` entries of the stack; `empMean` is `sumRewards / pullCount` by definition).

`[Nontrivial α]` and `1 ≤ N_a(t)` are not used (for `N_a(t) = 0` both sides are `0 / 0 = 0`); the
theorem is marked `nolint unusedArguments`: its signature is fixed by the frozen statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Incognita.P007

/-- [INC-P007, Lemma `lem:stack`] On the enlarged run `P ⊗ streamMeasure ν` of a learner `π` on an
instance `ν`, the rewards by count `Y_{a,s}` (`s ≥ 1`) are independent, `Y_{a,s}` has the law
`ν_a`, and for `N_a(t) ≥ 1` the empirical mean of `a` at `t` is the mean of
`Y_{a,1}, …, Y_{a,N_a(t)}`. -/
@[nolint unusedArguments]
theorem rewardByCount_stack {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {π : Learning.Algorithm Unit α ℝ} {ν : ProbabilityTheory.Kernel α ℝ}
    [ProbabilityTheory.IsMarkovKernel ν] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
    (h : Learning.IsAlgEnvSeq O A R π (Learning.Environment.bandit ν) P) :
    ProbabilityTheory.iIndepFun
        (fun (p : {p : α × ℕ // p.2 ≠ 0}) ω ↦ Learning.rewardByCount A R p.val.1 p.val.2 ω)
        (P.prod (Bandits.streamMeasure ν)) ∧
      (∀ a s, s ≠ 0 → ProbabilityTheory.HasLaw (Learning.rewardByCount A R a s) (ν a)
        (P.prod (Bandits.streamMeasure ν))) ∧
      ∀ (ω : Ω × (ℕ → α → ℝ)) (t : ℕ) (a : α), 1 ≤ Learning.pullCount A a t ω.1 →
        Learning.empMean A R a t ω.1 =
          (∑ j ∈ Finset.Icc 1 (Learning.pullCount A a t ω.1), Learning.rewardByCount A R a j ω) /
            Learning.pullCount A a t ω.1 :=
  ⟨Bandits.iIndepFun_rewardByCount h, fun a s hs ↦ Bandits.hasLaw_rewardByCount h a s hs,
    fun ω t a _ ↦ by rw [Learning.sum_rewardByCount_eq_sumRewards]; rfl⟩

end Incognita.P007
