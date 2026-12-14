/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LeanMachineLearning.Online.Bandit.RewardByCountMeasure
public import LeanMachineLearning.SequentialLearning.SumRewards

/-! # P007, `lem:stack`: rewards by count

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:stack`] Consider a run of a learner `π` on an instance `ν`, enlarged by
an independent array `Z` of rewards with `Z_{a,s} ∼ ν_a`, and let `Y_{a,s}` be the reward of the
`s`-th pull of `a` (or `Z_{a,s}` if `a` is pulled fewer than `s` times). Then the `Y_{a,s}`,
`a ∈ α`, `s ≥ 1`, are independent, `Y_{a,s}` has the law `ν_a`, and for every round `t` and every
arm `a` with `N_a(t) ≥ 1`, `μ̂_a(t) = (1 / N_a(t)) ∑_{j=1}^{N_a(t)} Y_{a,j}`.

Differences of form with the paper:
* A run (Definition `def:run`) on `(Ω, P)` is LML's `IsAlgEnvSeq O A R π (Environment.bandit ν) P`
  (`A t` the arm and `R t` the reward of round `t`, rounds from `0`; `O` the trivial observation of
  a bandit). The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K ≥ 2`,
  Definition `def:instance`), `[DecidableEq α]` and `[MeasurableSingletonClass α]`; the instance
  is a Markov kernel `ν`. The paper's convention `ν_a ∈ 𝒫_1` is not needed and not assumed.
* The enlarged run is `P.prod (streamMeasure ν)` on `Ω × (ℕ → α → ℝ)`: LML's auxiliary array
  `ω.2` has independent entries `ω.2 s a ∼ ν_a` (`Z_{a,s} = ω.2 s a`; the entries `s = 0` are not
  used).
* `Y_{a,s}` is LML's `rewardByCount A R a s`: `R τ` at `τ = stepsUntil A a s`, the round of the
  `s`-th pull (`inf {t | N_a(t + 1) = s}`, the paper's `τ_{a,s}`), and `ω.2 s a` if `τ = ∞`.
* "Independent with the laws `ν_a`" is `iIndepFun` over the index set `{(a, s) | s ≠ 0}` (the
  paper's `α × ℕ_{≥1}`) and `HasLaw (Y_{a,s}) (ν a)` for `s ≠ 0`, under the enlarged measure.
* `μ̂_a(t)` is LML's `empMean A R a t` (rewards of the rounds `0, …, t - 1`) and `N_a(t)` is
  `pullCount A a t`; the identity holds at every point `ω` of the enlarged space. -/
theorem Incognita.Statements.P007.rewardByCount_stack {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {π : Learning.Algorithm Unit α ℝ} {ν : ProbabilityTheory.Kernel α ℝ}
    [ProbabilityTheory.IsMarkovKernel ν] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
    (h : Learning.IsAlgEnvSeq O A R π (Learning.Environment.bandit ν) P) :
    ProbabilityTheory.iIndepFun
        (fun (p : {p : α × ℕ // p.2 ≠ 0}) ω ↦ Learning.rewardByCount A R p.1.1 p.1.2 ω)
        (P.prod (Bandits.streamMeasure ν)) ∧
      (∀ a s, s ≠ 0 → ProbabilityTheory.HasLaw (Learning.rewardByCount A R a s) (ν a)
        (P.prod (Bandits.streamMeasure ν))) ∧
      ∀ (ω : Ω × (ℕ → α → ℝ)) (t : ℕ) (a : α), 1 ≤ Learning.pullCount A a t ω.1 →
        Learning.empMean A R a t ω.1 =
          (∑ j ∈ Finset.Icc 1 (Learning.pullCount A a t ω.1), Learning.rewardByCount A R a j ω) /
            Learning.pullCount A a t ω.1 := by
  sorry
