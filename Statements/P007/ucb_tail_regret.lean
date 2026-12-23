/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.UCB

/-! # P007, `prop:ucb-tails`, last sentence: the pseudo-regret of `UCB` on laws on `[0, 1]`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Proposition `prop:ucb-tails`, the pseudo-regret in its last sentence] For every tie
rule, the learner `UCB` has `f`-upper tailed pseudo-regret on `𝒫[0, 1]^α` for `f(n) = (log n)²`,
with the constants `10 (K - 1)` and `K - 1`: for every instance `ν ∈ 𝒫[0, 1]^α` with a unique
optimal arm and every `n ≥ 2`,
`P(R̂_n ≥ 10 (K - 1) log n / Δ_min) ≤ (K - 1) / (log n)²`.

Differences of form with the paper:
* "Has `f`-upper tailed pseudo-regret with the constants …" is the condition of Definition
  `def:tails` with these constants, written out as in `HasUpperTailedRegret`, its existential form
  (as in `Incognita.Statements.P007.upperTailedRegret_of_pullCount`, Lemma `lem:tails`(i)). The
  counts, with the constants `10` and `1`, are the display of the proposition,
  `Incognita.Statements.P007.ucb_tail_pullCount`.
* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = Fintype.card α ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* "`UCB` with some tie rule" is `IsHoeffdingUCB alg` (Definition `def:ucb`, index (`eq:ucb`)).
* `𝒫[0, 1]^α` is `productClass (fun _ ↦ unitLaws)`; the instance is a Markov kernel; "a unique
  optimal arm" is `∃! a, gap ν a = 0`.
* `P` is LML's run `trajMeasure alg (Environment.bandit ν)` (a probability measure, in `ℝ≥0∞`),
  `R̂_n` is LML's `regret ν IT.action n` (rounds `0, …, n - 1`) and `Δ_min` is
  `⨅ a : {a // 0 < gap ν a}, gap ν a`; the right-hand side is
  `ENNReal.ofReal ((K - 1) / (log n)²)`, positive since `K ≥ 2` and `n ≥ 2`. -/
theorem Incognita.Statements.P007.ucb_tail_regret {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsHoeffdingUCB alg)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.BatchedBandits.unitLaws)
    (huniq : ∃! a, Bandits.gap ν a = 0) {n : ℕ} (hn : 2 ≤ n) :
    Learning.trajMeasure alg (Learning.Environment.bandit ν)
        {ω | 10 * ((Fintype.card α : ℝ) - 1) * Real.log n /
            (⨅ a : {a : α // 0 < Bandits.gap ν a}, Bandits.gap ν a) ≤
          Bandits.regret ν Learning.IT.action n ω} ≤
      ENNReal.ofReal (((Fintype.card α : ℝ) - 1) / Real.log n ^ 2) := by
  sorry
