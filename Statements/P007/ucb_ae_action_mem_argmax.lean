/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.UCB

/-! # P007, `lem:ucb-basic`(a): `UCB` pulls an arm of maximal index

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:ucb-basic`(a)] In a run of `UCB` with any tie rule on an instance
`ν ∈ 𝒫[0, 1]^α`, almost surely `A_t ∈ M_t(H_t) = argmax_b U_b(t)` for every round `t ≥ 0`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K ≥ 2`, Definition `def:instance`),
  `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* "`UCB` with some tie rule" is `IsHoeffdingUCB alg` (Definition `def:ucb`); `U_b(t)` is
  `hoeffdingIndex t (history … t ω) b` (index (`eq:ucb`), a function of the history `H_t` of the
  rounds `0, …, t - 1`), and `M_t(H_t)` is the set of its maximisers.
* `𝒫[0, 1]^α` is `productClass (fun _ ↦ unitLaws)`; the instance is a Markov kernel.
* The run is LML's `trajMeasure alg (Environment.bandit ν)`, not enlarged as in Lemma `lem:stack`:
  the event depends on the run only, and the enlargement changes no probability of such an event
  (the paper's remark after Lemma `lem:stack`). The optimal arm `a⋆` of the lemma's preamble is not
  used by item (a) and does not appear. -/
theorem Incognita.Statements.P007.ucb_ae_action_mem_argmax {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsHoeffdingUCB alg)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.BatchedBandits.unitLaws) :
    ∀ᵐ ω ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)), ∀ t : ℕ,
      Learning.IT.action t ω ∈ {a : α | ∀ b, Incognita.StochasticBandits.hoeffdingIndex t
          (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback t ω) b ≤
        Incognita.StochasticBandits.hoeffdingIndex t
          (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback t ω) a} := by
  sorry
