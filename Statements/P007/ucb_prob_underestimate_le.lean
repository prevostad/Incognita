/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.UCB

/-! # P007, `lem:ucb-basic`(b): the underestimation of an optimal arm by `UCB`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:ucb-basic`(b)] In a run of `UCB` with any tie rule on an instance
`ν ∈ 𝒫[0, 1]^α`, with `a⋆` an optimal arm, the event
`E_t = {N_{a⋆}(t) ≥ 1} ∩ {U_{a⋆}(t) ≤ m⋆}` has `P(E_t) ≤ (t + 1)⁻³` for every `t ≥ 1`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K ≥ 2`, Definition `def:instance`),
  `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* "`UCB` with some tie rule" is `IsHoeffdingUCB alg` (Definition `def:ucb`); `U_{a⋆}(t)` is
  `hoeffdingIndex t (history … t ω) aStar` (index (`eq:ucb`), in `EReal`), `N_{a⋆}(t)` is
  `pullCount IT.action aStar t`, and `m⋆` is `⨆ b, ∫ x, id x ∂(ν b)` (coerced to `EReal`).
* "`a⋆` an optimal arm" is `gap ν aStar = 0`; `𝒫[0, 1]^α` is `productClass (fun _ ↦ unitLaws)`;
  the instance is a Markov kernel.
* The run is LML's `trajMeasure alg (Environment.bandit ν)`, not enlarged as in Lemma `lem:stack`:
  `E_t` depends on the run only, and the enlargement changes no probability of such an event (the
  paper's remark after Lemma `lem:stack`). The probability is in `ℝ≥0∞` and the bound is
  `ENNReal.ofReal (1 / (t + 1) ^ 3)`. -/
theorem Incognita.Statements.P007.ucb_prob_underestimate_le {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsHoeffdingUCB alg)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.BatchedBandits.unitLaws)
    {aStar : α} (haStar : Bandits.gap ν aStar = 0) {t : ℕ} (ht : 1 ≤ t) :
    Learning.trajMeasure alg (Learning.Environment.bandit ν)
        {ω | 1 ≤ Learning.pullCount Learning.IT.action aStar t ω ∧
          Incognita.StochasticBandits.hoeffdingIndex t
              (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback t ω) aStar ≤
            ((⨆ b, ∫ x, id x ∂(ν b) : ℝ) : EReal)} ≤
      ENNReal.ofReal (1 / ((t : ℝ) + 1) ^ 3) := by
  sorry
