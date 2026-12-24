/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P007.Tails
public import Incognita.P007.UCB

/-! # P007, `prop:ucb-tails`, last sentence: the pseudo-regret of `UCB`

Proof of the frozen statement `Incognita.Statements.P007.ucb_tail_regret` [INC-P007, Proposition
`prop:ucb-tails`], with exactly its type: Lemma `lem:tails`(i) (`upperTailedRegret_of_pullCount`)
with `C = 10`, `C̃ = 1` and `f(n) = (log n)²`, applied to the tail of the counts
(`ucb_tail_pullCount`).
-/

@[expose] public section

namespace Incognita.P007

/-- [INC-P007, Proposition `prop:ucb-tails`, the pseudo-regret in its last sentence] For every tie
rule, the learner `UCB` has `f`-upper tailed pseudo-regret on `𝒫[0, 1]^α` for `f(n) = (log n)²`,
with the constants `10 (K - 1)` and `K - 1`: for every instance `ν ∈ 𝒫[0, 1]^α` with a unique
optimal arm and every `n ≥ 2`,
`P(R̂_n ≥ 10 (K - 1) log n / Δ_min) ≤ (K - 1) / (log n)²`. -/
theorem ucb_tail_regret {α : Type*} [Fintype α] [Nontrivial α]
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
  have h := upperTailedRegret_of_pullCount (f := fun n ↦ Real.log n ^ 2) (C := 10) (C' := 1)
    (fun n hn ↦ pow_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) 2)
    (by norm_num) one_pos (fun _ hν _ _ _ ha _ hn ↦ ucb_tail_pullCount halg hν ha hn) ν hν huniq n
    hn
  rwa [mul_one, mul_comm ((Fintype.card α : ℝ) - 1) 10] at h

end Incognita.P007
