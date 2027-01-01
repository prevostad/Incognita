/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftFailures

/-! # P019, `lem:chain`(i): the duels of a chain are i.i.d.

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Lemma `lem:chain`(i)] Let `c ≠ d` be arms and `j ≥ 1`. The pairs
`(Ξ_{j,κ}(c, d), Z_{j,κ}(c, d))`, `κ ≥ 1`, are i.i.d., with the law of
`(N_1(T_j), 𝟙(N_1(T_j) ≤ T_j / 2))` when the box plays `(ν_c, ν_d)`.

Conventions common to the frozen lemmas of Appendix `sec:pf-schedule` (those of the theorems are in
the docstring of `Incognita.Statements.P019.main_three_ends`):
* The seeds `u` of the duels and the stacks `X` are the paper's `U` and `(X_{c,n})`. The entry
  `X c i` is `X_{c,i+1}`, and the duel `κ` is the paper's duel `κ + 1`. Their law is
  `(Lift.seedLaw α).prod (streamMeasure ν)`: the stream `x` of LML has the indices in the other
  order, so the stacks are `fun a i ↦ x i a`.
* `Ξ_{j,κ+1}(c, d)` is `Lift.duelPulls box β₀ u X j c d κ`, and `Z_{j,κ+1}(c, d)` is the
  `chainVerdict` of the same chain. `T_j`, `m_j`, `η_j`, `J_j`, `V_j` are `Lift.duelLength`,
  `Lift.numDuels`, `Lift.eta`, `Lift.numMeanDuels`, `Lift.maxSamples`, and `β₀ ≥ 1`.
* The appendix fixes a class, a logarithmic box, an admissible schedule, perhaps a guard, and an
  instance with a sub-optimal arm. Each statement has the hypotheses among these that its claims
  need; without the others it is more general than the lemma. "For `j` (or `k`) large" is `∀ᶠ`.

Here the box is any learner for two arms and `ν` any instance. -/
theorem Incognita.Statements.P019.chain_law {α : Type*} [MeasurableSpace α]
    (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    {c d : α} (hcd : c ≠ d) {j : ℕ} (hj : 1 ≤ j) :
    iIndepFun (fun (κ : ℕ) (p : Lift.Seed α × (ℕ → α → ℝ)) ↦
        (Lift.duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ,
          chainVerdict box (Lift.duelLength β₀ j) (fun κ ↦ p.1 (j, c, d, κ)) (fun i ↦ p.2 i c)
            (fun i ↦ p.2 i d) κ))
      ((Lift.seedLaw α).prod (streamMeasure ν)) ∧
    ∀ κ : ℕ, ((Lift.seedLaw α).prod (streamMeasure ν)).map (fun p ↦
        (Lift.duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ,
          chainVerdict box (Lift.duelLength β₀ j) (fun κ ↦ p.1 (j, c, d, κ)) (fun i ↦ p.2 i c)
            (fun i ↦ p.2 i d) κ)) =
      (trajMeasure box (Environment.bandit (pairBandit (ν c) (ν d)))).map (fun ω ↦
        (pullCount IT.action 0 (Lift.duelLength β₀ j) ω,
          if (pullCount IT.action 0 (Lift.duelLength β₀ j) ω : ℝ) ≤ Lift.duelLength β₀ j / 2
            then 1 else 0)) := by
  sorry
