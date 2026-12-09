/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmPolicies

/-! # P001, `lem:K2-dp`: the recursion computes a Bayes risk

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-dp`] Let `d > 0` and `n ≥ 3`, `ε = 1/n`. Then for every `m ∈ ℝ`,
`min_{π ∈ Π_ε} ½[r(π, (m + d, m - d)) + r(π, (m - d, m + d))] = B_ε(d)`, and the minimum is
attained by the policy that, at the grid point `(iε, jε)` and the value `u` of `Ū`, pulls arm `1` if
and only if the first term of the minimum of Definition `def:K2-rec` is at most the second one.

Differences of form with the paper:

* The two arms are `Fin 2` (arm `1` of the paper is `0`). The policies, their randomization `ζ`
  and their risk are those of a strong model `(P, U, Y)` of the limit game
  (`LimitGame.IsStrongModel (Fin 2) P U Y`, Definition `def:g-pol`), as in `twoArm_box_prior`:
  `π : LimitGame.DiscretePolicy (Fin 2)`, risk `π.risk P U Y h`, in `[0, ∞]`.
* `Π_ε` is `TwoArm.IsLatticePolicy n`: batched policies with the grid `0, 2ε, 3ε, …, 1`,
  proportions `(½, ½)` on the first cell and, on each later cell, the vertex of an arm chosen by a
  Borel function of `ζ` and of the values of `Ū` at the previous decision times; the property is
  asserted for every randomization and all paths. `B_ε(d)` is `TwoArm.bayesRiskEps d n`, built on
  the recursion `R_{ij}` (`TwoArm.bayesRec`, the two terms of its minimum `TwoArm.bayesStep1`,
  `TwoArm.bayesStep2`).
* "The minimum is attained by the policy that…" is written as: such a policy of `Π_ε` exists
  (`TwoArm.IsBayesLatticePolicy d n`: at the decision time `t_i`, `i ≥ 1`, where the allocation is
  `(aε, bε)`, it pulls arm `1` iff `bayesStep1 ≤ bayesStep2` at the current value of `Ū`), and every
  such policy has the Bayes risk `B_ε(d)` for every `m`; the minimum is the infimum over `Π_ε`. -/
theorem Incognita.Statements.P001.twoArm_bayes_recursion
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (d : ℝ) (hd : 0 < d) (n : ℕ) (hn : 3 ≤ n) :
    (∀ m : ℝ,
      ⨅ (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy (Fin 2))
          (_ : Incognita.StochasticBandits.TwoArm.IsLatticePolicy n π),
          (π.risk P U Y ![m + d, m - d] + π.risk P U Y ![m - d, m + d]) / 2 =
        ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.bayesRiskEps d n)) ∧
    (∃ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy (Fin 2),
      Incognita.StochasticBandits.TwoArm.IsLatticePolicy n π ∧
        Incognita.StochasticBandits.TwoArm.IsBayesLatticePolicy d n π) ∧
    ∀ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy (Fin 2),
      Incognita.StochasticBandits.TwoArm.IsLatticePolicy n π →
        Incognita.StochasticBandits.TwoArm.IsBayesLatticePolicy d n π → ∀ m : ℝ,
          (π.risk P U Y ![m + d, m - d] + π.risk P U Y ![m - d, m + d]) / 2 =
            ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.bayesRiskEps d n) := by
  sorry
