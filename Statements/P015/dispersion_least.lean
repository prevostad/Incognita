/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:dispersion`: the dispersion is the least information

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:dispersion`] For every `ℓ ≥ 1` and every `u ∈ ℝ^α`,
`D_ℓ(u) = W_ℓ + ½ ∑_c N_c(t_ℓ) (μ̂_c(t_ℓ) - u_c)²`. In particular `W_ℓ = min_u D_ℓ(u) ≤ Z_ℓ`.
Moreover `D_ℓ(u)` and `W_ℓ` are non-decreasing in `ℓ`.

The conventions common to the lemmas of the upper bound are in the docstring of
`Incognita.Statements.P015.targets_served`.
* The lemma holds for every sequence of actions and rewards, so it is stated for every outcome
  `ω'`, without the learner, the law of the rewards or the limit of the ratios.
* "`W_ℓ = min_u D_ℓ(u)`" is `IsLeast` of the set of values of `D_ℓ`. It contains `W_ℓ ≤ Z_ℓ`, since
  `Z_ℓ` is the value of `D_ℓ` at the means of the instance.
* `μ̂_c(t_ℓ)` is `HY.pseudoMean 0 h (g.t ℓ) c` for the history `h` of the rounds before `t_ℓ`. -/
theorem Incognita.Statements.P015.dispersion_least {α : Type*} [Fintype α] [DecidableEq α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α)) (ω' : ℕ → Round Unit α ℝ) :
    (∀ ℓ, 1 ≤ ℓ → ∀ u : α → ℝ, NAP.information g ℓ (IT.hist (g.t ℓ) ω') u =
      NAP.dispersion g ℓ (IT.hist (g.t ℓ) ω') + 1 / 2 * ∑ c, pullCount IT.action c (g.t ℓ) ω' *
        (HY.pseudoMean 0 (IT.hist (g.t ℓ) ω') (g.t ℓ) c - u c) ^ 2) ∧
    (∀ ℓ, 1 ≤ ℓ → IsLeast (Set.range (NAP.information g ℓ (IT.hist (g.t ℓ) ω')))
      (NAP.dispersion g ℓ (IT.hist (g.t ℓ) ω'))) ∧
    ∀ ℓ m, 1 ≤ ℓ → ℓ ≤ m →
      (∀ u : α → ℝ, NAP.information g ℓ (IT.hist (g.t ℓ) ω') u ≤
        NAP.information g m (IT.hist (g.t m) ω') u) ∧
      NAP.dispersion g ℓ (IT.hist (g.t ℓ) ω') ≤ NAP.dispersion g m (IT.hist (g.t m) ω') := by
  sorry
