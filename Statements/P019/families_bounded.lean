/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box
public import Incognita.StochasticBandits.IMED

/-! # P019, `cor:families`(a): IMED is an optimal box for bounded rewards

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Corollary `cor:families`(a), with its sentence "In each case"] Let `F` be the class
of the laws on `[0, 1]` with mean smaller than `1`.
1. For all `P, Q ∈ F` with `m(P) < m(Q)`, the pair `(P, m(Q))` is regular in `F`.
2. IMED is an optimal box on `F`. In particular there is an optimal box.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* The laws on `[0, 1]` are `unitLaws`.
* IMED [HT15, Algorithm 1] is P004's `IsIMED`: after every history, the policy pulls an arm of
  smallest index `N_a 𝒦_inf(ν̂_a, m̂⋆) + log N_a`. Its divergence term is `0` for the arms whose
  empirical mean is `m̂⋆`: this is the convention on ties of the paper's Appendix `sec:cited`. An
  arm not pulled yet has the index `-∞`, so that each arm is pulled once first. The other ties are
  arbitrary: the claim is for every learner that follows the index, and it says that there is one.
* `𝒦_inf` in this index is the one of [HT15], for the laws on `(-∞, 1]`, by its dual formula. -/
theorem Incognita.Statements.P019.families_bounded :
    (∀ P ∈ {P ∈ unitLaws | P[id] < 1}, ∀ Q ∈ {P ∈ unitLaws | P[id] < 1}, P[id] < Q[id] →
      IsRegularPair {P ∈ unitLaws | P[id] < 1} P Q[id]) ∧
    (∃ box : Algorithm Unit (Fin 2) ℝ, IsIMED box) ∧
    ∀ box : Algorithm Unit (Fin 2) ℝ, IsIMED box →
      IsOptimalBox {P ∈ unitLaws | P[id] < 1} box := by
  sorry
