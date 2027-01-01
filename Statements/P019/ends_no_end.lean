/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FutureEnds

/-! # P019, `cor:ends`(i): two models where no future end is needed

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Corollary `cor:ends`(i)] Let `K ≥ 2`. Then `k⋆(F) = 0` for the class `F` of the laws
on `[0, 1]` with mean smaller than `1`, and, for all `γ, D > 0`, for the class `F` of the laws with
`∫ |y|^{1+γ} P(dy) ≤ D` and mean smaller than `D^{1/(1+γ)}` (Corollary `cor:families`(d)).

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* `k⋆(F) = k` is `IsLeast (exactFutureEnds α F) k`: `exactFutureEnds α F` is the set of the `k` such
  that some learner of `𝓜_k` for the arms `α` satisfies the limit of the corollary. "Whatever `K`"
  is the quantifier on `α`.
* The laws on `[0, 1]` are `unitLaws`; those with `∫ |y|^{1+γ} P(dy) ≤ D` are `momentLaws γ D`. -/
theorem Incognita.Statements.P019.ends_no_end {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) :
    IsLeast (exactFutureEnds α {P ∈ unitLaws | P[id] < 1}) 0 ∧
      ∀ γ D : ℝ, 0 < γ → 0 < D →
        IsLeast (exactFutureEnds α {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))}) 0 := by
  sorry
