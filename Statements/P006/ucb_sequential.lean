/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.ExampleLearners

/-! # P006, `cor:ucb`: UCB1 is batched on `𝖲_K` and consistent at its batch ends on `𝒫`

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Corollary `cor:ucb`] Let `K ≥ 2`. The learner `UCB` is batched on `𝖲_K` and
consistent at the batch ends of `𝖲_K` on `𝒫`.

Differences of form with the paper:
* The arms are a finite type `α` with the discrete σ-algebra (`Fintype α`,
  `MeasurableSingletonClass α`); `DecidableEq α` is needed to count, and `Nonempty α` (implied by
  `hK`) by the definition of `UCB`. The enumeration `c_1, …, c_K` of the arms, on which `UCB`
  depends (first pulls, tie rule), is an equivalence `e : Fin K ≃ α`; the statement holds for every
  enumeration.
* `UCB` is `ucbAlg e` [INC-P006, Definition `def:exlearners`]: at the 0-based rounds `n < K` it
  pulls `c_{n+1}`, and at the rounds `n ≥ K` (the paper's `t = n + 1 > K`) the first maximiser of
  `ȳ_c + √(2 log n / max(n_c, 1))` (the paper's `log (t - 1)`).
* `𝖲_K` is `Grid.sequential K _`, with the proof `max 2 K ≤ K` built from `hK`; `𝒫` is
  `unitBandits α`; batched is `IsBatched` and consistency at the batch ends is
  `IsConsistentAtBatchEnds`, as in the frozen statements of `thm:main`. -/
theorem Incognita.Statements.P006.ucb_sequential {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) :
    Incognita.BatchedBandits.IsBatched (Incognita.BatchedBandits.ucbAlg e)
        (Incognita.BatchedBandits.Grid.sequential (Fintype.card α) (max_le hK le_rfl)) ∧
      Incognita.BatchedBandits.IsConsistentAtBatchEnds (Incognita.BatchedBandits.ucbAlg e)
        (Incognita.BatchedBandits.Grid.sequential (Fintype.card α) (max_le hK le_rfl))
        (Incognita.BatchedBandits.unitBandits α) := by
  sorry
