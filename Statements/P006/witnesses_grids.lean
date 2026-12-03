/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid

/-! # P006, `prop:witnesses`(b): the example grids, their ratios, and a sequence that is no grid

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Proposition `prop:witnesses`(b)] Let `K ≥ 2` and `s ≥ max(2, K)`. `𝖲_s`, `𝖦_s` and
`𝖣_s` are grids; `x_ℓ → 1` on `𝖲_s` and on `𝖦_s`, and `x_ℓ = 2` for every `ℓ ≥ 2` on `𝖣_s`. The
sequence `t_ℓ := ℓ` is not a grid.

Differences of form with the paper:
* The arms are a finite type `α`; a grid is a `Grid (Fintype.card α)` (`t 0 = 0`, `t` strictly
  increasing, `max 2 K ≤ t 1`).
* "`𝖲_s` is a grid" is the existence of a grid whose ends are `t ℓ = s + ℓ - 1` for `ℓ ≥ 1` (and
  `t 0 = 0`, part of every grid); the same for `𝖦_s` (`s 2^{ℓ-1}`) and `𝖣_s` (`s^{2^{ℓ-1}}`).
  "The sequence `t_ℓ = ℓ` is not a grid" is the absence of a grid with `t ℓ = ℓ` for every `ℓ`.
* The ratios are those of the Lean grids `Grid.sequential s hs`, `Grid.geometric s hs` and
  `Grid.doublyExp s hs` [INC-P006, Definition `def:exgrids`], whose ends are the displayed ones;
  `x_ℓ` is `Grid.ratio` [INC-P006, Definition `def:logratio`]. -/
theorem Incognita.Statements.P006.witnesses_grids {α : Type*} [Fintype α]
    (hK : 2 ≤ Fintype.card α) {s : ℕ} (hs : max 2 (Fintype.card α) ≤ s) :
    (∃ g : Incognita.BatchedBandits.Grid (Fintype.card α), ∀ ℓ, 1 ≤ ℓ → g.t ℓ = s + ℓ - 1) ∧
      (∃ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        ∀ ℓ, 1 ≤ ℓ → g.t ℓ = s * 2 ^ (ℓ - 1)) ∧
      (∃ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        ∀ ℓ, 1 ≤ ℓ → g.t ℓ = s ^ 2 ^ (ℓ - 1)) ∧
      Filter.Tendsto (Incognita.BatchedBandits.Grid.sequential s hs).ratio Filter.atTop
        (nhds 1) ∧
      Filter.Tendsto (Incognita.BatchedBandits.Grid.geometric s hs).ratio Filter.atTop
        (nhds 1) ∧
      (∀ ℓ, 2 ≤ ℓ → (Incognita.BatchedBandits.Grid.doublyExp s hs).ratio ℓ = 2) ∧
      ¬ ∃ g : Incognita.BatchedBandits.Grid (Fintype.card α), ∀ ℓ, g.t ℓ = ℓ := by
  sorry
