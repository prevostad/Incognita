/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Duels

/-! # P019, `lem:params`: the parameters of the duels

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open Incognita.BatchedBandits

/-- [INC-P019, Lemma `lem:params`] Let `β₀ ≥ 1`. The sequences `β_j, T_j, m_j, J_j, V_j`, `j ≥ 1`,
are non-decreasing. For every `j ≥ 1`, `T_j ≥ 3`, `T_j ≤ 2 e^{β₀} j^{1/16}`, `j / β_j ≤ m_j ≤ 4 j`
and `V_j ≤ 32 e^{β₀} j^{17/16}`.

The parameters are those of Definition `def:params`: `β_j = Lift.beta β₀ j`,
`T_j = Lift.duelLength β₀ j`, `m_j = Lift.numDuels β₀ j`, `J_j = Lift.numMeanDuels j` and
`V_j = Lift.maxSamples β₀ j`. "Non-decreasing" is `MonotoneOn` on the integers `j ≥ 1`. -/
theorem Incognita.Statements.P019.params_bounds {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) :
    MonotoneOn (Lift.beta β₀) (Set.Ici 1) ∧ MonotoneOn (Lift.duelLength β₀) (Set.Ici 1) ∧
    MonotoneOn (Lift.numDuels β₀) (Set.Ici 1) ∧ MonotoneOn Lift.numMeanDuels (Set.Ici 1) ∧
    MonotoneOn (Lift.maxSamples β₀) (Set.Ici 1) ∧
    ∀ j : ℕ, 1 ≤ j → 3 ≤ Lift.duelLength β₀ j ∧
      (Lift.duelLength β₀ j : ℝ) ≤ 2 * Real.exp β₀ * (j : ℝ) ^ (1 / 16 : ℝ) ∧
      (j : ℝ) / Lift.beta β₀ j ≤ Lift.numDuels β₀ j ∧ Lift.numDuels β₀ j ≤ 4 * j ∧
      (Lift.maxSamples β₀ j : ℝ) ≤ 32 * Real.exp β₀ * (j : ℝ) ^ (17 / 16 : ℝ) := by
  sorry
