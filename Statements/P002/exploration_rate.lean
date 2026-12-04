/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferAlgorithm

/-! # P002, lem:delta: the exploration rate

[INC-P002, Lemma (lem:delta)]. For `δ_t = log (t ∨ 3) + log log (t ∨ 3)` (def:algo) and every
`T ≥ 3`, `∑_{t=1}^{T-1} e^{-δ_t} ≤ 1 + log log T`, and for every `z ≥ 0`,
`|{t ≥ 1 : δ_t ≤ z}| ≤ e^z`.

Differences of form with the paper: `δ_t` is `explorationRate t` for `t : ℕ`, and `T` is a
natural number (a horizon). The sum over `t = 1, …, T - 1` is over `Finset.Ico 1 T`. The count
`|{t ≥ 1 : δ_t ≤ z}| ≤ e^z` is written: the set is finite, and its cardinality (`Set.ncard`) is at
most `e^z`.
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:delta`] `∑_{t=1}^{T-1} e^{-δ_t} ≤ 1 + log log T` for `T ≥ 3`, and
`{t ≥ 1 : δ_t ≤ z}` is finite with at most `e^z` elements for `z ≥ 0`. -/
theorem exploration_rate :
    (∀ T : ℕ, 3 ≤ T →
      ∑ t ∈ Finset.Ico 1 T, Real.exp (-explorationRate t) ≤ 1 + Real.log (Real.log T)) ∧
      ∀ z : ℝ, 0 ≤ z →
        {t : ℕ | 1 ≤ t ∧ explorationRate t ≤ z}.Finite ∧
          ({t : ℕ | 1 ≤ t ∧ explorationRate t ≤ z}.ncard : ℝ) ≤ Real.exp z := by
  sorry

end Incognita.Statements.P002
