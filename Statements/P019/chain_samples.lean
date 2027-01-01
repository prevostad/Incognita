/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Lift

/-! # P019, `lem:chain`(ii): the samples read by a chain

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open Learning Bandits Incognita.BatchedBandits

/-- [INC-P019, Lemma `lem:chain`(ii)] Let `c ≠ d` be arms and `j ≥ 1`. The first `n` duels of the
chain `(c, d)` of level `j` read the first `r = ∑_{κ ≤ n} Ξ_{j,κ}(c, d)` elements of the stack of
`c` and the first `n T_j - r` elements of the stack of `d`; both numbers are at most `n T_j`.

The conventions are in the docstring of `Incognita.Statements.P019.chain_law`; the claim holds for
all seeds `u` and stacks `X`.
* `chainRead` is the pair of the numbers of elements read by the first `n` duels. As `r ≤ n T_j`,
  the subtraction of natural numbers is the true one.
* "They read the first elements" is also said without `chainRead`: the numbers of pulls of the
  first `n` duels are the same for all stacks with these first elements. -/
theorem Incognita.Statements.P019.chain_samples {α : Type*} (box : Algorithm Unit (Fin 2) ℝ)
    {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) {c d : α} (hcd : c ≠ d) {j : ℕ} (hj : 1 ≤ j) (u : Lift.Seed α)
    (X : α → ℕ → ℝ) (n : ℕ) {r : ℕ}
    (hr : r = ∑ κ ∈ Finset.range n, Lift.duelPulls box β₀ u X j c d κ) :
    chainRead box (Lift.duelLength β₀ j) (fun κ ↦ u (j, c, d, κ)) (X c) (X d) n =
        (r, n * Lift.duelLength β₀ j - r) ∧
      r ≤ n * Lift.duelLength β₀ j ∧ n * Lift.duelLength β₀ j - r ≤ n * Lift.duelLength β₀ j ∧
      ∀ X' : α → ℕ → ℝ, (∀ i < r, X' c i = X c i) →
        (∀ i < n * Lift.duelLength β₀ j - r, X' d i = X d i) →
          ∀ κ < n, Lift.duelPulls box β₀ u X' j c d κ = Lift.duelPulls box β₀ u X j c d κ := by
  sorry
