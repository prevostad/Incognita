/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Basic.Real.Basic

/-! # P008, `lem:positive-part`(a): subadditivity and Lipschitz property of the positive part

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

namespace Incognita.Statements.P008

/-- [INC-P008, Lemma `lem:positive-part`(a)] For all `a, b ∈ ℝ`,
`a_+ - b_+ ≤ (a - b)_+` and `|a_+ - b_+| ≤ |a - b|`.

Differences of form with the paper:
* The positive part `x_+ := max(x, 0)` is written `max x 0` in `ℝ`. -/
theorem pos_part_sub (a b : ℝ) :
    max a 0 - max b 0 ≤ max (a - b) 0 ∧ |max a 0 - max b 0| ≤ |a - b| := by
  sorry

end Incognita.Statements.P008
