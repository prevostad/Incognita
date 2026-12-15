/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:expansion`: size of the value at infinity

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:expansion`] For every `κ > 1`, `κ < 1/𝒦_∞(κ) < κ + 2`, and
`1/𝒦_∞(κ) = κ + 3/2 + O(1/κ)` as `κ → ∞`, with an absolute constant in the `O(·)`.

Differences of form with the paper:
* `𝒦_∞(κ)` is `kurtKinfInfty κ` (a positive real for `κ > 1`).
* The asymptotic expansion is `(fun κ ↦ 1/𝒦_∞(κ) - κ - 3/2) =O[atTop] (fun κ ↦ 1/κ)`, Mathlib's
  `Asymptotics.IsBigO` along `κ → ∞` in `ℝ`, whose constant is a number (no parameter but `κ`):
  the paper's absolute constant. The values at `κ ≤ 1`, a junk value of `𝒦_∞`, do not matter.
* The same claims as `prop:kinfty`(iv) (`Incognita.Statements.P005.kinfInfty_bounds`). -/
theorem Incognita.Statements.P005.kinfInfty_expansion :
    (∀ κ : ℝ, 1 < κ →
      κ < 1 / Incognita.StochasticBandits.kurtKinfInfty κ ∧
        1 / Incognita.StochasticBandits.kurtKinfInfty κ < κ + 2) ∧
      (fun κ : ℝ ↦ 1 / Incognita.StochasticBandits.kurtKinfInfty κ - κ - 3 / 2) =O[Filter.atTop]
        (fun κ : ℝ ↦ 1 / κ) := by
  sorry
