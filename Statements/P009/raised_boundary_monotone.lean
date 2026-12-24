/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # P009, `lem:monotone`: monotonicity of the raised boundary

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:monotone`] Let `ϑ ∈ (0, 1]` and, for `ℓ > 0` and `n ≥ 1`,
`B(ℓ, n) = √(2ℓ + 2ϑ log₊(ℓ / n))` (the boundary of `UCB-R`). For `n, s ≥ 1` let
`g_{n,s}(ℓ) = B(ℓ, s) √(n / s) - B(ℓ, n)`. Then, on `[ϑ, ∞)`, `g_{n,s}` is non-increasing if
`n ≤ s` and non-decreasing if `n > s`.

Differences of form with the paper (`blueprint.md`, decision 21):
* `ϑ ∈ (0, 1]` is the standing range of the slope of the raise (Section `sec:pf-anytime`,
  Algorithm `alg:ucbr`); `log₊ x = max {log x, 0}` is Mathlib's `Real.posLog`.
* `n` and `s` are natural numbers (counts), cast to `ℝ`; `B(ℓ, n)` is written out as
  `√(2 (ℓ + ϑ log₊(ℓ / n)))`, the same number. The two cases are the two conjuncts. -/
theorem Incognita.Statements.P009.raised_boundary_monotone {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1)
    {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (n ≤ s → AntitoneOn (fun ℓ : ℝ ↦ √(2 * (ℓ + ϑ * Real.posLog (ℓ / s))) * √((n : ℝ) / s) -
      √(2 * (ℓ + ϑ * Real.posLog (ℓ / n)))) (Set.Ici ϑ)) ∧
    (s < n → MonotoneOn (fun ℓ : ℝ ↦ √(2 * (ℓ + ϑ * Real.posLog (ℓ / s))) * √((n : ℝ) / s) -
      √(2 * (ℓ + ϑ * Real.posLog (ℓ / n)))) (Set.Ici ϑ)) := by
  sorry
