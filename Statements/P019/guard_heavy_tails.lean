/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `prop:guards`(a): a strong guard for heavy tails

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Proposition `prop:guards`(a), heavy tails] Let `γ > 0` and `D > 0`. The class of the
laws `P` with `∫ |y|^{1+γ} P(dy) ≤ D` and mean smaller than `D^{1/(1+γ)}` (Corollary
`cor:families`(d)) has a strong guard.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`. The laws with
`∫ |y|^{1+γ} P(dy) ≤ D` are `momentLaws γ D`, where the integral is in `[0, ∞]`. The other class
of (a) is in `Incognita.Statements.P019.guard_bounded`. -/
theorem Incognita.Statements.P019.guard_heavy_tails {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ∃ Ψ : TwoSampleStatistic,
      IsStrongGuard {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))} Ψ := by
  sorry
