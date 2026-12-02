/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf

/-! # P000, `lem:primal`: the primal formula of `𝒦_inf`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:primal`] For every distribution `G` on `[0, 1]` and every
`μ ∈ [0, 1)`, `𝒦_inf(G, μ) = inf {KL(G, H) : H distribution on [0, 1], E_H[X] ≥ μ}`.

Differences of form with the paper:
* A distribution on `[0, 1]` is a measure `G` on `ℝ` in `Incognita.BatchedBandits.unitLaws` (a
  probability measure giving full mass to `[0, 1]`); `E_H[X]` is `∫ x, x ∂H`.
* `𝒦_inf(G, μ)` is written with the paper's definition (Definition `def:kinf`), the dual formula
  `sup_{λ ∈ [0, 1/(1-μ))} E_G[log (1 - λ (X - μ))]`, as an `ℝ≥0∞`-valued supremum of
  `ENNReal.ofReal` of the integrals. This is the paper's real supremum: the value at `λ = 0` is `0`,
  so the supremum is nonnegative and `ENNReal.ofReal` commutes with it; the integrands are bounded
  on `[0, 1]` for `λ ∈ [0, 1/(1-μ))`, so the integrals are not junk values.
* `KL(G, H)` is Mathlib's `InformationTheory.klDiv G H` (`∞` when `G` is not absolutely
  continuous with respect to `H`), and the infimum is over the `H` of `unitLaws` with
  `μ ≤ ∫ x, x ∂H` (the paper's `E_H[X] ≥ μ`, not the strict inequality of LMLExplore's `dInf`). -/
theorem Incognita.Statements.P000.kinf_eq_iInf_klDiv {G : MeasureTheory.Measure ℝ}
    (hG : G ∈ Incognita.BatchedBandits.unitLaws) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ⨆ lam ∈ Set.Ico (0 : ℝ) (1 / (1 - μ)),
        ENNReal.ofReal (∫ x, Real.log (1 - lam * (x - μ)) ∂G) =
      ⨅ H ∈ {H : MeasureTheory.Measure ℝ |
          H ∈ Incognita.BatchedBandits.unitLaws ∧ μ ≤ ∫ x, x ∂H},
        InformationTheory.klDiv G H := by
  sorry
