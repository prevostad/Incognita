/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED

/-! # P004, `lem:optimizer`(b): the first-order condition at a dual maximiser

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:optimizer`(b)] Let `P ∈ 𝒮` and `m(P) < μ < 1`, `λ_max = 1/(1-μ)` and
`L(λ) = E_P log (1 - λ (X - μ))`. Every maximiser `λ⋆` of `L` on `[0, λ_max]` satisfies `λ⋆ > 0`
and `E_P[1/(1 - λ⋆ (X - μ))] ≤ 1`, with `1/0 = +∞`; in particular `1 - λ⋆ (X - μ) > 0` almost
surely. If `λ⋆ < λ_max`, the expectation equals `1`.

Differences of form with the paper:
* `𝒮` is `semiBoundedLaws`, `m(P)` is `∫ x, id x ∂P`, and `L` is `dualObjective P μ` (Definition
  `def:rate`, the decision 6 of `blueprint.md`); a maximiser is any `λ⋆ ∈ [0, λ_max]` with
  `L(λ) ≤ L(λ⋆)` for every `λ ∈ [0, λ_max]` (not only `dualMaximiser P μ`).
* The expectation is the lower integral, in `ℝ≥0∞`, of `(ENNReal.ofReal (1 - λ⋆ (x - μ)))⁻¹`:
  the inverse in `ℝ≥0∞` gives `1/0 = +∞`, as in the paper (the value at a negative argument,
  also `+∞`, concerns a `P`-null set since `P((-∞, 1]) = 1`). -/
theorem Incognita.Statements.P004.dual_maximiser {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws) {μ : ℝ}
    (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) {lamStar : ℝ}
    (hmem : lamStar ∈ Set.Icc 0 (1 / (1 - μ)))
    (hmax : ∀ lam ∈ Set.Icc 0 (1 / (1 - μ)),
      Incognita.StochasticBandits.dualObjective P μ lam ≤
        Incognita.StochasticBandits.dualObjective P μ lamStar) :
    0 < lamStar ∧
      ∫⁻ x, (ENNReal.ofReal (1 - lamStar * (x - μ)))⁻¹ ∂P ≤ 1 ∧
      (∀ᵐ x ∂P, 0 < 1 - lamStar * (x - μ)) ∧
      (lamStar < 1 / (1 - μ) → ∫⁻ x, (ENNReal.ofReal (1 - lamStar * (x - μ)))⁻¹ ∂P = 1) := by
  sorry
