/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED

/-! # P004, `lem:optimizer`(c): the logarithm of the dual statistic at a maximiser

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:optimizer`(c)] Let `P ∈ 𝒮` and `m(P) < μ < 1`, `λ_max = 1/(1-μ)` and
`L(λ) = E_P log (1 - λ (X - μ))`. For every maximiser `λ⋆` of `L` on `[0, λ_max]`, the variable
`V = log (1 - λ⋆ (X - μ))`, for `X ∼ P`, satisfies `E e^{-V} ≤ 1`, is integrable, and
`E V = 𝒦_inf(P, μ)`.

Differences of form with the paper:
* `𝒮` is `semiBoundedLaws`, `m(P)` is `∫ x, id x ∂P`, `L` is `dualObjective P μ` (Definition
  `def:rate`), and a maximiser is any `λ⋆ ∈ [0, λ_max]` with `L(λ) ≤ L(λ⋆)` on `[0, λ_max]`.
* `V` is `Real.log (1 - λ⋆ (x - μ))`; `Real.log` differs from the paper's `log` only where the
  argument is `≤ 0`, a `P`-null set by `lem:optimizer`(b). `E e^{-V}` is a lower integral in
  `ℝ≥0∞`, `E V` a Bochner integral, and `𝒦_inf(P, μ)` (LMLExplore's `dInf semiBoundedLaws P μ`,
  finite by `lem:optimizer`(a)) enters through `ENNReal.toReal`. -/
theorem Incognita.Statements.P004.dual_log_integrable {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws) {μ : ℝ}
    (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) {lamStar : ℝ}
    (hmem : lamStar ∈ Set.Icc 0 (1 / (1 - μ)))
    (hmax : ∀ lam ∈ Set.Icc 0 (1 / (1 - μ)),
      Incognita.StochasticBandits.dualObjective P μ lam ≤
        Incognita.StochasticBandits.dualObjective P μ lamStar) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-Real.log (1 - lamStar * (x - μ)))) ∂P ≤ 1 ∧
      MeasureTheory.Integrable (fun x ↦ Real.log (1 - lamStar * (x - μ))) P ∧
      ∫ x, Real.log (1 - lamStar * (x - μ)) ∂P =
        (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ).toReal := by
  sorry
