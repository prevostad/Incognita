/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded

/-! # P004, `lem:dualfacts`(c), the identity: the empirical dual formula

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:dualfacts`(c), the identity] Let `μ < 1`, `s ≥ 1` and
`x_1, …, x_s ≤ 1`. Then
`exp(s 𝒦_inf(P̂[x_{1:s}], μ)) = max_{0 ≤ λ ≤ 1/(1-μ)} ∏_{l=1}^s (1 - λ (x_l - μ))`.

Differences of form with the paper:
* The points are the first `s` terms `x 0, …, x (s - 1)` of a sequence `x : ℕ → ℝ` (the paper's
  `x_1, …, x_s`), and their empirical law `P̂[x_{1:s}]` is
  `(s : ℝ≥0∞)⁻¹ • ∑_{l < s} Measure.dirac (x l)` (Definition `def:kinf`), as in `devWeight`.
* `𝒦_inf` is LMLExplore's `dInf semiBoundedLaws`, in `ℝ≥0∞`. The identity is written as: this
  divergence is finite (the right-hand side is a real number, so the paper's identity implies it),
  and `exp(s 𝒦_inf(P̂[x_{1:s}], μ))`, through `ENNReal.toReal`, is the greatest value of the product
  on `[0, 1/(1-μ)]` (`IsGreatest` of the image: the maximum exists and equals it). -/
theorem Incognita.Statements.P004.kinf_empirical_dual {μ : ℝ} (hμ : μ < 1) {s : ℕ} (hs : 1 ≤ s)
    {x : ℕ → ℝ} (hx : ∀ l < s, x l ≤ 1) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
        ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (x l)) μ ≠ ⊤ ∧
      IsGreatest
        ((fun lam : ℝ ↦ ∏ l ∈ Finset.range s, (1 - lam * (x l - μ))) '' Set.Icc 0 (1 / (1 - μ)))
        (Real.exp (s * (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
          ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (x l))
            μ).toReal)) := by
  sorry
