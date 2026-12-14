/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded

/-! # P007, `lem:semi`(i): finiteness and upper bound for `𝒦_inf` on semi-bounded laws

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:semi`(i)] Let `P ∈ 𝒮` and `μ ∈ ℝ`. Then `𝒦_inf(P, μ; 𝒮) = +∞` if and
only if `μ ≥ 1`; if `m(P) ≤ μ < 1`, then `𝒦_inf(P, μ; 𝒮) ≤ log ((1 - m(P)) / (1 - μ))`.

Differences of form with the paper:
* `𝒮` is `Incognita.StochasticBandits.semiBoundedLaws`, `m(P)` is `∫ x, id x ∂P`, and
  `𝒦_inf(P, μ; 𝒮)` is LMLExplore's `dInf semiBoundedLaws P μ` in `ℝ≥0∞`.
* The nonnegative real upper bound is embedded via `ENNReal.ofReal`. The unused `ε` and `B` of
  the lemma's preamble are omitted. -/
theorem Incognita.Statements.P007.kinf_semiBounded {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws) (μ : ℝ) :
    (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ = ⊤ ↔ 1 ≤ μ) ∧
      (∫ x, id x ∂P ≤ μ → μ < 1 →
        LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ ≤
          ENNReal.ofReal (Real.log ((1 - ∫ x, id x ∂P) / (1 - μ)))) := by
  sorry
