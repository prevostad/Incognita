/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded

/-! # P004, `lem:dualfacts`(c), measurability: the empirical `𝒦_inf` is Borel

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:dualfacts`(c), measurability] Let `s ≥ 1`. For every `μ ∈ ℝ`, the map
`x_{1:s} ↦ 𝒦_inf(P̂[x_{1:s}], μ)` is Borel on `(-∞, 1]^s`.

Differences of form with the paper:
* `(-∞, 1]^s` is the subtype `{x : Fin s → ℝ // ∀ l, x l ≤ 1}` of `ℝ^s` with the induced
  σ-algebra (the trace of the Borel σ-algebra of `ℝ^s`); the point `x_l` is `x (l - 1)`.
* The empirical law `P̂[x_{1:s}]` is `(s : ℝ≥0∞)⁻¹ • ∑_l Measure.dirac (x l)` (Definition
  `def:kinf`), and `𝒦_inf` is LMLExplore's `dInf semiBoundedLaws`, in `ℝ≥0∞`. -/
theorem Incognita.Statements.P004.kinf_empirical_measurable {s : ℕ} (hs : 1 ≤ s) (μ : ℝ) :
    Measurable fun x : {x : Fin s → ℝ // ∀ l, x l ≤ 1} ↦
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
        ((s : ENNReal)⁻¹ • ∑ l, MeasureTheory.Measure.dirac (x.1 l)) μ := by
  sorry
