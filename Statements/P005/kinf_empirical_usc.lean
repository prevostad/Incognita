/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:index`(i), first claim: the empirical `𝒦` is upper semicontinuous, hence Borel

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:index`(i), the empirical information function] Let `κ > 1`, `n ≥ 1` and
`μ ∈ ℝ`. The map `(x_1, …, x_n) ↦ 𝒦((1/n) ∑_{i ≤ n} δ_{x_i}, μ)` is upper semicontinuous on `ℝⁿ`,
hence Borel.

Differences of form with the paper:
* `ℝⁿ` is `Fin n → ℝ` (product topology and Borel σ-algebra); the point `x_i` is `x (i - 1)`, and
  the empirical law is `(n : ℝ≥0∞)⁻¹ • ∑_i Measure.dirac (x i)`.
* `𝒦` is LMLExplore's `dInf (kurtosisLaws κ)`, in `ℝ≥0∞` with its order topology.
* The rest of the item (the index is a Borel function of the history, and the algorithm is well
  defined) is the frozen statement `Incognita.Statements.P005.klucbKurt_wellDefined`. -/
theorem Incognita.Statements.P005.kinf_empirical_usc {κ : ℝ} (hκ : 1 < κ) {n : ℕ} (hn : 1 ≤ n)
    (μ : ℝ) :
    UpperSemicontinuous (fun x : Fin n → ℝ ↦
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
          ((n : ENNReal)⁻¹ • ∑ i, MeasureTheory.Measure.dirac (x i)) μ) ∧
      Measurable (fun x : Fin n → ℝ ↦
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
          ((n : ENNReal)⁻¹ • ∑ i, MeasureTheory.Measure.dirac (x i)) μ) := by
  sorry
