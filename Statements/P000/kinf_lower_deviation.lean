/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P000, `lem:lowerdev`: lower deviation of the empirical `𝒦_inf`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:lowerdev`] Let `Y_1, Y_2, …` be i.i.d. with law `ν` on `[0, 1]` and
`ν̂_N` the empirical distribution of `Y_1, …, Y_N`. Let `μ ∈ [0, 1)`, `ε' > 0`,
`R' = κ(μ) - log (1 - e^(-ε'/4))` and `ρ' = ε'² / (2R'²)`. Then for every `N ≥ 1`,
`P(𝒦_inf(ν̂_N, μ) ≤ 𝒦_inf(ν, μ) - ε') ≤ e^(-ρ'N)`.

Differences of form with the paper:
* The variables are `Y : ℕ → Ω → ℝ` on a probability space `(Ω, P)`, indexed from `0`;
  "i.i.d. with law `ν` on `[0, 1]`" (Definition `def:empkinf`) is `iIndepFun Y P`,
  `HasLaw (Y i) ν P` for every `i` and `ν ∈ Incognita.BatchedBandits.unitLaws`;
  `ν̂_N = (N : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range N, Measure.dirac (Y i ω)`.
* `𝒦_inf(·, μ)` is `LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws · μ` (the primal
  formula, as in the other frozen statements of P000; equal to the paper's dual definition for a
  law on `[0, 1]` and `μ ∈ [0, 1)`, Lemma `lem:primal`), an `ℝ≥0∞`. The event
  `𝒦_inf(ν̂_N, μ) ≤ 𝒦_inf(ν, μ) - ε'` is written `𝒦_inf(ν̂_N, μ) + ENNReal.ofReal ε' ≤ 𝒦_inf(ν, μ)`,
  the same event because both divergences are finite.
* `κ(μ) = log (1/(1-μ))`; `R'` and `ρ'` are written out. The probability is `P {ω | …} : ℝ≥0∞`
  and the bound is `ENNReal.ofReal` of the paper's. -/
theorem Incognita.Statements.P000.kinf_lower_deviation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ν : MeasureTheory.Measure ℝ} (hν : ν ∈ Incognita.BatchedBandits.unitLaws)
    {Y : ℕ → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (Y i) ν P) {μ ε' : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hε' : 0 < ε') {N : ℕ} (hN : 1 ≤ N) :
    P {ω | LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
          ((N : ENNReal)⁻¹ • ∑ i ∈ Finset.range N, MeasureTheory.Measure.dirac (Y i ω)) μ +
            ENNReal.ofReal ε' ≤ LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws ν μ} ≤
      ENNReal.ofReal (Real.exp (-(ε' ^ 2 / (2 * (Real.log (1 / (1 - μ)) -
        Real.log (1 - Real.exp (-(ε' / 4)))) ^ 2) * N))) := by
  sorry
