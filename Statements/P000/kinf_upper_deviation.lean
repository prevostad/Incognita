/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P000, `lem:upperdev`: upper deviation of the empirical `𝒦_inf`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:upperdev`] Let `Y_1, Y_2, …` be i.i.d. with law `ν` on `[0, 1]` and
`ν̂_n` the empirical distribution of `Y_1, …, Y_n`. Let `μ ∈ [0, 1)`, `ε' > 0`,
`R' = κ(μ) - log (1 - e^(-ε'/4))`, `ρ' = ε'² / (2R'²)` (as in Lemma `lem:lowerdev`),
`ϖ = e^(-ε'/4)` and `n_g = ⌈8 / (ε'(1 - ϖ)(1 - μ))⌉ + 1`. Then for every `n ≥ 1`,
`P(𝒦_inf(ν̂_n, μ) ≥ 𝒦_inf(ν, μ) + ε') ≤ n_g e^(-ρ'n)`.

Differences of form with the paper:
* The variables, `ν̂_n` and `𝒦_inf` are as in
  `Incognita.Statements.P000.kinf_lower_deviation`: `Y : ℕ → Ω → ℝ` indexed from `0`,
  `iIndepFun Y P`, `HasLaw (Y i) ν P`, `ν ∈ Incognita.BatchedBandits.unitLaws`,
  `ν̂_n = (n : ℝ≥0∞)⁻¹ • ∑_{i < n} δ_(Y i ω)`, and `𝒦_inf` is
  `LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws` (equal to the paper's dual
  definition, Lemma `lem:primal`), an `ℝ≥0∞`. The event is written
  `𝒦_inf(ν, μ) + ENNReal.ofReal ε' ≤ 𝒦_inf(ν̂_n, μ)`, the same event because both divergences are
  finite.
* `κ(μ) = log (1/(1-μ))`; `ϖ`, `R'` and `ρ'` are written out, and `n_g` is
  `⌈8 / (ε' (1 - ϖ)(1 - μ))⌉₊ + 1` (`Nat.ceil`, equal to the integer ceiling of a positive number).
  The probability is `P {ω | …} : ℝ≥0∞` and the bound is `ENNReal.ofReal` of the paper's. -/
theorem Incognita.Statements.P000.kinf_upper_deviation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ν : MeasureTheory.Measure ℝ} (hν : ν ∈ Incognita.BatchedBandits.unitLaws)
    {Y : ℕ → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (Y i) ν P) {μ ε' : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hε' : 0 < ε') {n : ℕ} (hn : 1 ≤ n) :
    P {ω | LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws ν μ + ENNReal.ofReal ε' ≤
          LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (Y i ω)) μ} ≤
      ENNReal.ofReal ((⌈8 / (ε' * (1 - Real.exp (-(ε' / 4))) * (1 - μ))⌉₊ + 1 : ℕ) *
        Real.exp (-(ε' ^ 2 / (2 * (Real.log (1 / (1 - μ)) -
          Real.log (1 - Real.exp (-(ε' / 4)))) ^ 2) * n))) := by
  sorry
