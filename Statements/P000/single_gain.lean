/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P000, `lem:single`: deviation of `n 𝒦_inf` with a gain

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:single`] Let `Y_1, Y_2, …` be i.i.d. with law `ν` on `[0, 1]` and mean
`m`, `ν̂_n` the empirical distribution of `Y_1, …, Y_n`, and `k_n = ⌈2n log (n/(1-r))⌉ + 1`
(Definition `def:empkinf`). Let `0 ≤ r < m` and `η ≥ 0` with `2ηr ≤ m - r`. Then for every
`n ≥ 1` and `z ∈ ℝ`,
`P(n 𝒦_inf(ν̂_n, r) ≥ z) ≤ k_n e^(2(1+2η)) e^(-(1+2η)z) ≤ (4 + 2κ(r)) e^(2(1+2η)) n² e^(-(1+2η)z)`.

Differences of form with the paper:
* The variables are `Y : ℕ → Ω → ℝ` on a probability space `(Ω, P)`, indexed from `0`
  (`Y_1, …, Y_n` are `Y 0, …, Y (n - 1)`); "i.i.d. with law `ν` on `[0, 1]`" is
  `iIndepFun Y P`, `HasLaw (Y i) ν P` for every `i` and `ν ∈ Incognita.BatchedBandits.unitLaws`;
  `m = ∫ x, x ∂ν`.
* `ν̂_n` is written `(n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (Y i ω)`.
* `𝒦_inf(ν̂_n, r)` is `LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws ν̂_n r` (the
  primal formula, as in the other frozen statements of P000; equal to the paper's dual
  definition for a law on `[0, 1]` and `r ∈ [0, 1)`, Lemma `lem:primal`), an `ℝ≥0∞`; the event
  `n 𝒦_inf(ν̂_n, r) ≥ z` is `ENNReal.ofReal z ≤ n * 𝒦_inf(ν̂_n, r)`, the same event because
  `𝒦_inf(ν̂_n, r)` is finite (for `z ≤ 0` both are the whole space).
* The probability is `P {ω | …} : ℝ≥0∞` and the first bound is `ENNReal.ofReal` of the paper's;
  the second inequality, between real numbers, is stated as such. `κ(r) = log (1/(1-r))`, and
  `k_n` is `⌈2 n log (n/(1-r))⌉₊ + 1` (`Nat.ceil`, equal to the integer ceiling since
  `n / (1 - r) ≥ 1`). -/
theorem Incognita.Statements.P000.single_gain {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ν : MeasureTheory.Measure ℝ} (hν : ν ∈ Incognita.BatchedBandits.unitLaws)
    {Y : ℕ → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (Y i) ν P) {r η : ℝ} (hr0 : 0 ≤ r)
    (hrm : r < ∫ x, x ∂ν) (hη : 0 ≤ η) (hηr : 2 * η * r ≤ (∫ x, x ∂ν) - r)
    {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    P {ω | ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
          ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (Y i ω)) r} ≤
        ENNReal.ofReal ((⌈2 * n * Real.log (n / (1 - r))⌉₊ + 1 : ℕ) *
          Real.exp (2 * (1 + 2 * η)) * Real.exp (-(1 + 2 * η) * z)) ∧
      ((⌈2 * n * Real.log (n / (1 - r))⌉₊ + 1 : ℕ) : ℝ) *
          Real.exp (2 * (1 + 2 * η)) * Real.exp (-(1 + 2 * η) * z) ≤
        (4 + 2 * Real.log (1 / (1 - r))) * Real.exp (2 * (1 + 2 * η)) * n ^ 2 *
          Real.exp (-(1 + 2 * η) * z) := by
  sorry
