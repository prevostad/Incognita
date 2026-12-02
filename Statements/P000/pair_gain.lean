/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P000, `lem:pair`: deviation of a pair with a gain

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:pair`] Let `Y_1, Y_2, …` be i.i.d. with law `ν` on `[0, 1]`,
`S_n = Y_1 + ⋯ + Y_n`, `ν̂_n` the empirical distribution of `Y_1, …, Y_n`,
`Φ_ν(θ, q) = E[e^(θ(Y_1 - q))]`, `Ψ_ν(θ, q) = E[(1 - Y_1) e^(θ(Y_1 - q))]` and
`k_n = ⌈2n log (n/(1-r))⌉ + 1` (Definition `def:empkinf`). Let `0 ≤ r < 1`, `q ∈ ℝ`, `θ ≥ 0` and
`η ≥ 0` with `e^(2ηκ(r)) Φ_ν(θ, q) ≤ 1` and `e^(2ηκ(r)) Ψ_ν(θ, q) ≤ 1 - r`. Then for all integers
`1 ≤ n ≤ n'` and every `z ∈ ℝ`,
`P(n 𝒦_inf(ν̂_n, r) ≥ z, S_(n') ≥ n' q) ≤ k_n e^(2(1+2η)) e^(-(1+2η)z)
  ≤ (4 + 2κ(r)) e^(2(1+2η)) n² e^(-(1+2η)z)`.

Differences of form with the paper:
* The variables, `ν̂_n`, `𝒦_inf` and the event `n 𝒦_inf(ν̂_n, r) ≥ z` are as in
  `Incognita.Statements.P000.single_gain`: `Y : ℕ → Ω → ℝ` indexed from `0`, `iIndepFun Y P`,
  `HasLaw (Y i) ν P`, `ν ∈ Incognita.BatchedBandits.unitLaws`,
  `ν̂_n = (n : ℝ≥0∞)⁻¹ • ∑_{i < n} δ_(Y i ω)`, `𝒦_inf` is
  `LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws` (equal to the paper's dual
  definition, Lemma `lem:primal`), and the event is `ENNReal.ofReal z ≤ n * 𝒦_inf(ν̂_n, r)`.
  `S_(n') = ∑ i ∈ Finset.range n', Y i ω`.
* `Φ_ν(θ, q)` and `Ψ_ν(θ, q)` are the integrals against `ν`; `κ(r) = log (1/(1-r))`; `k_n` is
  `⌈2 n log (n/(1-r))⌉₊ + 1`. The probability is `P {ω | …} : ℝ≥0∞` and the first bound is
  `ENNReal.ofReal` of the paper's; the second inequality is between real numbers. -/
theorem Incognita.Statements.P000.pair_gain {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ν : MeasureTheory.Measure ℝ} (hν : ν ∈ Incognita.BatchedBandits.unitLaws)
    {Y : ℕ → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (Y i) ν P) {r q θ η : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (hΦ : Real.exp (2 * η * Real.log (1 / (1 - r))) * ∫ y, Real.exp (θ * (y - q)) ∂ν ≤ 1)
    (hΨ : Real.exp (2 * η * Real.log (1 / (1 - r))) *
      ∫ y, (1 - y) * Real.exp (θ * (y - q)) ∂ν ≤ 1 - r)
    {n n' : ℕ} (hn : 1 ≤ n) (hnn' : n ≤ n') (z : ℝ) :
    P {ω | ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
          ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (Y i ω)) r ∧
        n' * q ≤ ∑ i ∈ Finset.range n', Y i ω} ≤
        ENNReal.ofReal ((⌈2 * n * Real.log (n / (1 - r))⌉₊ + 1 : ℕ) *
          Real.exp (2 * (1 + 2 * η)) * Real.exp (-(1 + 2 * η) * z)) ∧
      ((⌈2 * n * Real.log (n / (1 - r))⌉₊ + 1 : ℕ) : ℝ) *
          Real.exp (2 * (1 + 2 * η)) * Real.exp (-(1 + 2 * η) * z) ≤
        (4 + 2 * Real.log (1 / (1 - r))) * Real.exp (2 * (1 + 2 * η)) * n ^ 2 *
          Real.exp (-(1 + 2 * η) * z) := by
  sorry
