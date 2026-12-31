/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # P005, after `prop:regularity`: lower semicontinuity of `𝒦` fails at a Dirac mass

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`), which resolves the
statement correction SC3; its docstring gives the statement in words and every difference of form
with the paper. -/

@[expose] public section

/-- [INC-P005, Proposition `prop:regularity`, the paragraph "Failure at Dirac masses" that follows
it] The hypothesis that `P` is not a Dirac mass cannot be removed from (i). Let `κ ≥ 3` and
`P_n = 𝒩(0, n⁻²)`, `n ≥ 1`. Then every `P_n` is in `𝓗_κ`, has mean `0`, and
`𝒦(P_n, 0) = 𝒦^≥(P_n, 0) = 0`; `P_n → δ_0` weakly; and `𝒦(δ_0, 0) = 𝒦^≥(δ_0, 0) = 𝒦_∞(κ) > 0`. So
`liminf_n 𝒦(P_n, 0) < 𝒦(δ_0, 0)`.

Differences of form with the paper:
* The laws `P_n` are a sequence `P : ℕ → ProbabilityMeasure ℝ` with `P n = 𝒩(0, (n²)⁻¹)` for
  `n ≥ 1` (hypothesis `hP`; Mathlib's `gaussianReal` takes the variance, in `ℝ≥0`); `P 0` is any
  law, about which nothing is said, and which affects neither the limit nor the `liminf`.
* `P_n → δ_0` weakly is `Tendsto P atTop (𝓝 δ_0)` in Mathlib's `ProbabilityMeasure ℝ`, whose
  topology is the weak convergence of the paper.
* `𝒦` is LMLExplore's `dInf (kurtosisLaws κ)`, and `𝒦^≥(P, μ)` is written
  `⨅ Q ∈ {Q | Q ∈ kurtosisLaws κ ∧ μ ≤ ∫ x, id x ∂Q}, klDiv P Q`, both in `ℝ≥0∞`; the real `𝒦_∞(κ)`
  (`kurtKinfInfty κ`) enters through `ENNReal.ofReal`, and its positivity is a conjunct.
* The paper leaves two consequences to the reader, which are conjuncts here: the value of
  `𝒦^≥(δ_0, 0)` and the strict inequality between the `liminf` (in the complete lattice `[0, ∞]`)
  and `𝒦(δ_0, 0)`, which is the failure of (i) at `P = δ_0`, `μ_n = μ = 0`. -/
theorem Incognita.Statements.P005.kinf_lsc_fails_dirac {κ : ℝ} (hκ : 3 ≤ κ)
    {P : ℕ → MeasureTheory.ProbabilityMeasure ℝ}
    (hP : ∀ n : ℕ, 1 ≤ n → (P n : MeasureTheory.Measure ℝ) =
      ProbabilityTheory.gaussianReal 0 ((n : NNReal) ^ 2)⁻¹) :
    (∀ n : ℕ, 1 ≤ n →
        (P n : MeasureTheory.Measure ℝ) ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧
        ∫ x, id x ∂(P n : MeasureTheory.Measure ℝ) = 0 ∧
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
          (P n : MeasureTheory.Measure ℝ) 0 = 0 ∧
        ⨅ Q ∈ {Q | Q ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧ 0 ≤ ∫ x, id x ∂Q},
          InformationTheory.klDiv (P n : MeasureTheory.Measure ℝ) Q = 0) ∧
      Filter.Tendsto P Filter.atTop
        (nhds (⟨MeasureTheory.Measure.dirac 0, inferInstance⟩ :
          MeasureTheory.ProbabilityMeasure ℝ)) ∧
      LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
          (MeasureTheory.Measure.dirac 0) 0 =
        ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ) ∧
      ⨅ Q ∈ {Q | Q ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧ 0 ≤ ∫ x, id x ∂Q},
          InformationTheory.klDiv (MeasureTheory.Measure.dirac (0 : ℝ)) Q =
        ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ) ∧
      0 < Incognita.StochasticBandits.kurtKinfInfty κ ∧
      Filter.liminf (fun n ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
          (P n : MeasureTheory.Measure ℝ) 0) Filter.atTop <
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
          (MeasureTheory.Measure.dirac 0) 0 := by
  sorry
