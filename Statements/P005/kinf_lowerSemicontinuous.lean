/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # P005, `prop:regularity`(i): lower semicontinuity of `𝒦` at a law that is not a Dirac mass

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Proposition `prop:regularity`(i)] Let `κ > 1`, let `P` be a law with `∫ x⁴ dP < ∞`
that is not a Dirac mass, and let `μ ∈ ℝ`. For every sequence `(P_n, μ_n)` with `P_n → P` weakly
and `μ_n → μ`, `liminf_n 𝒦(P_n, μ_n) ≥ 𝒦(P, μ)`.

Differences of form with the paper:
* The laws `P` and `P_n` are elements of Mathlib's `ProbabilityMeasure ℝ`, whose topology is the
  weak convergence of the paper (convergence of `∫ f` for every bounded continuous `f`); `P_n → P`
  weakly is `Tendsto P_seq atTop (𝓝 P)`. The sequences are indexed by `ℕ`.
* `∫ x⁴ dP < ∞` is `Integrable (fun x ↦ x ^ 4) P`; "not a Dirac mass" is `P ≠ δ_x` for every `x`.
* `𝒦` is LMLExplore's `dInf (kurtosisLaws κ)`, in `ℝ≥0∞`, and the `liminf` is `Filter.liminf` in
  the complete lattice `[0, ∞]`. -/
theorem Incognita.Statements.P005.kinf_lowerSemicontinuous {κ : ℝ} (hκ : 1 < κ)
    {P : MeasureTheory.ProbabilityMeasure ℝ}
    (hP4 : MeasureTheory.Integrable (fun x ↦ x ^ 4) (P : MeasureTheory.Measure ℝ))
    (hPdirac : ∀ x : ℝ, (P : MeasureTheory.Measure ℝ) ≠ MeasureTheory.Measure.dirac x) (μ : ℝ)
    {Pseq : ℕ → MeasureTheory.ProbabilityMeasure ℝ} {μseq : ℕ → ℝ}
    (hPseq : Filter.Tendsto Pseq Filter.atTop (nhds P))
    (hμseq : Filter.Tendsto μseq Filter.atTop (nhds μ)) :
    LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
        (P : MeasureTheory.Measure ℝ) μ ≤
      Filter.liminf (fun n ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
        (Pseq n : MeasureTheory.Measure ℝ) (μseq n)) Filter.atTop := by
  sorry
