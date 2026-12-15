/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `cor:largegap`: location, scale and large gaps

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Corollary `cor:largegap`] Let `κ > 1` and `P ∈ 𝓗_κ` with mean `m`, standard
deviation `σ` and standardised law `P₀ = τ_{m,σ} P`. Then `𝒦(P, m + Δ) = 𝒦(P₀, Δ/σ)` for every
`Δ ∈ ℝ`, and `Δ ↦ 𝒦(P, m + Δ)` is continuous and non-decreasing on `ℝ`, equal to `0` on
`(-∞, 0]`, positive on `(0, ∞)`, with `lim_{Δ → ∞} 𝒦(P, m + Δ) = 𝒦_∞(κ)`.

Differences of form with the paper:
* `𝓗_κ` is `kurtosisLaws κ`; `m` and `σ` are binders with their definitions as hypotheses,
  `m = ∫ x, id x ∂P` and `σ = √(variance id P)`; `P₀ = τ_{m,σ} P` is
  `P.map (fun x ↦ (x - m) / σ)`.
* `𝒦` is LMLExplore's `dInf (kurtosisLaws κ)`, in `ℝ≥0∞` with its order topology; the real
  `𝒦_∞(κ)` (`kurtKinfInfty κ`) enters through `ENNReal.ofReal`. -/
theorem Incognita.Statements.P005.kinf_large_gap {κ : ℝ} (hκ : 1 < κ)
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.kurtosisLaws κ)
    {m σ : ℝ} (hm : m = ∫ x, id x ∂P) (hσ : σ = √(ProbabilityTheory.variance id P)) :
    (∀ Δ : ℝ, LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P (m + Δ) =
      LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
        (P.map fun x ↦ (x - m) / σ) (Δ / σ)) ∧
      Continuous (fun Δ ↦
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P (m + Δ)) ∧
      Monotone (fun Δ ↦
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P (m + Δ)) ∧
      (∀ Δ ≤ 0, LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P (m + Δ) =
        0) ∧
      (∀ Δ > 0, 0 < LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P
        (m + Δ)) ∧
      Filter.Tendsto (fun Δ ↦
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P (m + Δ))
        Filter.atTop (nhds (ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ))) := by
  sorry
