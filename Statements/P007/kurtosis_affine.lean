/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Models

/-! # P007, `lem:kurt`(ii): affine invariance of kurtosis, `𝓗_κ` and `𝒦_inf(·, ·; 𝓗_κ)`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kurt`(ii)] Let `κ > 1`, `c ∈ ℝ`, `b > 0` and `φ(x) := c + b x`. Every
law `P` with `∫ x⁴ dP < ∞` and `σ²(P) > 0` has `kurt(φ_# P) = kurt(P)`; for every law `P`,
`φ_# P ∈ 𝓗_κ` if and only if `P ∈ 𝓗_κ`; and `𝒦_inf(φ_# P, φ(μ); 𝓗_κ) = 𝒦_inf(P, μ; 𝓗_κ)` for
every law `P` and every `μ ∈ ℝ`.

Differences of form with the paper:
* A law is a probability measure `P` on `ℝ`, pushforward `φ_# P` is `P.map φ`, `kurt` and `𝓗_κ`
  are `Incognita.StochasticBandits.kurtosis` and `kurtosisLaws κ` (Definition `def:models`), and
  `𝒦_inf` is LMLExplore's `dInf` in `ℝ≥0∞`. -/
theorem Incognita.Statements.P007.kurtosis_affine {κ : ℝ} (hκ : 1 < κ) (c : ℝ) {b : ℝ}
    (hb : 0 < b) {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P] :
    let φ : ℝ → ℝ := fun x ↦ c + b * x
    (MeasureTheory.Integrable (fun x ↦ x ^ 4) P → 0 < ProbabilityTheory.variance id P →
      Incognita.StochasticBandits.kurtosis (P.map φ) = Incognita.StochasticBandits.kurtosis P) ∧
      (P.map φ ∈ Incognita.StochasticBandits.kurtosisLaws κ ↔
        P ∈ Incognita.StochasticBandits.kurtosisLaws κ) ∧
      ∀ μ : ℝ,
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (P.map φ) (φ μ) =
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ := by
  sorry
