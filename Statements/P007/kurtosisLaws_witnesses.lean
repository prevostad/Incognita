/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Models

/-! # P007, `lem:kurt`(iii): witnesses for the kurtosis model `𝓗_κ`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kurt`(iii)] Let `κ > 1`. Then `Ber(1 / 2) ∈ 𝓗_κ`, and
`𝒩(μ₀, v) ∈ 𝓗_κ` if and only if `κ ≥ 3`.

Differences of form with the paper:
* `𝓗_κ` is `Incognita.StochasticBandits.kurtosisLaws κ` (Definition `def:models`).
* `Ber(1 / 2)` is Mathlib's `bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one (1 / 2))`
  (parameter `1 / 2 ∈ [0, 1]`, written via `Set.projIcc` to keep tactic proofs out of the type).
* `𝒩(μ₀, v)` is Mathlib's `gaussianReal μ₀ v`, quantified over `μ₀ : ℝ` and `v : NNReal` with
  `0 < v` (Definition `def:models`). -/
theorem Incognita.Statements.P007.kurtosisLaws_witnesses {κ : ℝ} (hκ : 1 < κ) :
    ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one (1 / 2)) ∈
        Incognita.StochasticBandits.kurtosisLaws κ ∧
      ∀ (μ₀ : ℝ) (v : NNReal), 0 < v →
        (ProbabilityTheory.gaussianReal μ₀ v ∈ Incognita.StochasticBandits.kurtosisLaws κ ↔
          3 ≤ κ) := by
  sorry
