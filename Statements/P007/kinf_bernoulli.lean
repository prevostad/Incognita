/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import LMLExplore.Bandits.LaiRobbins

/-! # P007, `lem:kinf-unit`(ii): `𝒦_inf` on Bernoulli laws over `𝒫[0, 1]` and `ℬ`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kinf-unit`(ii)] If `p ∈ [0, 1]` and `p ≤ μ < 1`, then
`𝒦_inf(Ber(p), μ; 𝒫[0, 1]) = 𝒦_inf(Ber(p), μ; ℬ) = kl(p, μ)`.

Differences of form with the paper:
* `Ber(p) = (1 - p) δ_0 + p δ_1` is Mathlib's `bernoulliMeasure (1 : ℝ) 0 p` for `p : unitInterval`
  (automatically in `𝒫[0, 1]`), and `ℬ` is `Set.range fun q : unitInterval ↦ bernoulliMeasure 1 0 q`
  (as in LMLExplore's `dInf_range_bernoulliMeasure`).
* `𝒫[0, 1]` is `Incognita.BatchedBandits.unitLaws`, `𝒦_inf` is LMLExplore's `dInf`, and `kl` is
  LMLExplore's `klBer`, all in `ℝ≥0∞`.
* The chained equality is written as the conjunction of the two equalities to `klBer p μ`. -/
theorem Incognita.Statements.P007.kinf_bernoulli {p : unitInterval} {μ : ℝ} (hpμ : (p : ℝ) ≤ μ)
    (hμ : μ < 1) :
    LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) μ = LMLExplore.klBer p μ ∧
      LMLExplore.Bandits.dInf
        (Set.range fun q : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q)
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) μ = LMLExplore.klBer p μ := by
  sorry
