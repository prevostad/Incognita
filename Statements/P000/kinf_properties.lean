/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf

/-! # P000, `lem:kinf`: properties of `𝒦_inf`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:kinf`(i)–(vi)] Let `G` be a distribution on `[0, 1]` with mean `p`, and
`μ ∈ [0, 1)`, `κ(μ) = log (1/(1-μ))`.
(i) `0 ≤ 𝒦_inf(G, μ) ≤ κ(μ)`, and `κ` is non-decreasing on `[0, 1)`.
(ii) If `p ≥ μ`, then `𝒦_inf(G, μ) = 0`.
(iii) `μ ↦ 𝒦_inf(G, μ)` is non-decreasing on `[0, 1)`.
(iv) If `p ≤ q < μ`, then `𝒦_inf(G, μ) ≥ (μ - q)² / 8`.
(v) If `0 < ε ≤ μ`, then `𝒦_inf(G, μ - ε) ≥ 𝒦_inf(G, μ) - ε / (1 - μ)`.
(vi) (scaling) If `λ ∈ [0, 1/(1-μ))`, `ϖ ∈ (0, 1]` and `y ∈ [0, 1]`, then
`log (1 - ϖ λ (y - μ)) ≥ log ϖ + log (1 - λ (y - μ))`.

Differences of form with the paper:
* `G` is a measure on `ℝ` in `Incognita.BatchedBandits.unitLaws`; `p` is `∫ x, x ∂G`. The level
  `μ ∈ [0, 1)` of the paper is quantified in each item (`μ ∈ Set.Ico 0 1`), so that (iii) can be
  stated as `MonotoneOn … (Set.Ico 0 1)`.
* `𝒦_inf(G, μ)` is `LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G μ`, the primal
  formula (the infimum of `KL(G, H)` over the laws `H` on `[0, 1]` of mean `> μ`), an `ℝ≥0∞`, as in
  the other frozen statements of P000. The paper defines `𝒦_inf` by the dual formula; for a law
  on `[0, 1]` and `μ ∈ [0, 1)` both are equal: [HT10, Theorem 8], recalled in Definition
  `def:kinf` (mean `> μ`), and Lemma `lem:primal` (frozen as `kinf_eq_iInf_klDiv`, mean `≥ μ`).
* The inequalities are written in `ℝ≥0∞`: in (i) `0 ≤ 𝒦_inf` is automatic and the upper bound is
  `≤ ENNReal.ofReal (κ(μ))` (which also says that `𝒦_inf(G, μ)` is finite); (iv) is
  `ENNReal.ofReal ((μ - q)² / 8) ≤ 𝒦_inf(G, μ)`; (v) is
  `𝒦_inf(G, μ) ≤ 𝒦_inf(G, μ - ε) + ENNReal.ofReal (ε / (1 - μ))`, equivalent to the paper's form
  because both divergences are finite by (i).
* (vi) does not involve `G`; it is stated for every `μ ∈ [0, 1)`, with `Real.log`. -/
theorem Incognita.Statements.P000.kinf_properties {G : MeasureTheory.Measure ℝ}
    (hG : G ∈ Incognita.BatchedBandits.unitLaws) :
    (∀ μ ∈ Set.Ico (0 : ℝ) 1,
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G μ ≤
          ENNReal.ofReal (Real.log (1 / (1 - μ)))) ∧
      MonotoneOn (fun μ : ℝ ↦ Real.log (1 / (1 - μ))) (Set.Ico 0 1) ∧
      (∀ μ ∈ Set.Ico (0 : ℝ) 1, μ ≤ ∫ x, x ∂G →
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G μ = 0) ∧
      MonotoneOn (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G) (Set.Ico 0 1) ∧
      (∀ μ ∈ Set.Ico (0 : ℝ) 1, ∀ q : ℝ, ∫ x, x ∂G ≤ q → q < μ →
        ENNReal.ofReal ((μ - q) ^ 2 / 8) ≤
          LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G μ) ∧
      (∀ μ ∈ Set.Ico (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ μ →
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G μ ≤
          LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G (μ - ε) +
            ENNReal.ofReal (ε / (1 - μ))) ∧
      (∀ μ ∈ Set.Ico (0 : ℝ) 1, ∀ lam ∈ Set.Ico (0 : ℝ) (1 / (1 - μ)),
        ∀ ϖ ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          Real.log ϖ + Real.log (1 - lam * (y - μ)) ≤ Real.log (1 - ϖ * lam * (y - μ))) := by
  sorry
