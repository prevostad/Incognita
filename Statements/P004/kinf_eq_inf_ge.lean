/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded

/-! # P004, `lem:pa-assumptions`(c): `𝒦_inf` with the non-strict inequality over `ℳ_1`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:pa-assumptions`(c)] For every `Q ∈ 𝒮` and every `μ ∈ ℝ`,
`𝒦_inf(Q, μ) = inf {KL(Q, G) : G ∈ ℳ_1, m(G) ≥ μ}`.

Differences of form with the paper:
* `𝒮` is `semiBoundedLaws`, `ℳ_1 = 𝒮_1 \ {δ_1}` is `semiBoundedMomentLaws 1 \ {Measure.dirac 1}`,
  `m(G)` is `∫ x, id x ∂G`, `KL` is Mathlib's `InformationTheory.klDiv` (the relative entropy of
  LMLExplore's `dInf`), in `ℝ≥0∞`, and the infimum is `⨅` in `ℝ≥0∞` (`inf ∅ = ∞`).
* The lemma's standing hypotheses (a law `P ∈ ℳ_1` and its i.i.d. samples) concern its other
  items; (c) is stated for every `Q ∈ 𝒮`, as in the paper. -/
theorem Incognita.Statements.P004.kinf_eq_inf_ge {Q : MeasureTheory.Measure ℝ}
    (hQ : Q ∈ Incognita.StochasticBandits.semiBoundedLaws) (μ : ℝ) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws Q μ =
      ⨅ G ∈ {G | G ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 1 \
          {MeasureTheory.Measure.dirac 1} ∧ μ ≤ ∫ x, id x ∂G},
        InformationTheory.klDiv Q G := by
  sorry
