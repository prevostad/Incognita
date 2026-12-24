/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:kinf-ber`(ii): `𝒦_inf(Ber(p), m) = kl(p, m)`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:kinf-ber`(ii)] If `0 < p < m < 1`, then `𝒦_inf(Ber(p), m) = kl(p, m)`.

Differences of form with the paper: `𝒦_inf(Q, μ)` is LMLExplore's `dInf unitLaws Q μ`, the infimum
of `KL(Q, Q')` over the laws `Q'` on `[0, 1]` of mean `> μ` (Definition `def:kinf`); `Ber(p)` is
Mathlib's `bernoulliMeasure 1 0 p` with `p` in the unit interval; `kl` is LMLExplore's `klBer`, in
`ℝ≥0∞`. -/
theorem Incognita.Statements.P012.kinf_bernoulli_eq_klBer {p : unitInterval} {m : ℝ}
    (hp : 0 < (p : ℝ)) (hpm : (p : ℝ) < m) (hm : m < 1) :
    LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) m = LMLExplore.klBer p m := by
  sorry
