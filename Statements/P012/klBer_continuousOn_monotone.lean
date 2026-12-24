/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:kinf-ber`(i): `kl(p', ·)` on `(0, 1)`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:kinf-ber`(i)] For every `p' ∈ (0, 1)`, the function `q ↦ kl(p', q)` is
continuous on `(0, 1)`, non-increasing on `(0, p']` and non-decreasing on `[p', 1)`.

Differences of form with the paper: `kl(p, q)` is LMLExplore's `klBer p q`, the divergence between
the Bernoulli laws of means `p` and `q` (arguments clamped to `[0, 1]`, which changes nothing here),
with values in `ℝ≥0∞`; it is finite for `q ∈ (0, 1)`, so continuity and monotonicity are those of
the paper's real function. -/
theorem Incognita.Statements.P012.klBer_continuousOn_monotone {p' : ℝ}
    (hp' : p' ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (LMLExplore.klBer p') (Set.Ioo 0 1) ∧
      AntitoneOn (LMLExplore.klBer p') (Set.Ioc 0 p') ∧
      MonotoneOn (LMLExplore.klBer p') (Set.Ico p' 1) := by
  sorry
