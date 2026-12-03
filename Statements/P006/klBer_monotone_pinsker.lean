/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli

/-! # P006, `lem:kl`: monotonicity, continuity and Pinsker's inequality for `kl`

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Lemma `lem:kl`] Let `p ∈ [0, 1)`. Then `q ↦ kl(p, q)` is nondecreasing on `[p, 1]`
and continuous on `[p, 1)`, with `kl(p, p) = 0`, and `kl(p, q) ≥ 2 (q - p)²` for every
`q ∈ [p, 1]`.

Differences of form with the paper:
* `kl(p, q)` is LMLExplore's `klBer p q`, the relative entropy between the Bernoulli laws on
  `{0, 1}` of means `p` and `q` (arguments clamped to `[0, 1]`, which changes nothing for
  `p, q ∈ [0, 1]`), with values in `ℝ≥0∞` (`kl(p, 1) = ∞` for `p < 1`, as in the paper).
  Monotonicity and continuity are for the order and the topology of `ℝ≥0∞`; on `[p, 1)` the values
  are finite, so continuity there is the paper's continuity of a real function.
* The real number `2 (q - p)² ≥ 0` is compared with `kl(p, q)` through `ENNReal.ofReal`. -/
theorem Incognita.Statements.P006.klBer_monotone_pinsker {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    MonotoneOn (LMLExplore.klBer p) (Set.Icc p 1) ∧
      ContinuousOn (LMLExplore.klBer p) (Set.Ico p 1) ∧
      LMLExplore.klBer p p = 0 ∧
      ∀ q ∈ Set.Icc p 1, ENNReal.ofReal (2 * (q - p) ^ 2) ≤ LMLExplore.klBer p q := by
  sorry
