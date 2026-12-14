/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli

/-! # P007, `lem:kl`: basic properties of the Bernoulli divergence `kl`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kl`] Let `p ∈ [0, 1)`. The map `q ↦ kl(p, q)` is finite, continuous and
nondecreasing on `[p, 1)`, with `kl(p, p) = 0`, and `kl(p, q) > 0` for `q ∈ (p, 1]`.

Differences of form with the paper:
* `kl(p, q)` is LMLExplore's `klBer p q` in `ℝ≥0∞` (arguments clamped to `[0, 1]`, which changes
  nothing on `[0, 1]`, with `klBer p 1 = ⊤` for `p < 1`).
* Finiteness on `[p, 1)` is `klBer p q ≠ ⊤`; continuity and monotonicity on `[p, 1)` are in the
  topology and order of `ℝ≥0∞`, which agree with those of `ℝ` on the finite values. -/
theorem Incognita.Statements.P007.klBer_basic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (∀ q ∈ Set.Ico p 1, LMLExplore.klBer p q ≠ ⊤) ∧
      ContinuousOn (LMLExplore.klBer p) (Set.Ico p 1) ∧
      MonotoneOn (LMLExplore.klBer p) (Set.Ico p 1) ∧
      LMLExplore.klBer p p = 0 ∧
      ∀ q ∈ Set.Ioc p 1, 0 < LMLExplore.klBer p q := by
  sorry
