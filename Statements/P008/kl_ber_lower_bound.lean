/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # P008, `lem:kl`: lower bound on the Bernoulli divergence

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open scoped ENNReal

namespace Incognita.Statements.P008

/-- [INC-P008, Lemma `lem:kl`] For all `p, q ∈ [0, 1]`,
`kl(p, q) ≥ (1 - p) ln(1 / (1 - q)) - ln 2`, with `ln(1 / 0) := ∞` and `0 · ∞ := 0`.

Differences of form with the paper:
* `kl(p, q)` is LMLExplore's `LMLExplore.klBer p q` in `ℝ≥0∞`, cast to `EReal`.
* The inequality is stated in `EReal` (the left-hand side can be as low as `-ln 2`):
  `ln(1 / (1 - q))` is Mathlib's `ENNReal.log (ENNReal.ofReal (1 - q))⁻¹`, which equals `⊤` when
  `q = 1` and `Real.log (1 / (1 - q))` when `q < 1`; multiplication in `EReal` satisfies
  `0 * ⊤ = 0`, matching the paper's conventions. -/
theorem kl_ber_lower_bound {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    ((ENNReal.ofReal (1 - p) : ℝ≥0∞) : EReal) * ENNReal.log (ENNReal.ofReal (1 - q))⁻¹ -
      (Real.log 2 : EReal) ≤ (LMLExplore.klBer p q : EReal) := by
  sorry

end Incognita.Statements.P008
