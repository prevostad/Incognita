/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # P003, lem:kl-neg: negative part of the log-likelihood ratio

[INC-P003, Lemma (lem:kl-neg)]. For probability measures `P ≪ Q` with `r := dP/dQ`,
`∫ (log r)⁻ dP ≤ 1/e`, so the integral defining `KL(P, Q)` exists in `[0, ∞]`.

Differences of form with the paper:

* `P` and `Q` are probability measures on an arbitrary measurable space `Ω` (the paper's
  `def:laws`);
* `log r` is Mathlib's `llr P Q` (which agrees `P`-almost everywhere with `log (dP/dQ)` since
  `P ≪ Q`);
* the positive and negative parts `(log r)⁺` and `(log r)⁻` are `max (llr P Q x) 0` and
  `max (-llr P Q x) 0`, integrated in `ℝ≥0∞` via `ENNReal.ofReal`;
* "the integral defining `KL(P, Q)` exists in `[0, ∞]`" is stated as: the negative-part integral
  is at most `1 / e` (hence finite) and at most the positive-part integral, and the difference of
  the two integrals in `ℝ≥0∞` equals Mathlib's `klDiv P Q` (as noted after `def:laws`).
-/

@[expose] public section

open MeasureTheory InformationTheory

open scoped ENNReal

namespace Incognita.Statements.P003

/-- [INC-P003, lem:kl-neg] For probability measures `P ≪ Q`, the negative part of the
log-likelihood ratio has `P`-integral at most `1 / e`, is bounded by the `P`-integral of the
positive part, and the difference of the two integrals equals `klDiv P Q` in `[0, ∞]`. -/
theorem kl_neg {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    ∫⁻ x, ENNReal.ofReal (max (-llr P Q x) 0) ∂P ≤ ENNReal.ofReal (1 / Real.exp 1) ∧
      ∫⁻ x, ENNReal.ofReal (max (-llr P Q x) 0) ∂P ≤
        ∫⁻ x, ENNReal.ofReal (max (llr P Q x) 0) ∂P ∧
      (∫⁻ x, ENNReal.ofReal (max (llr P Q x) 0) ∂P) -
        (∫⁻ x, ENNReal.ofReal (max (-llr P Q x) 0) ∂P) = klDiv P Q := by
  sorry

end Incognita.Statements.P003
