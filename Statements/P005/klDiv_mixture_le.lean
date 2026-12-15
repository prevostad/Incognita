/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # P005, `lem:mixkl`: divergence from a mixture

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:mixkl`] Let `P, Q, Q'` be laws and `θ ∈ (0, 1]` with `Q' ≥ θ Q` as
measures. Then `KL(P, Q') ≤ KL(P, Q) + log (1/θ)`.

Differences of form with the paper:
* A law is a probability measure on `ℝ`; `KL` is Mathlib's `klDiv`, in `ℝ≥0∞`
  (`+∞` without absolute continuity), and the real `log (1/θ) ≥ 0` enters through `ENNReal.ofReal`.
* `Q' ≥ θ Q` is `ENNReal.ofReal θ • Q ≤ Q'`, the order of measures. -/
theorem Incognita.Statements.P005.klDiv_mixture_le
    (P Q Q' : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P]
    [MeasureTheory.IsProbabilityMeasure Q] [MeasureTheory.IsProbabilityMeasure Q']
    {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) (hQ : ENNReal.ofReal θ • Q ≤ Q') :
    InformationTheory.klDiv P Q' ≤
      InformationTheory.klDiv P Q + ENNReal.ofReal (Real.log (1 / θ)) := by
  sorry
