/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! # P012, `lem:chernoff`(i): the Chernoff coefficient does not depend on the dominating measure

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:chernoff`(i)] Let `P, Q ∈ 𝓜` (laws on `[0, 1]`) and `s ∈ [0, 1]`. For
every `σ`-finite measure `γ` dominating `P` and `Q`, with densities `f_P` and `f_Q`, the integral
of `f_P^{1-s} f_Q^s` over `{f_P > 0, f_Q > 0}` with respect to `γ` equals `e^{-Ch_s(P, Q)}`, and
this value is in `[0, 1]`.

Differences of form with the paper: `𝓜` is `unitLaws` (probability measures on `ℝ` carried by
`[0, 1]`). "`γ` dominates `P` and `Q` with densities `f_P`, `f_Q`" is written `P = γ.withDensity
f_P` and `Q = γ.withDensity f_Q` with measurable `f_P, f_Q : ℝ → ℝ≥0∞` (every density of `P` with
respect to `γ` is one; domination follows). The integral is a lower integral in `ℝ≥0∞`,
`x ^ (1 - s)` the real power of `ℝ≥0∞` (as in `chernoffCoeff`). `Ch_s(P, Q)` is
`chernoffCoeff s P Q ∈ [0, ∞]` and `e^{-Ch}` is Mathlib's `EReal.exp` of `-Ch` seen in `EReal`, so
that `e^{-∞} = 0`; "`∈ [0, 1]`" is `≤ 1` (values in `ℝ≥0∞` are nonnegative). -/
theorem Incognita.Statements.P012.chernoff_lintegral_eq_exp {P Q : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.BatchedBandits.unitLaws) (hQ : Q ∈ Incognita.BatchedBandits.unitLaws)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (γ : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite γ] {fP fQ : ℝ → ENNReal}
    (hfP : Measurable fP) (hfQ : Measurable fQ)
    (hPγ : P = γ.withDensity fP) (hQγ : Q = γ.withDensity fQ) :
    (∫⁻ y in {y | 0 < fP y ∧ 0 < fQ y}, fP y ^ (1 - s) * fQ y ^ s ∂γ) =
        EReal.exp (-(Incognita.BatchedBandits.chernoffCoeff s P Q : EReal)) ∧
      EReal.exp (-(Incognita.BatchedBandits.chernoffCoeff s P Q : EReal)) ≤ 1 := by
  sorry
