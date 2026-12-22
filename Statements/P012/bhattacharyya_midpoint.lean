/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! # P012, `lem:midpoint`: the Bhattacharyya midpoint

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:midpoint`] Let `P, Q ∈ 𝓜` (laws on `[0, 1]`) with `KL(P, Q) < ∞`, with
densities `p, q` with respect to `P + Q`, and let `Z = ∫ √(p q) d(P + Q)`. Then
`Z = e^{-Ch_{1/2}(P, Q)} ∈ (0, 1]`, and the law `H` of density `√(p q) / Z` with respect to `P + Q`
satisfies
* (i) `KL(H, P) < ∞`, `KL(H, Q) < ∞` and `KL(H, P) + KL(H, Q) = 2 Ch_{1/2}(P, Q)`;
* (ii) `KL(P, Q) = 2 KL(P, H) + 2 Ch_{1/2}(P, Q)`; hence `2 Ch_{1/2}(P, Q) ≤ KL(P, Q)`, with
  equality if and only if `P = H`, that is, if and only if `q = Z² p` `(P + Q)`-almost everywhere
  on `{p > 0}`.

Differences of form with the paper: `𝓜` is `unitLaws`; the densities are any measurable
`p, q : ℝ → ℝ≥0∞` with `P = (P + Q).withDensity p` and `Q = (P + Q).withDensity q`, as in
`Incognita.Statements.P012.chernoff_lintegral_eq_exp`. `Z` and `H` are variables given by their
defining equations; `Z` is a lower integral in `ℝ≥0∞`, `√(p q)` is the power `1/2` of `ℝ≥0∞`, and
`e^{-Ch}` is `EReal.exp`. "The law `H`" is the claim that `H` is a probability measure. The
identities are in `ℝ≥0∞` -/
theorem Incognita.Statements.P012.bhattacharyya_midpoint {P Q : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.BatchedBandits.unitLaws) (hQ : Q ∈ Incognita.BatchedBandits.unitLaws)
    (hPQ : InformationTheory.klDiv P Q ≠ ⊤) {p q : ℝ → ENNReal} (hp : Measurable p)
    (hq : Measurable q) (hPp : P = (P + Q).withDensity p) (hQq : Q = (P + Q).withDensity q)
    {Z : ENNReal} (hZ : Z = ∫⁻ y, (p y * q y) ^ (1 / 2 : ℝ) ∂(P + Q))
    {H : MeasureTheory.Measure ℝ}
    (hH : H = (P + Q).withDensity fun y ↦ (p y * q y) ^ (1 / 2 : ℝ) / Z) :
    (Z = EReal.exp (-(Incognita.BatchedBandits.chernoffCoeff (1 / 2) P Q : EReal)) ∧ 0 < Z ∧
      Z ≤ 1 ∧ MeasureTheory.IsProbabilityMeasure H) ∧
    -- (i)
    (InformationTheory.klDiv H P ≠ ⊤ ∧ InformationTheory.klDiv H Q ≠ ⊤ ∧
      InformationTheory.klDiv H P + InformationTheory.klDiv H Q =
        2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) P Q) ∧
    -- (ii)
    InformationTheory.klDiv P Q = 2 * InformationTheory.klDiv P H +
      2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) P Q ∧
    2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) P Q ≤ InformationTheory.klDiv P Q ∧
    (2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) P Q = InformationTheory.klDiv P Q ↔
      P = H) ∧
    (P = H ↔ ∀ᵐ y ∂(P + Q), 0 < p y → q y = Z ^ 2 * p y) := by
  sorry
