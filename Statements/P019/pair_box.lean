/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.PairBox

/-! # P019, `lem:pairbox`: the rate of the box for one pair

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Lemma `lem:pairbox`] Let `box` be a logarithmic box on the class `F`, `P, Q ∈ F` with
`m(P) < m(Q)`, `ζ ∈ (0, 𝒦_F(P, m(Q)))` and `δ ∈ (0, 1)`. Then the box `ϖ_{P,Q}` of Definition
`def:pairbox`, here `pairBox box LP LQ β₀ ζ δ k₀`, is a logarithmic box on `F`, and its rate at
`(P, Q)` is at most `(1 + δ)² / ζ`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`. Here:
* `LP` and `LQ` are the sets `𝒯_n(P)` and `𝒯_n(Q)` of Lemma `cite:Ram26-thm6`. The definition takes
  any sets with the properties that this lemma gives: they are variables, and these properties are
  the hypotheses `hLP` and `hLQ`.
* `β₀ ≥ 1` is the parameter that the definition fixes.
* `k₀` is the integer that the definition fixes "below", where the paper says that each phase
  `k ≥ k₀` is long enough for the points 1 to 3 if `k₀` is large. This is `hlong`: at the level
  `j = j_{k+1}`, the phase has at least `2 ⌈√j⌉` rounds for the screening, `⌈(1 + δ) j / ζ⌉ + j²`
  for the confirmation and `V_j = 4 m_j T_j` for the vote. It does not involve an instance.
* "`ζ < 𝒦_F(P, m(Q))`" is in `ℝ≥0∞`: the constant can be infinite. -/
theorem Incognita.Statements.P019.pair_box {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] < Q[id]) {LP LQ : SampleSets} (hLP : LP.IsTypical P) (hLQ : LQ.IsTypical Q)
    {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) {ζ : ℝ} (hζ : 0 < ζ)
    (hζK : ENNReal.ofReal ζ < LMLExplore.Bandits.dInf F P Q[id]) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hlong : ∀ k, k₀ ≤ k → PairBox.phaseEnd δ k + (2 * ⌈√(PairBox.level δ (k + 1) : ℝ)⌉₊ +
      PairBox.confirmSize ζ δ (PairBox.level δ (k + 1)) + PairBox.level δ (k + 1) ^ 2 +
        Lift.maxSamples β₀ (PairBox.level δ (k + 1))) ≤ PairBox.phaseEnd δ (k + 1)) :
    IsLogarithmicBox F (pairBox box LP LQ β₀ ζ δ k₀) ∧
      boxRate (pairBox box LP LQ β₀ ζ δ k₀) P Q ≤ ENNReal.ofReal ((1 + δ) ^ 2 / ζ) := by
  sorry
