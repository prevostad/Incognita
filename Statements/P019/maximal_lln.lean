/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.StrongLaw

/-! # P019, `lem:lln`: a maximal law of large numbers

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

/-- [INC-P019, Lemma `lem:lln`] Let `(W_n)_{n ≥ 1}` be i.i.d. integrable variables with mean
`v ≥ 0`, and `S_n = W_1 + ⋯ + W_n`. For all `c > 0` and `ζ > 0`,
`ℙ(max_{0 ≤ n ≤ c L} S_n > (c v + ζ) L) → 0` as `L → ∞`.

The variables are numbered from `0`, so `S_n = ∑_{i < n} W i`. `L` is real, and "the maximum is
larger than `y`" is "some `S_n` is larger than `y`". -/
theorem Incognita.Statements.P019.maximal_lln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hint : Integrable (W 0) P) (hindep : iIndepFun W P)
    (hident : ∀ i, IdentDistrib (W i) (W 0) P P) {v : ℝ} (hv : P[W 0] = v) (hv0 : 0 ≤ v)
    {c ζ : ℝ} (hc : 0 < c) (hζ : 0 < ζ) :
    Tendsto (fun L : ℝ ↦ P {ω | ∃ n : ℕ, (n : ℝ) ≤ c * L ∧
      (c * v + ζ) * L < ∑ i ∈ Finset.range n, W i ω}) atTop (nhds 0) := by
  sorry
