/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses

/-! # P014, `thm:adapt`(i), (ii): the bound on the ratios must be known

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:adapt`(i); Theorem `thm:adapt`(ii)] Let `ν ∈ 𝒫`, let `a` be a
sub-optimal arm and `X ≥ 1`, and let `Π ∈ 𝓜_k` be consistent at the batch ends of every grid of
`𝒢_X`. (i) If `k ∈ {0, 1}`, then `ϱ_{ν,a}(Π, 1) ≥ X`. (ii) If `k = 2` and `ϱ_{ν,a}(Π, X) < ∞`, then
`ϱ_{ν,a}(Π, 1) ≥ X`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The classes, the models and the factor are written
as in `Incognita.Statements.P014.price_lower`. -/
theorem Incognita.Statements.P014.adapt_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X : ℝ} (hX : 1 ≤ X) (k : ℕ)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ gridClass (Fintype.card α) X, IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) :
    (k ≤ 1 → ENNReal.ofReal X ≤ priceFactor π ν a 1) ∧
      (k = 2 → priceFactor π ν a X < ⊤ → ENNReal.ofReal X ≤ priceFactor π ν a 1) := by
  sorry
