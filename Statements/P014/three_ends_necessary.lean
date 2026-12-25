/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses

/-! # P014, `cor:three`(i), (ii): two known ends are not enough

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Corollary `cor:three`(i); Corollary `cor:three`(ii)] Let `ν ∈ 𝒫`, let `a` be a
sub-optimal arm and let `Π ∈ 𝓜_k` be consistent at the batch ends of every grid of `⋃_{X ≥ 1} 𝒢_X`.
(i) If `k ∈ {0, 1}`, then `ϱ_{ν,a}(Π, X) = ∞` for every `X ≥ 1`. (ii) If `k = 2`, then `ϱ_{ν,a}(Π,
X) = ∞` for every `X` large enough.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The classes, the models and the factor are written
as in `Incognita.Statements.P014.price_lower`. The learner is quantified in the conclusion. That
learners consistent on all these grids exist is in `Incognita.Statements.P014.adapt_upper` (in
`𝓜_2`) and `Incognita.Statements.P014.three_ends_sufficient` (in `𝓜_3`). -/
theorem Incognita.Statements.P014.three_ends_necessary {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) :
    ∀ (k : ℕ) (π : Grid (Fintype.card α) → Algorithm Unit α ℝ), InfoModel (k : ℕ∞) π →
      (∀ X : ℝ, 1 ≤ X → ∀ g ∈ gridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (π g) g (unitBandits α)) →
      (k ≤ 1 → ∀ X : ℝ, 1 ≤ X → priceFactor π ν a X = ⊤) ∧
        (k = 2 → ∀ᶠ X : ℝ in atTop, priceFactor π ν a X = ⊤) := by
  sorry
