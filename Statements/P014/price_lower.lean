/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses

/-! # P014, `thm:price`(i): the lower bounds on the price of information

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:price`(i)] Let `X ≥ 1`, `p_0 = p_1 = X²`, `p_2 = X` and `p_k = 1` for `k
≥ 3`. For every `k ≥ 0`, every `Π ∈ 𝓜_k` consistent at the batch ends of every grid of `𝒢_X`, every
`ν ∈ 𝒫` and every sub-optimal arm `a`, `ϱ_{ν,a}(Π, X) ≥ p_k`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* `𝒢_X` is `gridClass (Fintype.card α) X`, and `Π = (π^g)_g` is `π`, with `InfoModel k π`; that
  `π^g` is batched on `g` is a part of `InfoModel`.
* `ϱ_{ν,a}(Π, X)` is `priceFactor π ν a X`, in `[0, ∞]`, so that `p_k` is written with
  `ENNReal.ofReal`. -/
theorem Incognita.Statements.P014.price_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X : ℝ} (hX : 1 ≤ X) (k : ℕ)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ gridClass (Fintype.card α) X, IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) :
    ENNReal.ofReal (if k ≤ 1 then X ^ 2 else if k = 2 then X else 1) ≤ priceFactor π ν a X := by
  sorry
