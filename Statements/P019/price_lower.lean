/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `thm:price`(i): the lower bounds on the price of information

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Theorem `thm:price`(i)] Let `F` be a class, `X ≥ 1`, `p_0 = p_1 = X²`, `p_2 = X` and
`p_k = 1` for `k ≥ 3`. Let `k ≥ 0` and let `Π ∈ 𝓜_k` be such that `π^g` is consistent at the batch
ends of `g` on `F` for every `g ∈ 𝒢_X`. For every instance `ν` of elements of `F` and every
sub-optimal arm `a` such that `(ν_a, m⋆)` is regular in `F` and `𝒦_a > 0`, `ϱ_{ν,a}(Π, X) ≥ p_k`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* `𝒢_X` is `longGridClass K X`, and `ϱ_{ν,a}(Π, X)` is `classPriceFactor F π ν a X`, in `[0, ∞]`, so
  that `p_k` is written with `ENNReal.ofReal`.
* That `π^g` is batched on `g` is a part of `InfoModel`. The finiteness of `𝒦_a`, asked by
  Definition `def:price`, is a part of the regularity. The hypothesis `K ≥ 2` is the one of
  Definition `def:instance`. -/
theorem Incognita.Statements.P019.price_lower {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X : ℝ} (hX : 1 ≤ X) (k : ℕ)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ longGridClass (Fintype.card α) X,
      IsConsistentAtBatchEnds (π g) g (productClass (fun _ ↦ F)))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) {a : α}
    (ha : 0 < gap ν a) (hreg : IsRegularPair F (ν a) (⨆ b, (ν b)[id]))
    (hpos : 0 < LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id])) :
    ENNReal.ofReal (if k ≤ 1 then X ^ 2 else if k = 2 then X else 1) ≤
      classPriceFactor F π ν a X := by
  sorry
