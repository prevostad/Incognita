/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # P014, `thm:price`(ii): the learners that attain the price

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:price`(ii)] Let `X ≥ 1`. The following learners are consistent at the
batch ends of every grid of `𝒢_X`, and for every `ν ∈ 𝒫` and every sub-optimal arm `a`:
`TA₀^X ∈ 𝓜_k` for `k ∈ {0, 1}` and `ϱ_{ν,a}(TA₀^X, X) = X²`; `TA₂^X ∈ 𝓜_2` and
`ϱ_{ν,a}(TA₂^X, X) = X`; `TA₃ ∈ 𝓜_k` for `k ≥ 3` and `ϱ_{ν,a}(TA₃, X) = 1`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* The classes, the models and the factor are written as in `Incognita.Statements.P014.price_lower`.
* The paper says that there is such a `Π ∈ 𝓜_k`, "one can take" these learners: the statement is
  about them, one conjunct per value of `p_k`. They do not depend on `ν` nor on `a`.
* The learners are `ta0 e X`, `ta2 e X` and `ta3 e`; `e` and `[Nonempty α]` are as in
  `Incognita.Statements.P014.main_upper`. -/
theorem Incognita.Statements.P014.price_attained {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {X : ℝ} (hX : 1 ≤ X) :
    ((∀ k : ℕ, k ≤ 1 → InfoModel (k : ℕ∞) (ta0 e X)) ∧
      (∀ g ∈ gridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (ta0 e X g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        priceFactor (ta0 e X) ν a X = ENNReal.ofReal (X ^ 2)) ∧
    (InfoModel (2 : ℕ∞) (ta2 e X) ∧
      (∀ g ∈ gridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (ta2 e X g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        priceFactor (ta2 e X) ν a X = ENNReal.ofReal X) ∧
    ((∀ k : ℕ, 3 ≤ k → InfoModel (k : ℕ∞) (ta3 e)) ∧
      (∀ g ∈ gridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (ta3 e g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        priceFactor (ta3 e) ν a X = 1) := by
  sorry
