/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftLevels

/-! # P019, `thm:price`(ii): the learners that attain the price of information

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Theorem `thm:price`(ii)] Let `F` be a class, `X ≥ 1`, `box` an optimal box on `F` and
`ε > 0`. The learners `Lift_0^{X,ε} ∈ 𝓜_0 ⊂ 𝓜_1`, `Lift_2^{X,ε} ∈ 𝓜_2` and `Lift_3 ∈ 𝓜_3` are
consistent at the batch ends of every grid of `𝒢_X` on `F` and, for every instance `ν` of elements
of `F` and every sub-optimal arm `a` such that `(ν_a, m⋆)` is regular in `F` and `𝒦_a > 0`,
`ϱ_{ν,a}(Lift_0^{X,ε}, X) ≤ (1 + ε) X²`, `ϱ_{ν,a}(Lift_2^{X,ε}, X) ≤ (1 + ε) X` and
`ϱ_{ν,a}(Lift_3, X) ≤ 1`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* `𝒢_X` is `longGridClass K X`, and `ϱ_{ν,a}(Π, X)` is `classPriceFactor F π ν a X`, in `[0, ∞]`.
* There is one conjunct per learner. The learners are the families
  `g ↦ liftZeroFactor e box β₀ X ε g`, `g ↦ liftTwoFactor e box β₀ X ε g` and
  `g ↦ liftThree e box β₀ g`; they do not depend on `ν` nor on `a`. `β₀ ≥ 1` is the parameter of
  Definition `def:params`, and `K ≥ 2` the hypothesis of Definition `def:instance`. -/
theorem Incognita.Statements.P019.price_upper {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {X : ℝ} (hX : 1 ≤ X) {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsOptimalBox F box)
    {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) {ε : ℝ} (hε : 0 < ε) :
    (InfoModel (0 : ℕ∞) (liftZeroFactor e box β₀ X ε) ∧
      InfoModel (1 : ℕ∞) (liftZeroFactor e box β₀ X ε) ∧
      (∀ g ∈ longGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (liftZeroFactor e box β₀ X ε g) g (productClass (fun _ ↦ F))) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) → ∀ a : α,
        0 < gap ν a → IsRegularPair F (ν a) (⨆ b, (ν b)[id]) →
          0 < LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]) →
            classPriceFactor F (liftZeroFactor e box β₀ X ε) ν a X ≤
              ENNReal.ofReal ((1 + ε) * X ^ 2)) ∧
    (InfoModel (2 : ℕ∞) (liftTwoFactor e box β₀ X ε) ∧
      (∀ g ∈ longGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (liftTwoFactor e box β₀ X ε g) g (productClass (fun _ ↦ F))) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) → ∀ a : α,
        0 < gap ν a → IsRegularPair F (ν a) (⨆ b, (ν b)[id]) →
          0 < LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]) →
            classPriceFactor F (liftTwoFactor e box β₀ X ε) ν a X ≤
              ENNReal.ofReal ((1 + ε) * X)) ∧
    (InfoModel (3 : ℕ∞) (liftThree e box β₀) ∧
      (∀ g ∈ longGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (liftThree e box β₀ g) g (productClass (fun _ ↦ F))) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) → ∀ a : α,
        0 < gap ν a → IsRegularPair F (ν a) (⨆ b, (ν b)[id]) →
          0 < LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]) →
            classPriceFactor F (liftThree e box β₀) ν a X ≤ 1) := by
  sorry
