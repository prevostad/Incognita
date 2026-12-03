/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # P006, `prop:witnesses`(a): a witness and two exclusions for the class `𝒫`

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Proposition `prop:witnesses`(a)] Let `K ≥ 2`. Every Bernoulli instance
`(Ber(p_c))_{c ∈ 𝒜}` with all `p_c < 1` is in `𝒫`. An instance with an arm `δ_1`, or with an arm of
law `𝒩(0, 1)`, is not in `𝒫`.

Differences of form with the paper:
* The arms are a finite type `α` with the discrete σ-algebra (`Fintype α`,
  `MeasurableSingletonClass α`); an instance is a kernel `ν : Kernel α ℝ` (arm `c` has the law
  `ν c`); `𝒫` is `unitBandits α`.
* The Bernoulli instance with means `p : α → [0, 1]` is LMLExplore's `bernoulliBandit p`, whose
  arm `c` has the law `Ber(p_c) = (1 - p_c) δ_0 + p_c δ_1`. `𝒩(0, 1)` is Mathlib's
  `gaussianReal 0 1`.
* The integer `s ≥ max(2, K)` of the proposition is not used by this item and does not appear;
  the hypothesis `K ≥ 2` is kept (`hK`). -/
theorem Incognita.Statements.P006.witnesses_class {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) :
    (∀ p : α → unitInterval, (∀ c, (p c : ℝ) < 1) →
        LMLExplore.Bandits.bernoulliBandit p ∈ Incognita.BatchedBandits.unitBandits α) ∧
      (∀ (ν : ProbabilityTheory.Kernel α ℝ) (a : α), ν a = MeasureTheory.Measure.dirac 1 →
        ν ∉ Incognita.BatchedBandits.unitBandits α) ∧
      (∀ (ν : ProbabilityTheory.Kernel α ℝ) (a : α), ν a = ProbabilityTheory.gaussianReal 0 1 →
        ν ∉ Incognita.BatchedBandits.unitBandits α) := by
  sorry
