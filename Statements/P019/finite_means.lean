/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `prop:free`: no assumption on the laws

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Proposition `prop:free`] Let `w : [1, ∞) → (0, ∞)` tend to infinity. There is a
learner in `𝓜_0` such that, for every grid with bounded ratios, every instance `ν` of probability
measures with finite means and every sub-optimal arm `a`, `E_ν[N_a(t)] ≤ w(t) log t` for every `t`
large enough.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* The paper's function `ω` is `w`, a function on `ℝ` that is positive on `[1, ∞)`; its other values
  are not used. No measurability or monotonicity is assumed, as in the paper.
* The learner can depend on the arms and on `w`; it is chosen before the grid and the instance.
* The instances are the kernels in `productClass` for the set of all the probability measures with
  a finite mean, written `Integrable id`. -/
theorem Incognita.Statements.P019.finite_means {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {w : ℝ → ℝ}
    (hw : ∀ t, 1 ≤ t → 0 < w t) (hw' : Tendsto w atTop atTop) :
    ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, InfoModel (0 : ℕ∞) π ∧
      ∀ g : Grid (Fintype.card α), (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν],
          ν ∈ productClass (fun _ ↦ {P | IsProbabilityMeasure P ∧ Integrable id P}) →
            ∀ a : α, 0 < gap ν a →
              ∀ᶠ t : ℕ in atTop, ∫ ω, (pullCount IT.action a t ω : ℝ)
                ∂(trajMeasure (π g) (Environment.bandit ν)) ≤ w t * Real.log t := by
  sorry
