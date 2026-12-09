/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmData

/-! # P001, `prop:K2-relax`: the block-revealing relaxation

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Proposition `prop:K2-relax`] Let `λ, d > 0` and `n ≥ 2`. Then every batched
policy `π` satisfies `∫ r(π, h) Π_{λ,d}(dh) ≥ L_ε(d, λ)`, `ε = 1/n`. Hence
`B^♭(Π_{λ,d}) ≥ L_ε(d, λ)` and `V_2 ≥ L_ε(d, λ)`.

Differences of form with the paper:

* The two arms are `Fin 2` (arm `1` of the paper is `0`); `V_2` is `LimitGame.value (Fin 2)`,
  `Π_{λ,d}` is `TwoArm.twoPointPrior lam d` (Definition `def:K2-prior`), `L_ε(d, λ)` is
  `TwoArm.revealValue d lam n` (Definition `def:K2-W`), embedded in `[0, ∞]` by `ENNReal.ofReal`.
* The batched policies and their risk are those of a strong model `(P, U, Y)` of the limit game
  (`LimitGame.IsStrongModel (Fin 2) P U Y`), as in `twoArm_box_prior`; `∫ r(π, h) Π(dh)` is the
  lower Lebesgue integral `∫⁻ h, π.risk P U Y h ∂Π`, and `B^♭(Π)` the infimum of it over the
  batched policies. -/
theorem Incognita.Statements.P001.twoArm_relaxation
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (lam d : ℝ) (hlam : 0 < lam) (hd : 0 < d) (n : ℕ) (hn : 2 ≤ n) :
    (∀ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy (Fin 2), π.IsBatched →
      ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.revealValue d lam n) ≤
        ∫⁻ h, π.risk P U Y h ∂Incognita.StochasticBandits.TwoArm.twoPointPrior lam d) ∧
    ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.revealValue d lam n) ≤
      ⨅ (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy (Fin 2)) (_ : π.IsBatched),
        ∫⁻ h, π.risk P U Y h ∂Incognita.StochasticBandits.TwoArm.twoPointPrior lam d ∧
    ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.revealValue d lam n) ≤
      Incognita.StochasticBandits.LimitGame.value (Fin 2) := by
  sorry
