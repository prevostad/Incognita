/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmData

/-! # P001, `lem:K2-box`: a proper prior almost carried by boxes

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-box`] Let `λ, d > 0`. Then `V_2 ≥ B^♭(Π_{λ,d})`, where `Π_{λ,d}` is the
law of `h = (m + v, m - v)` when `m ∼ 𝒩(0, 1/λ)` and `v = ±d` with probability `½` each,
independently, and `B^♭(Π) = inf_{π batched} ∫ r(π, h) Π(dh)` (Definition `def:K2-prior`).

Differences of form with the paper:

* The two arms are `Fin 2` (arm `1` of the paper is `0`); `V_2` is `LimitGame.value (Fin 2)` and
  `Π_{λ,d}` is `TwoArm.twoPointPrior lam d`.
* The batched policies and their risk are those of a strong model `(P, U, Y)` of the limit game
  (`LimitGame.IsStrongModel (Fin 2) P U Y`, Definition `def:g-pol`), as in `four_batched`:
  `π : LimitGame.DiscretePolicy (Fin 2)` with `π.IsBatched`, risk `π.risk P U Y h`. `B^♭(Π)` is
  written inline as the infimum over them of the lower Lebesgue integral `∫⁻ h, π.risk P U Y h ∂Π`.
  All values are in `[0, ∞]`. -/
theorem Incognita.Statements.P001.twoArm_box_prior
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (lam d : ℝ) (hlam : 0 < lam) (hd : 0 < d) :
    ⨅ (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy (Fin 2)) (_ : π.IsBatched),
        ∫⁻ h, π.risk P U Y h ∂Incognita.StochasticBandits.TwoArm.twoPointPrior lam d ≤
      Incognita.StochasticBandits.LimitGame.value (Fin 2) := by
  sorry
