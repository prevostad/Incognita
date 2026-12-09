/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmData

/-! # P001, `lem:K2-cost`: the cost identity

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-cost`] Let `d > 0` and `λ > 0`. For every observation point `o` and
every event `E ∈ 𝒦_o`, `2d · ½ ℙ_{-d}(E) = E_ℚ[1_E g_1(U^λ(o), I^λ(o))]` and
`2d · ½ ℙ_{+d}(E) = E_ℚ[1_E g_2(U^λ(o), I^λ(o))]`.

Differences of form with the paper:

* The laws `ℙ_v`, `ℚ = ℙ_0` and the σ-field `𝒦_o` are those of `twoArm_reduction_prior`
  (`lem:K2-gauss`(ii)): `TwoArm.priorLaw P U Y lam v` for a strong model
  `LimitGame.IsStrongModel (Fin 2) P U Y`, and `TwoArm.obsSigma o`. `g_1, g_2` are
  `TwoArm.costRate1 d`, `TwoArm.costRate2 d`; the statistic is `TwoArm.statU lam o` of the paths.
* The probabilities are real numbers (`ENNReal.toReal`), the expectations Bochner integrals over
  `E`; the condition `d > 0` is that of the paper's definition of `g_1, g_2`. -/
theorem Incognita.Statements.P001.twoArm_cost
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (lam : ℝ) (hlam : 0 < lam) (d : ℝ) (hd : 0 < d) (o : Fin 2 → NNReal)
    (E : Set (ℝ × (Fin 2 → ContinuousMap NNReal ℝ)))
    (hE : @MeasurableSet _ (Incognita.StochasticBandits.TwoArm.obsSigma o) E) :
    2 * d * (1 / 2) * (Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam (-d) E).toReal =
        ∫ x in E, Incognita.StochasticBandits.TwoArm.costRate1 d
            (Incognita.StochasticBandits.TwoArm.statU lam o x.2)
            (Incognita.StochasticBandits.TwoArm.infoClock lam (o 0) (o 1))
          ∂Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam 0 ∧
    2 * d * (1 / 2) * (Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam d E).toReal =
        ∫ x in E, Incognita.StochasticBandits.TwoArm.costRate2 d
            (Incognita.StochasticBandits.TwoArm.statU lam o x.2)
            (Incognita.StochasticBandits.TwoArm.infoClock lam (o 0) (o 1))
          ∂Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam 0 := by
  sorry
