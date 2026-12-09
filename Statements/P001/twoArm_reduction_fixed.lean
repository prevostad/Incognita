/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmData

/-! # P001, `lem:K2-gauss`(iii): the statistic under a fixed instance

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-gauss`(iii)] Let `λ = 0` and let `o ≤ o'` be deterministic observation
points with `t(o) > 0`. For every instance `h = (m + v, m - v)`, `Ū(o) = 2v Ī(o) + N(o)`, where
`N(o) = (W_1(o_1) o_2 - W_2(o_2) o_1)/t(o)` does not depend on `h`. Moreover `N(o') - N(o)` is
independent of `σ(N(p) : p ≤ o, t(p) > 0)`, with law `𝒩(0, Ī(o') - Ī(o))`.

Differences of form with the paper:

* The Brownian motions `W_1, W_2` (and `ζ`) are those of a strong model
  `LimitGame.IsStrongModel (Fin 2) P U Y` (arm `1` of the paper is `0`); the observed paths under
  `h` are `LimitGame.drift (Fin 2) h (Y ω)`, `Y_k(s) = h_k s + W_k(s)`. `Ū(o) = U^0(o)` is
  `TwoArm.statU 0 o` of the observed paths, `Ī(o) = I^0(o)` is `TwoArm.infoClock 0 (o 0) (o 1)`,
  and `N(o)` is `TwoArm.noiseStat o` of the Brownian paths `Y ω`: it does not depend on `h` by
  construction.
* The identity is pathwise (for every `ω`) at the point `o`; the paper's "for every `h`" is
  `∀ m v`. The law of the increment is Mathlib's `gaussianReal 0 s²`, `s²` made nonnegative by
  `Real.toNNReal`. -/
theorem Incognita.Statements.P001.twoArm_reduction_fixed
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (o o' : Fin 2 → NNReal) (ho : 0 < (o 0 : ℝ) + o 1) (hoo' : o ≤ o') :
    (∀ (m v : ℝ) (ω : Ω),
      Incognita.StochasticBandits.TwoArm.statU 0 o
          (Incognita.StochasticBandits.LimitGame.drift (Fin 2) ![m + v, m - v] (Y ω)) =
        2 * v * Incognita.StochasticBandits.TwoArm.infoClock 0 (o 0) (o 1) +
          Incognita.StochasticBandits.TwoArm.noiseStat o (Y ω)) ∧
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ Incognita.StochasticBandits.TwoArm.noiseStat o' (Y ω) -
        Incognita.StochasticBandits.TwoArm.noiseStat o (Y ω)) inferInstance)
      (⨆ (p : Fin 2 → NNReal) (_ : p ≤ o ∧ 0 < (p 0 : ℝ) + p 1),
        MeasurableSpace.comap (fun ω ↦ Incognita.StochasticBandits.TwoArm.noiseStat p (Y ω))
          inferInstance) P ∧
    P.map (fun ω ↦ Incognita.StochasticBandits.TwoArm.noiseStat o' (Y ω) -
        Incognita.StochasticBandits.TwoArm.noiseStat o (Y ω)) =
      ProbabilityTheory.gaussianReal 0
        (Incognita.StochasticBandits.TwoArm.infoClock 0 (o' 0) (o' 1) -
          Incognita.StochasticBandits.TwoArm.infoClock 0 (o 0) (o 1)).toNNReal := by
  sorry
