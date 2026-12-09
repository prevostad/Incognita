/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmData

/-! # P001, `lem:K2-gauss`(ii): the proper prior on the common mean

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-gauss`(ii)] Let `λ > 0` and let `o ≤ o'` be deterministic observation
points. Let `ℙ_v` be the law of the data and of `ζ` when `m ∼ 𝒩(0, 1/λ)` and the half-gap is `v`,
and `ℚ := ℙ_0`. Then `dℙ_v/dℚ` on `𝒦_o` is `exp(2v U^λ(o) - 2v² I^λ(o))`; under `ℚ` the increment
`U^λ(o') - U^λ(o)` is independent of `𝒦_o`, with law `𝒩(0, I^λ(o') - I^λ(o))`; and
`U^λ(0) = I^λ(0) = 0`.

Differences of form with the paper:

* The data are those of a strong model of the two-armed limit game
  (`LimitGame.IsStrongModel (Fin 2) P U Y`: `U` uniform on `[0, 1]` is `ζ`, `Y` are two independent
  standard Brownian motions `W_1, W_2`, independent of `U`; arm `1` of the paper is `0`). `ℙ_v` is
  `TwoArm.priorLaw P U Y lam v`, the image of `𝒩(0, 1/λ) ⊗ P` by
  `(m, ω) ↦ (U ω, (s ↦ h_k s + Y ω k s)_k)` with `h = (m + v, m - v)`, on the data space
  `ℝ × (Fin 2 → C(ℝ≥0, ℝ))`; `𝒦_o` is `TwoArm.obsSigma o`, `U^λ(o)` is `TwoArm.statU lam o` of
  the paths, `I^λ(o)` is `TwoArm.infoClock lam (o 0) (o 1)`.
* The density on `𝒦_o` is written as `ℙ_v(E) = ∫_E exp(…) dℚ` for every `E ∈ 𝒦_o`.
* `U^λ(0) = 0` holds `ℚ`-almost surely (the paths start at `0` almost surely); the law of the
  increment is Mathlib's `gaussianReal 0 s²` with `s²` made nonnegative by `Real.toNNReal`
  (`I^λ(o') ≥ I^λ(o)` for `o ≤ o'`). -/
theorem Incognita.Statements.P001.twoArm_reduction_prior
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (lam : ℝ) (hlam : 0 < lam) (o o' : Fin 2 → NNReal) (hoo' : o ≤ o') :
    (∀ (v : ℝ) (E : Set (ℝ × (Fin 2 → ContinuousMap NNReal ℝ))),
      @MeasurableSet _ (Incognita.StochasticBandits.TwoArm.obsSigma o) E →
        Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam v E =
          ∫⁻ x in E, ENNReal.ofReal
            (Real.exp (2 * v * Incognita.StochasticBandits.TwoArm.statU lam o x.2 -
              2 * v ^ 2 * Incognita.StochasticBandits.TwoArm.infoClock lam (o 0) (o 1)))
            ∂Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam 0) ∧
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun x : ℝ × (Fin 2 → ContinuousMap NNReal ℝ) ↦
        Incognita.StochasticBandits.TwoArm.statU lam o' x.2 -
          Incognita.StochasticBandits.TwoArm.statU lam o x.2) inferInstance)
      (Incognita.StochasticBandits.TwoArm.obsSigma o)
      (Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam 0) ∧
    (Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam 0).map
        (fun x ↦ Incognita.StochasticBandits.TwoArm.statU lam o' x.2 -
          Incognita.StochasticBandits.TwoArm.statU lam o x.2) =
      ProbabilityTheory.gaussianReal 0
        (Incognita.StochasticBandits.TwoArm.infoClock lam (o' 0) (o' 1) -
          Incognita.StochasticBandits.TwoArm.infoClock lam (o 0) (o 1)).toNNReal ∧
    (∀ᵐ x ∂Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam 0,
      Incognita.StochasticBandits.TwoArm.statU lam 0 x.2 = 0) ∧
    Incognita.StochasticBandits.TwoArm.infoClock lam 0 0 = 0 := by
  sorry
