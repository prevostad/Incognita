/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmData

/-! # P001, `lem:K2-gauss`(i): integrating the common mean

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-gauss`(i)] Let `λ ≥ 0` and let `o` be an observation point with
`t(o) + λ > 0`. There is a positive random variable `C_λ(o)`, a function of the observed paths that
does not depend on the half-gap `v`, such that for every `v`
`∫ ℓ_{(m+v, m-v)}(o) π_λ(dm) = C_λ(o) exp(2v U^λ(o) - 2v² I^λ(o))`, where `π_λ = 𝒩(0, 1/λ)` if
`λ > 0` and the Lebesgue measure if `λ = 0`. In particular, for a prior `ρ` on `v` and the prior
`π_λ` on `m`, the posterior of `v` given `𝒦_o` is proportional to
`ρ(dv) exp(2v U^λ(o) - 2v² I^λ(o))`.

Differences of form with the paper:

* The statement is pathwise: the data at `o` are any two paths `y : Fin 2 → C(ℝ≥0, ℝ)` (arm `1` of
  the paper is `0`), `Y_k(o_k) = y k (o k)`; the random variable `C_λ(o)` is a measurable positive
  function `C` of the paths, the same for every `v`. `ℓ_h(o)` is `TwoArm.obsLikelihood h o y`,
  `π_λ` is `TwoArm.meanPrior lam`, `U^λ(o)` is `TwoArm.statU lam o y`, `I^λ(o)` is
  `TwoArm.infoClock lam (o 0) (o 1)`.
* The integral is a lower Lebesgue integral in `ℝ≥0∞` (for `λ = 0` it is over all of `ℝ`).
* The posterior claim is written on the data of a strong model of the two-armed limit game
  (`LimitGame.IsStrongModel (Fin 2) P U Y`: `U` uniform on `[0, 1]` is `ζ`, `Y` are two independent
  standard Brownian motions `W_1, W_2`, independent of `U`): the data under `h` are the image of `P`
  by `ω ↦ (U ω, (s ↦ h_k s + Y ω k s)_k)` and the data under `h = 0` are `ℚ⁰`, the image of `P` by
  `ω ↦ (U ω, Y ω)`, on the data space `ℝ × (Fin 2 → C(ℝ≥0, ℝ))`; `𝒦_o` is `TwoArm.obsSigma o`.
  It says that the joint law of the half-gap `v ∼ ρ` and of the data, with `m ∼ π_λ`, has on
  `σ(v) ⊗ 𝒦_o` the density `C_λ(o) exp(2v U^λ(o) - 2v² I^λ(o))` with respect to `ρ ⊗ ℚ⁰`: for every
  s-finite measure `ρ` on `v`, every Borel set `A` and every `E ∈ 𝒦_o`,
  `∫_A ∫ ℙ_{(m+v, m-v)}(E) π_λ(dm) ρ(dv) = ∫_E C_λ(o) ∫_A exp(2v U^λ(o) - 2v² I^λ(o)) ρ(dv) dℚ⁰`.
  Normalized, this is the posterior of `v` given `𝒦_o` (`ρ` s-finite, so that the order of
  integration may be exchanged). The first claim does not use the model. -/
theorem Incognita.Statements.P001.twoArm_reduction_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (lam : ℝ) (hlam : 0 ≤ lam) (o : Fin 2 → NNReal) (ho : 0 < (o 0 : ℝ) + o 1 + lam) :
    ∃ C : (Fin 2 → ContinuousMap NNReal ℝ) → ℝ, Measurable C ∧ (∀ y, 0 < C y) ∧
      (∀ (v : ℝ) (y : Fin 2 → ContinuousMap NNReal ℝ),
        ∫⁻ m, ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.obsLikelihood ![m + v, m - v] o y)
            ∂Incognita.StochasticBandits.TwoArm.meanPrior lam =
          ENNReal.ofReal (C y * Real.exp (2 * v * Incognita.StochasticBandits.TwoArm.statU lam o y -
            2 * v ^ 2 * Incognita.StochasticBandits.TwoArm.infoClock lam (o 0) (o 1)))) ∧
      ∀ (ρ : MeasureTheory.Measure ℝ), MeasureTheory.SFinite ρ →
        ∀ (A : Set ℝ), MeasurableSet A →
        ∀ (E : Set (ℝ × (Fin 2 → ContinuousMap NNReal ℝ))),
          @MeasurableSet _ (Incognita.StochasticBandits.TwoArm.obsSigma o) E →
          ∫⁻ v in A, ∫⁻ m,
              (P.map fun ω ↦ (U ω,
                Incognita.StochasticBandits.LimitGame.drift (Fin 2) ![m + v, m - v] (Y ω))) E
              ∂Incognita.StochasticBandits.TwoArm.meanPrior lam ∂ρ =
            ∫⁻ x in E, ENNReal.ofReal (C x.2) * ∫⁻ v in A, ENNReal.ofReal
              (Real.exp (2 * v * Incognita.StochasticBandits.TwoArm.statU lam o x.2 -
                2 * v ^ 2 * Incognita.StochasticBandits.TwoArm.infoClock lam (o 0) (o 1))) ∂ρ
              ∂(P.map fun ω ↦ (U ω, Y ω)) := by
  sorry
