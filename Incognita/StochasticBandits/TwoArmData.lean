/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStrong
public import Incognita.StochasticBandits.TwoArmScheme

/-! # The data of the two-armed limit game

The objects of [INC-P001, Appendix `sec:K2-red`] that describe the data of the two-armed limit game
at an observation point: the likelihood `ℓ_h(o)`, the prior `π_λ` of the common mean, the
statistic `U^λ(o)`, the noise `N(o)`, the σ-field `𝒦_o` and the laws `ℙ_v` of the data under the
prior `m ∼ 𝒩(0, 1/λ)` on the common mean (`lem:K2-gauss`).

## Conventions

* The data are those of a strong model of the limit game (`LimitGame.IsStrongModel`, Definition
  `def:g-pol`), with the two arms `Fin 2`: arm `1` of the paper is `0`, arm `2` is `1`. A point of
  the data space `ℝ × (Fin 2 → C(ℝ≥0, ℝ))` is `(ζ, Y)`: the randomization `ζ` and the two observed
  paths `Y_k(s) = h_k s + W_k(s)` (`LimitGame.drift`).
* An observation point is `o : Fin 2 → ℝ≥0`, `t(o) = o 0 + o 1`; the information clock is
  `TwoArm.infoClock lam (o 0) (o 1)`.

## Relations with the library

* `likelihood_eq_obsLikelihood`: at `o = τ(1)`, `ℓ_h(o)` is `LimitGame.likelihood`.
* `comap_obsSigma` (in `TwoArmDataChecks`): pulled back to a model, `𝒦_o` is the join of the arm
  filtrations `LimitGame.armFiltration` at `o_1` and `o_2`.
* `noiseStat_eq_statU_zero`: `N(o) = U^0(o)` of the same paths, for `t(o) > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped NNReal

namespace Incognita.StochasticBandits.TwoArm

/-- The likelihood `ℓ_h(o) = exp(∑_k (h_k Y_k(o_k) - h_k² o_k / 2))` of the observed paths `y` at
the observation point `o` under the local means `h` [INC-P001, Appendix `sec:K2-red`, Data and
observation points]. -/
noncomputable def obsLikelihood (h : Fin 2 → ℝ) (o : Fin 2 → ℝ≥0) (y : Fin 2 → C(ℝ≥0, ℝ)) : ℝ :=
  exp (∑ k, (h k * y k (o k) - h k ^ 2 * o k / 2))

/-- The prior `π_λ` of the common mean [INC-P001, Lemma `lem:K2-gauss`]: `𝒩(0, 1/λ)` if `λ ≠ 0`,
and the Lebesgue measure (the flat prior) if `λ = 0`. Meaningful for `λ ≥ 0`. -/
noncomputable def meanPrior (lam : ℝ) : Measure ℝ :=
  if lam = 0 then volume else gaussianReal 0 (1 / lam).toNNReal

/-- The statistic `U^λ(o) = ½[(Y_1(o_1) - Y_2(o_2)) - (Y_1(o_1) + Y_2(o_2))(o_1 - o_2)/(t(o) + λ)]`
of the observed paths `y` [INC-P001, Appendix `sec:K2-red`, Statistics]. -/
noncomputable def statU (lam : ℝ) (o : Fin 2 → ℝ≥0) (y : Fin 2 → C(ℝ≥0, ℝ)) : ℝ :=
  ((y 0 (o 0) - y 1 (o 1)) - (y 0 (o 0) + y 1 (o 1)) * ((o 0 : ℝ) - o 1) / (o 0 + o 1 + lam)) / 2

/-- The noise `N(o) = (W_1(o_1) o_2 - W_2(o_2) o_1)/t(o)` of the Brownian paths `w`
[INC-P001, Lemma `lem:K2-gauss`(iii)]. -/
noncomputable def noiseStat (o : Fin 2 → ℝ≥0) (w : Fin 2 → C(ℝ≥0, ℝ)) : ℝ :=
  (w 0 (o 0) * o 1 - w 1 (o 1) * o 0) / (o 0 + o 1)

/-- The σ-field `𝒦_o = σ(Y_1(s), s ≤ o_1; Y_2(s), s ≤ o_2) ∨ σ(ζ)` on the data space
[INC-P001, Appendix `sec:K2-red`, Data and observation points]. -/
@[instance_reducible]
def obsSigma (o : Fin 2 → ℝ≥0) : MeasurableSpace (ℝ × (Fin 2 → C(ℝ≥0, ℝ))) :=
  MeasurableSpace.comap Prod.fst inferInstance ⊔
    ⨆ k, ⨆ s ≤ o k, MeasurableSpace.comap (fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦ x.2 k s) inferInstance

/-- The law `ℙ_v` of the data `(ζ, Y)` when the common mean is `m ∼ π_λ`, independent of the
model, and the half-gap is `v`, so that `h = (m + v, m - v)` [INC-P001, Lemma `lem:K2-gauss`(ii)]:
the image of `π_λ ⊗ P` by `(m, ω) ↦ (U(ω), drift h (Y(ω)))`, for a strong model `(P, U, Y)`.
A probability for `λ > 0`; `ℚ` is `priorLaw P U Y lam 0`. -/
noncomputable def priorLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → C(ℝ≥0, ℝ)) (lam v : ℝ) : Measure (ℝ × (Fin 2 → C(ℝ≥0, ℝ))) :=
  ((meanPrior lam).prod P).map fun p ↦ (U p.2, LimitGame.drift (Fin 2) ![p.1 + v, p.1 - v] (Y p.2))

/-- The proper prior `Π_{λ,d}` of the two-armed limit game [INC-P001, Definition `def:K2-prior`]:
the law of `h = (m + v, m - v)` when `m ∼ 𝒩(0, 1/λ)` and `v = ±d` with probability `½` each,
independently. Meaningful for `λ > 0`. -/
noncomputable def twoPointPrior (lam d : ℝ) : Measure (Fin 2 → ℝ) :=
  ((gaussianReal 0 (1 / lam).toNNReal).prod
      ((1 / 2 : ENNReal) • (Measure.dirac d + Measure.dirac (-d)))).map
    fun p : ℝ × ℝ ↦ ![p.1 + p.2, p.1 - p.2]

/-- Known case: for the flat prior `λ = 0` and `t(o) ≠ 0`,
`U^0(o) = (Y_1(o_1) o_2 - Y_2(o_2) o_1)/t(o)`, the statistic `Ū` of Section `sec:two`. -/
lemma statU_zero (o : Fin 2 → ℝ≥0) (y : Fin 2 → C(ℝ≥0, ℝ)) (ho : (o 0 : ℝ) + o 1 ≠ 0) :
    statU 0 o y = (y 0 (o 0) * o 1 - y 1 (o 1) * o 0) / (o 0 + o 1) := by
  unfold statU
  field_simp
  ring

/-- Known case: the likelihood of the local means `h = 0` is `1`. -/
lemma obsLikelihood_zero (o : Fin 2 → ℝ≥0) (y : Fin 2 → C(ℝ≥0, ℝ)) :
    obsLikelihood 0 o y = 1 := by
  simp [obsLikelihood]

/-- For `λ > 0`, `π_λ = 𝒩(0, 1/λ)` is a probability. -/
lemma meanPrior_of_pos {lam : ℝ} (hlam : 0 < lam) :
    meanPrior lam = gaussianReal 0 (1 / lam).toNNReal := by
  simp [meanPrior, hlam.ne']

/-- Known case: for `t(o) > 0` the noise `N(o)` is the statistic `U^0(o)` of the paths
(`statU_zero`): `U^0(o)` of the drifted paths minus its drift is `N(o)` of the Brownian paths
[INC-P001, Lemma `lem:K2-gauss`(iii)]. -/
lemma noiseStat_eq_statU_zero (o : Fin 2 → ℝ≥0) (w : Fin 2 → C(ℝ≥0, ℝ))
    (ho : (o 0 : ℝ) + o 1 ≠ 0) :
    noiseStat o w = statU 0 o w := by
  rw [statU_zero o w ho, noiseStat]

/-- Relation to `LimitGame.likelihood`: at the observation point `o = τ(1)` reached by a point `ω`
of the canonical space whose observed paths are `X_k(1) = y_k(o_k)`, the likelihood `ℓ_h(o)` of the
paths is the likelihood `ℓ_h` of Section `sec:game` [INC-P001, Appendix `sec:K2-red`, Data and
observation points]. -/
lemma likelihood_eq_obsLikelihood (h : Fin 2 → ℝ) (o : Fin 2 → ℝ≥0) (y : Fin 2 → C(ℝ≥0, ℝ))
    (ω : LimitGame.Omega (Fin 2)) (hτ : ∀ k, (o k : ℝ) = ω.2 1 k)
    (hX : ∀ k, y k (o k) = ω.1 1 k) :
    LimitGame.likelihood (Fin 2) h ω = obsLikelihood h o y := by
  simp only [LimitGame.likelihood, obsLikelihood, Finset.sum_sub_distrib, Finset.sum_div, hτ, hX]

end Incognita.StochasticBandits.TwoArm
