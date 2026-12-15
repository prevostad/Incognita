/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `prop:dual`(vi): optimal alternatives of a finitely supported law

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Proposition `prop:dual`(vi)] Let `κ > 1`. For a finitely supported law `R`, the
infimum defining `𝒦_𝒢(R)` is attained by a law with at most two atoms outside the support of `R`.

Differences of form with the paper:
* A law is a probability measure `R` on `ℝ`; "finitely supported" is `R(Sᶜ) = 0` for some finite
  set `S` (a `Finset ℝ`). The support of such an `R` is the set of its atoms, `{y : R {y} > 0}`,
  and its complement is written `{y | R {y} = 0}`.
* `𝒢` is `normalisedKurtosisLaws κ`, `𝒦_𝒢` is `normalisedKinf κ`, `KL` is Mathlib's `klDiv`.
  "Attained by a law `Q`" is `Q ∈ 𝒢` and `KL(R, Q) = 𝒦_𝒢(R)`.
* "At most two atoms outside the support of `R`" (in the proof, `Lemma lem:finite`: the law is
  `∑_i w_i δ_{y_i} + ∑_{u ∈ A} β_u δ_u` with `|A| ≤ 2`) is: there is a set `A` of at most two
  points such that `Q` gives no mass to the complement of the support of `R` outside `A`. -/
theorem Incognita.Statements.P005.normalisedKinf_finite_support {κ : ℝ} (hκ : 1 < κ)
    (R : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure R]
    (hR : ∃ S : Finset ℝ, R (↑S)ᶜ = 0) :
    ∃ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
      InformationTheory.klDiv R Q = Incognita.StochasticBandits.normalisedKinf κ R ∧
        ∃ A : Finset ℝ, A.card ≤ 2 ∧ Q ({y | R {y} = 0} \ ↑A) = 0 := by
  sorry
