/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances

/-! # P000, `lem:theta`: a good tilt exists

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:theta`(i), (ii)] Let `ν` be a law on `[0, 1]` with mean `m`,
`Φ_ν(θ, q) = E_ν[e^(θ(Y - q))]` and `Ψ_ν(θ, q) = E_ν[(1 - Y) e^(θ(Y - q))]` (Definition
`def:empkinf`), and assume `m < m⋆ < 1`.
(i) There is `θ > 0` with `Φ⋆ = Φ_ν(θ, m⋆) < 1` and `Ψ⋆ = Ψ_ν(θ, m⋆) < 1 - m⋆`.
(ii) For such a `θ`, let `c_θ = ½ min (log (1/Φ⋆), log ((1 - m⋆)/Ψ⋆))` and
`ε_θ = min (c_θ / (6θ), (1 - m⋆)(1 - e^(-c_θ/2)))`. Then `c_θ > 0`, `ε_θ > 0`, and for every
`ε ∈ (0, ε_θ]`, `e^(c_θ) Φ_ν(θ, m⋆ - 3ε) ≤ 1` and `e^(c_θ) Ψ_ν(θ, m⋆ - 3ε) ≤ 1 - (m⋆ + ε)`.

Differences of form with the paper:
* `ν` is a measure on `ℝ` in `Incognita.BatchedBandits.unitLaws`; `m = ∫ x, x ∂ν`; `Φ_ν`, `Ψ_ν`
  are the integrals against `ν`, written out.
* In the paper `m⋆` is the largest mean of the instance (Definition `def:model`) and `ν` the law of
  an arm of mean `m`; the lemma only uses `m < m⋆ < 1`, so `m⋆` is a real number `ms` with these
  two hypotheses.
* "For such a `θ`" is `∀ θ > 0` with the two inequalities of (i); `c_θ` and `ε_θ` are given with
  their defining equations `hc`, `hε`. -/
theorem Incognita.Statements.P000.exists_good_tilt {ν : MeasureTheory.Measure ℝ}
    (hν : ν ∈ Incognita.BatchedBandits.unitLaws) {ms : ℝ} (hm : ∫ x, x ∂ν < ms) (hms : ms < 1) :
    (∃ θ : ℝ, 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂ν < 1 ∧
        ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂ν < 1 - ms) ∧
      ∀ θ cθ εθ : ℝ, 0 < θ → ∫ y, Real.exp (θ * (y - ms)) ∂ν < 1 →
        ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂ν < 1 - ms →
        cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂ν))
          (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂ν)) →
        εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))) →
        0 < cθ ∧ 0 < εθ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) εθ,
          Real.exp cθ * ∫ y, Real.exp (θ * (y - (ms - 3 * ε))) ∂ν ≤ 1 ∧
          Real.exp cθ * ∫ y, (1 - y) * Real.exp (θ * (y - (ms - 3 * ε))) ∂ν ≤ 1 - (ms + ε) := by
  sorry
