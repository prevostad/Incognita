/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded

/-! # P004, `cor:pareto`, the law `P_{q,ϖ}`: membership in `𝒮`, mean and moments

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Corollary `cor:pareto`, the law] Let `q > 1` and `0 < ϖ < (q - 1)/(2q - 1)`, let
`V` satisfy `P(V ≥ v) = v^(-q)` for `v ≥ 1`, and let `P_{q,ϖ}` be the law of `X` equal to `1` with
probability `1 - ϖ` and to `-V` with probability `ϖ`. Then `P_{q,ϖ} ∈ 𝒮`,
`m(P_{q,ϖ}) = 1 - ϖ (2q - 1)/(q - 1) ∈ (0, 1)`, and `E|X|^r < ∞` if and only if `r < q`.

Differences of form with the paper:
* `P_{q,ϖ}` is `paretoLowerLaw q ϖ`: `ofReal (1 - ϖ) • δ_1 + ofReal ϖ • (law of -V)`, where the
  law of `V` is Mathlib's `paretoMeasure 1 q` (density `q v^(-q-1)` on `[1, ∞)`, that is
  `P(V ≥ v) = v^(-q)` for `v ≥ 1`).
* `𝒮` is `semiBoundedLaws`; the mean is `∫ x, id x ∂P_{q,ϖ}`.
* "`E|X|^r < ∞`" is `Integrable (fun x ↦ |x| ^ r) P_{q,ϖ}` (`Real.rpow`; the function is
  continuous, so integrability is the finiteness of the moment), for every real `r`, as the paper
  states it without a range for `r` (for `r ≤ 0` both sides hold, since `|X| ≥ 1`). -/
theorem Incognita.Statements.P004.pareto_law {q ϖ : ℝ} (hq : 1 < q) (hϖ0 : 0 < ϖ)
    (hϖ1 : ϖ < (q - 1) / (2 * q - 1)) :
    Incognita.StochasticBandits.paretoLowerLaw q ϖ ∈ Incognita.StochasticBandits.semiBoundedLaws ∧
      ∫ x, id x ∂(Incognita.StochasticBandits.paretoLowerLaw q ϖ) =
        1 - ϖ * (2 * q - 1) / (q - 1) ∧
      0 < 1 - ϖ * (2 * q - 1) / (q - 1) ∧ 1 - ϖ * (2 * q - 1) / (q - 1) < 1 ∧
      ∀ r : ℝ, MeasureTheory.Integrable (fun x ↦ |x| ^ r)
          (Incognita.StochasticBandits.paretoLowerLaw q ϖ) ↔ r < q := by
  sorry
