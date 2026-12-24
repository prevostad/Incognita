/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitTvDual

/-! # P013, thm:tv-dual (a): the explicit value of the dual integrand

[INC-P013, Theorem (thm:tv-dual), item (a)]. Let `x, c > 0`. For all `p, p' ≥ 0` and all
`A, v, η ∈ ℝ` with `η ≥ 0`, `v ≥ 0`, `A + η ≥ 0` and `A + v ≥ 0`, the feasible interval of the
supremum `Φ_{x,c}(p, p'; A, v, η)` is nonempty, and `Φ_{x,c}(p, p'; A, v, η)` equals
* `x p log ((A + η)/x) + c p' log ((v - η)/c)` if `v > η` and `(v - η) x p > (A + η) c p'`;
* `x p log (A/x) + c p' log (v/c)` if `A > 0` and `v x p < A c p'`;
* `x p log (p (A + v)/(x p + c p')) + c p' log (p' (A + v)/(x p + c p'))` otherwise (read as `0`
  when `x p + c p' = 0`).

Form: the values are in `EReal`, with `ENNReal.log` for the logarithm (`log 0 = -∞`) and
`0 * (-∞) = 0`, the paper's conventions. In the third case, `x p + c p' = 0` means `p = p' = 0`, and
both products are then `0`: the paper's reading needs no separate case. The other data of the
theorem (`ν_a`, `ν'_a`, `μ`, `L_a`) do not enter item (a).
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P013

/-- [INC-P013, Theorem `thm:tv-dual`(a)] The three regimes of `Φ_{x,c}(p, p'; A, v, η)`. -/
theorem tv_dual_integrand {x c : ℝ} (hx : 0 < x) (hc : 0 < c) {p p' A v η : ℝ} (hp : 0 ≤ p)
    (hp' : 0 ≤ p') (hη : 0 ≤ η) (hv : 0 ≤ v) (hAη : 0 ≤ A + η) (hAv : 0 ≤ A + v) :
    (tvDualFeasible A v η).Nonempty ∧
    (η < v ∧ (A + η) * (c * p') < (v - η) * (x * p) →
      tvDualIntegrand x c p p' A v η =
        ((x * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ((A + η) / x)) +
          ((c * p' : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ((v - η) / c))) ∧
    (0 < A ∧ v * (x * p) < A * (c * p') →
      tvDualIntegrand x c p p' A v η =
        ((x * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (A / x)) +
          ((c * p' : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (v / c))) ∧
    (¬(η < v ∧ (A + η) * (c * p') < (v - η) * (x * p)) →
      ¬(0 < A ∧ v * (x * p) < A * (c * p')) →
      tvDualIntegrand x c p p' A v η =
        ((x * p : ℝ) : EReal) *
            ENNReal.log (ENNReal.ofReal (p * (A + v) / (x * p + c * p'))) +
          ((c * p' : ℝ) : EReal) *
            ENNReal.log (ENNReal.ofReal (p' * (A + v) / (x * p + c * p')))) := by
  sorry

end Incognita.Statements.P013
