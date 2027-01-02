/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustExponent

/-! # P021, cor:sharp (i): the ratio for a Bernoulli law

[INC-P021, Corollary (cor:sharp), item (i)]. If `ν_1 = Ber(μ_1)` and `0 < μ_(2) < μ_1 < 1`, then
`r = log (1 - μ_1) / log (1 - μ_(2))`.

Form: `r` is `lowStartRatio`, which depends on the instance through the law `ν_1` and the level
`μ_(2)` only, so the statement is about a Bernoulli law of mean `p` and a level `m`. It is an
equality in `[0, ∞]`. `Ber(1, 0, p)` is the Bernoulli law of mean `p`, on `{0, 1}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped unitInterval

namespace Incognita.Statements.P021

/-- [INC-P021, Corollary `cor:sharp`(i)] **The ratio for a Bernoulli law**: if the best arm has the
law `Ber(p)` and the second best mean is `m ∈ (0, p)`, then `r = log (1 - p) / log (1 - m)`. -/
theorem bernoulli_ratio {p : I} {m : ℝ} (hm : 0 < m) (hmp : m < p) (hp : (p : ℝ) < 1) :
    lowStartRatio Ber((1 : ℝ), 0, p) m =
      ENNReal.ofReal (Real.log (1 - p) / Real.log (1 - m)) := by
  sorry

end Incognita.Statements.P021
