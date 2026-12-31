/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, after `cor:twofull`: the limits of the bounds on `κ(θ^q)` divided by `x`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`), for the entry
SC5 of its `statement-corrections.md`; its docstring gives the statement in words and every
difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:twofull`, the limits of the two bounds on `κ` in the text after it]
Let `0 < q < 1/2 < r < 1`. The bounds of `κ(θ^q)` in the text after the corollary are
`x² (1/2 - q) / (kl(q, r) + 2 (x - 1) Bh_{q,r})` and `x (1/2 - q) / Ch⋆_{q,r}`. Divided by `x`, they
tend, as `x → ∞`, to `(1/2 - q) / (2 Bh_{q,r})` and `(1/2 - q) / Ch⋆_{q,r}`; the second one, divided
by `x`, is equal to its limit for every `x > 0`.

Differences of form with the paper: the two bounds are the expressions of
`Incognita.Statements.P012.twoFull_batchEndConstant`, which says that they bound `κ(θ^q)`, with
`Bh_{q,r}` and `Ch⋆_{q,r}` written as there; `x` tends to infinity in `ℝ`. The quotients and the
limits are in `ℝ≥0∞`; by `Incognita.Statements.P012.twoFull_constants`,
`0 < 2 Bh_{q,r} < kl(q, r)` and `Bh_{q,r} ≤ Ch⋆_{q,r} ≤ 2 Bh_{q,r}`, so the two limits are positive
and finite. The equality for every `x > 0` is immediate; the paper does not print it. -/
theorem Incognita.Statements.P012.twoFull_bounds_tendsto {q r : unitInterval}
    (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) < 1 / 2)
    (hr2 : 1 / 2 < (r : ℝ)) (hr : (r : ℝ) < 1)
    {Bh Chs : ENNReal} (hBh : Bh = Incognita.BatchedBandits.chernoffCoeff (1 / 2)
      (Incognita.BatchedBandits.twoArmInstance q false)
      (Incognita.BatchedBandits.twoArmInstance r false))
    (hChs : Chs = ⨆ s ∈ Set.Icc (0 : ℝ) 1,
      Incognita.BatchedBandits.chernoffCoeff s
        (Incognita.BatchedBandits.twoArmInstance q false)
        (Incognita.BatchedBandits.twoArmInstance r false)) :
    Filter.Tendsto (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
        (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh) / ENNReal.ofReal x)
      Filter.atTop (nhds (ENNReal.ofReal (1 / 2 - q) / (2 * Bh))) ∧
    (∀ x : ℝ, 0 < x → ENNReal.ofReal (x * (1 / 2 - q)) / Chs / ENNReal.ofReal x =
      ENNReal.ofReal (1 / 2 - q) / Chs) ∧
    Filter.Tendsto (fun x : ℝ ↦ ENNReal.ofReal (x * (1 / 2 - q)) / Chs / ENNReal.ofReal x)
      Filter.atTop (nhds (ENNReal.ofReal (1 / 2 - q) / Chs)) := by
  sorry
