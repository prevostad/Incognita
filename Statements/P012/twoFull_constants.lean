/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, `cor:twofull`: the class `Θ_{q,r}`, its constants and item (iii)

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:twofull`, the class and the constants, and (iii)] Let
`0 < q < 1/2 < r < 1`. The class `Θ_{q,r} = {θ^q, θ^r}` satisfies Assumption `ass:class`,
`C(θ^q) = (1/2 - q) / kl(q, r)`, `0 < 2 Bh_{q,r} < kl(q, r)`, and (iii)
`Bh_{q,r} ≤ Ch⋆_{q,r} ≤ 2 Bh_{q,r}`.

Differences of form with the paper: `Θ_{q,r}` is `{twoArmInstance q, twoArmInstance r}` on the arms
`Bool`, as in `Incognita.Statements.P012.twoInstance_constants`: arm `1` of the paper is `true`, arm
`2` is `false`, whose law is `Ber(q)`, respectively `Ber(r)`. `Θ_{q,r}`,
`Bh_{q,r} = Ch_{1/2}(Ber(q), Ber(r))` and `Ch⋆_{q,r} = max_{s ∈ [0, 1]} Ch_s(Ber(q), Ber(r))` are
the variables `Θ`, `Bh` and `Chs`, given by their defining equations, in `ℝ≥0∞`. The maximum of
Definition `def:qr` is written as a supremum, and the statement says that it is attained. `kl` is
LMLExplore's `klBer` -/
theorem Incognita.Statements.P012.twoFull_constants {q r : unitInterval}
    (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) < 1 / 2)
    (hr2 : 1 / 2 < (r : ℝ)) (hr : (r : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance q,
      Incognita.BatchedBandits.twoArmInstance r})
    {Bh : ENNReal} (hBh : Bh = Incognita.BatchedBandits.chernoffCoeff (1 / 2)
      (Incognita.BatchedBandits.twoArmInstance q false)
      (Incognita.BatchedBandits.twoArmInstance r false))
    {Chs : ENNReal} (hChs : Chs = ⨆ s ∈ Set.Icc (0 : ℝ) 1,
      Incognita.BatchedBandits.chernoffCoeff s
        (Incognita.BatchedBandits.twoArmInstance q false)
        (Incognita.BatchedBandits.twoArmInstance r false)) :
    Incognita.BatchedBandits.IsStructuredClass Θ ∧
    Incognita.BatchedBandits.structuredConstant Θ (Incognita.BatchedBandits.twoArmInstance q) =
      ENNReal.ofReal (1 / 2 - q) / LMLExplore.klBer q r ∧
    0 < 2 * Bh ∧ 2 * Bh < LMLExplore.klBer q r ∧
    -- the maximum of `def:qr` is attained
    (∃ s ∈ Set.Icc (0 : ℝ) 1, Incognita.BatchedBandits.chernoffCoeff s
      (Incognita.BatchedBandits.twoArmInstance q false)
      (Incognita.BatchedBandits.twoArmInstance r false) = Chs) ∧
    -- (iii)
    Bh ≤ Chs ∧ Chs ≤ 2 * Bh := by
  sorry
