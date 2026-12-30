/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, after `cor:twofull`: the optimal batch-end constant of `Θ_{q,r}`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`), for the entry
SC2 of its `statement-corrections.md`; its docstring gives the statement in words and every
difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:twofull`, the bounds on `κ` in the text after it] Let
`0 < q < 1/2 < r < 1`. For every `x ∈ (1, ∞)` and every grid with ratio limit `x`, the optimal
batch-end constant `κ(θ^q)` of the class `Θ_{q,r}` satisfies
`x² (1/2 - q) / (kl(q, r) + 2 (x - 1) Bh_{q,r}) ≤ κ(θ^q) ≤ x (1/2 - q) / Ch⋆_{q,r}`, and it is
strictly above `x C(θ^q)`.

Differences of form with the paper: `κ(θ^q)` (Definition `def:kappa`) is
`batchEndConstant Θ g (twoArmInstance q)`, which depends on the grid. `Θ_{q,r}`, `Bh_{q,r}` and
`Ch⋆_{q,r}` are written as in `Incognita.Statements.P012.twoFull_constants`, by which
`Bh_{q,r}, Ch⋆_{q,r} ∈ (0, ∞)`. The inequalities are in `ℝ≥0∞`. -/
theorem Incognita.Statements.P012.twoFull_batchEndConstant {q r : unitInterval}
    (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) < 1 / 2)
    (hr2 : 1 / 2 < (r : ℝ)) (hr : (r : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance q,
      Incognita.BatchedBandits.twoArmInstance r})
    {Bh Chs : ENNReal} (hBh : Bh = Incognita.BatchedBandits.chernoffCoeff (1 / 2)
      (Incognita.BatchedBandits.twoArmInstance q false)
      (Incognita.BatchedBandits.twoArmInstance r false))
    (hChs : Chs = ⨆ s ∈ Set.Icc (0 : ℝ) 1,
      Incognita.BatchedBandits.chernoffCoeff s
        (Incognita.BatchedBandits.twoArmInstance q false)
        (Incognita.BatchedBandits.twoArmInstance r false))
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
        (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh) ≤
      Incognita.BatchedBandits.batchEndConstant Θ g (Incognita.BatchedBandits.twoArmInstance q) ∧
    Incognita.BatchedBandits.batchEndConstant Θ g (Incognita.BatchedBandits.twoArmInstance q) ≤
      ENNReal.ofReal (x * (1 / 2 - q)) / Chs ∧
    ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ
        (Incognita.BatchedBandits.twoArmInstance q) <
      Incognita.BatchedBandits.batchEndConstant Θ g
        (Incognita.BatchedBandits.twoArmInstance q) := by
  sorry
