/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, `cor:contrast`: the count at `θ°` for the class of all laws

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:contrast`, first claim] Take a grid with ratio limit `x > 1`. Every
learner batched on the grid and consistent at its batch ends on `𝒫` has
`limsup_ℓ E_{θ°}[N_2(t_ℓ)] / log t_ℓ ≥ x² / log 2`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`, with the class `𝒫`
(`unitBandits Bool`) in place of `Θ`. `θ°` is `twoArmInstance 0`, on the arms `Bool`, and the arm
`2` is `false`. The parameter `p` of the class `Θ_p` does not occur in this claim. -/
theorem Incognita.Statements.P012.contrast_count_lower
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit Bool ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      (Incognita.BatchedBandits.unitBandits Bool)) :
    ENNReal.ofReal (x ^ 2 / Real.log 2) ≤
      Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal (
        (∫ ω, (Learning.pullCount Learning.IT.action false (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure alg
              (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance 0)))) /
          Real.log (g.t ℓ))) Filter.atTop := by
  sorry
