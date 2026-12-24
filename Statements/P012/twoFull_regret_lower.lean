/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, `cor:twofull`(i): the constant of `Θ_{q,r}` is above `x C(θ^q)`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:twofull`(i)] Let `0 < q < 1/2 < r < 1`. For every `x ∈ (1, ∞)` and
every grid with ratio limit `x`, every learner batched on the grid and consistent at its batch ends
on `Θ_{q,r}` has
`limsup_ℓ R_{θ^q}(t_ℓ) / log t_ℓ ≥ x² (1/2 - q) / (kl(q, r) + 2 (x - 1) Bh_{q,r}) > x C(θ^q)`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`; `Θ_{q,r}` and
`Bh_{q,r}` are written as in `Incognita.Statements.P012.twoFull_constants`. The two inequalities are
in `ℝ≥0∞` -/
theorem Incognita.Statements.P012.twoFull_regret_lower {q r : unitInterval}
    (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) < 1 / 2)
    (hr2 : 1 / 2 < (r : ℝ)) (hr : (r : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance q,
      Incognita.BatchedBandits.twoArmInstance r})
    {Bh : ENNReal} (hBh : Bh = Incognita.BatchedBandits.chernoffCoeff (1 / 2)
      (Incognita.BatchedBandits.twoArmInstance q false)
      (Incognita.BatchedBandits.twoArmInstance r false))
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit Bool ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ) :
    ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
        (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh) ≤
      Filter.limsup (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance q) b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg
                (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance q)))) /
          Real.log (g.t ℓ))) Filter.atTop ∧
    ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ
        (Incognita.BatchedBandits.twoArmInstance q) <
      ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
        (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh) := by
  sorry
