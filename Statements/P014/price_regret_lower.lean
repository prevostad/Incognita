/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses

/-! # P014, `thm:price`(iii): the lower bounds for the regret

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:price`(iii), lower bound] Let `X ≥ 1` and `p_k` be as in
`thm:price`(i). For every `k ≥ 0`, every `Π ∈ 𝓜_k` consistent at the batch ends of every grid of
`𝒢_X` and every `ν ∈ 𝒫` with a sub-optimal arm,
`sup_{g ∈ 𝒢_X} limsup_ℓ R_{ν,π^g}(t_ℓ) / (S(ν) log t_{ℓ+2}) ≥ p_k`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The classes, the models and `p_k` are written as in
`Incognita.Statements.P014.price_lower`, the regret and `S(ν)` as in
`Incognita.Statements.P014.main_regret_lower`. The factor of the regret is `worstFactor`, the
supremum over the class of the upper limits, in `[0, ∞]`; `S(ν) ∈ (0, ∞)` since `ν` has a
sub-optimal arm. -/
theorem Incognita.Statements.P014.price_regret_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X : ℝ} (hX : 1 ≤ X) (k : ℕ)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ gridClass (Fintype.card α) X, IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hsub : ∃ a : α, 0 < gap ν a) :
    ENNReal.ofReal (if k ≤ 1 then X ^ 2 else if k = 2 then X else 1) ≤
      worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
        (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (π g) (Environment.bandit ν))) /
        ((∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
          gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal) *
          Real.log (g.t (ℓ + 2)))) := by
  sorry
