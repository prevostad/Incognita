/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # P014, `thm:price`(iii): the learners that attain the price for the regret

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:price`(iii), equality] Let `X ≥ 1`. For every `ν ∈ 𝒫` with a sub-optimal
arm, the factor of the regret `sup_{g ∈ 𝒢_X} limsup_ℓ R_{ν,π^g}(t_ℓ) / (S(ν) log t_{ℓ+2})` is `X²`
for `TA₀^X`, `X` for `TA₂^X` and `1` for `TA₃`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The factor is written as in
`Incognita.Statements.P014.price_regret_lower`. The learners, their models and their consistency on
the grids of `𝒢_X` are in `Incognita.Statements.P014.price_attained`. -/
theorem Incognita.Statements.P014.price_regret_attained {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {X : ℝ} (hX : 1 ≤ X)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a) :
    worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
        (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (ta0 e X g) (Environment.bandit ν))) /
        ((∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
          gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal) *
          Real.log (g.t (ℓ + 2)))) =
      ENNReal.ofReal (X ^ 2) ∧
    worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
        (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (ta2 e X g) (Environment.bandit ν))) /
        ((∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
          gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal) *
          Real.log (g.t (ℓ + 2)))) =
      ENNReal.ofReal X ∧
    worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
        (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (ta3 e g) (Environment.bandit ν))) /
        ((∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
          gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal) *
          Real.log (g.t (ℓ + 2)))) =
      1 := by
  sorry
