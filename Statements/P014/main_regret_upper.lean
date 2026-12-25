/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # P014, `thm:main`(iii): the regret of `TA₃`

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:main`(iii), limit] Let `g` be a grid with `limsup_ℓ x_ℓ < ∞` and
`B_ℓ / log t_ℓ → ∞`. For every `ν ∈ 𝒫`, the regret of `TA₃` satisfies
`R_ν(t_ℓ) / log t_{ℓ+2} → S(ν)`, with `S(ν) = ∑_{a : Δ_a > 0} Δ_a / 𝒦_a`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The grid and the learner are written as in
`Incognita.Statements.P014.main_upper`, the regret as in
`Incognita.Statements.P014.main_regret_lower`. -/
theorem Incognita.Statements.P014.main_regret_upper {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    (g : Grid (Fintype.card α)) (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop) :
    ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α →
      Tendsto (fun ℓ ↦ (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (ta3 e g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))) atTop
        (nhds (∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
          gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) := by
  sorry
