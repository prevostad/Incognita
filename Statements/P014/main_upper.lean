/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # P014, `thm:main`(ii): one learner attains the bound on all grids

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:main`(ii)] Let `g` be a grid with `limsup_ℓ x_ℓ < ∞` and
`B_ℓ / log t_ℓ → ∞`. The learner `TA₃` is consistent at the batch ends of `g` and, for every `ν ∈ 𝒫`
and every sub-optimal arm `a`, `E_ν[N_a(t_ℓ)] / log t_{ℓ+2} → 1 / 𝒦_a`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* `limsup x_ℓ < ∞` is written as in `Incognita.Statements.P014.main_lower`, and
  `B_ℓ = t_ℓ - t_{ℓ-1}` is a difference of real numbers.
* `TA₃` run on `g` is `ta3 e g`. The numbering `e` of the arms is the fixed order of Definition
  `def:algo`; the claims hold for each of them. `[Nonempty α]` is implied by `hK`.
* That `TA₃` belongs to `𝓜_3` is in `Incognita.Statements.P014.learners_infoModel`. It depends on
  `K` only by its definition, which has no other argument than `e` and the grid. -/
theorem Incognita.Statements.P014.main_upper {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    (g : Grid (Fintype.card α)) (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop) :
    IsConsistentAtBatchEnds (ta3 e g) g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (ta3 e g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))) atTop
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) := by
  sorry
