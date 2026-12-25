/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, `cor:infinite`(i): the lower bounds when the ratios tend to infinity

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Corollary `cor:infinite`(i)] Let `g` be a grid with `x_ℓ → ∞`,
`B_ℓ / log t_{ℓ+2} → ∞` and `log log t_{ℓ+2} / log t_ℓ → 0`. For every learner batched on `g` and
consistent at its batch ends, every `ν ∈ 𝒫` and every sub-optimal arm `a`,
`liminf_ℓ E_ν[N_a(t_ℓ)] / log t_{ℓ+1} ≥ 1 / 𝒦_a` and `limsup_ℓ E_ν[N_a(t_ℓ)] / log t_{ℓ+1} = ∞`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* `x_ℓ` is `g.ratio ℓ` and `B_ℓ = t_ℓ - t_{ℓ-1}` is a difference of real numbers.
* `limsup u_ℓ = ∞` is `∀ c, ∃ᶠ ℓ in atTop, c < u_ℓ`.
* The learner is quantified in the conclusion, as in the paper, where the hypotheses of the
  corollary are those on the grid. That a consistent learner batched on `g` exists is a part of
  `Incognita.Statements.P014.infinite_ratio_upper`. -/
theorem Incognita.Statements.P014.infinite_ratio_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : Tendsto g.ratio atTop atTop)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop)
    (hloglog : Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop
      (nhds 0)) :
    ∀ alg : Algorithm Unit α ℝ, IsBatched alg g →
      IsConsistentAtBatchEnds alg g (unitBandits α) →
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        (∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 1))) ∧
        ∀ c : ℝ, ∃ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 1)) := by
  sorry
