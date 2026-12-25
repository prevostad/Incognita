/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, `cor:liminf`: a learner whose lower limit is `x / 𝒦_a`

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Corollary `cor:liminf`, the learner] Let `x ∈ (1, ∞)` and let `g` be a grid with
`x_ℓ → x`. There is a learner, batched on `g` and consistent at the batch ends of `g`, such that,
for every `ν ∈ 𝒫` and every sub-optimal arm `a`, `liminf_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ = x / 𝒦_a`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. `x_ℓ` is `g.ratio ℓ`, and `liminf u_ℓ = L` is the
conjunction of `liminf u_ℓ ≥ L` and `liminf u_ℓ ≤ L`, written as there. The two other sentences of
the corollary are `Incognita.Statements.P014.liminf_lower`. -/
theorem Incognita.Statements.P014.liminf_attained {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α)) {x : ℝ}
    (hx : 1 < x) (hg : Tendsto g.ratio atTop (nhds x)) :
    ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        (∀ c < x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ)) ∧
        ∀ c > x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∃ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ) < c := by
  sorry
