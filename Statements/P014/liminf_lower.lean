/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, `cor:liminf`: the smallest lower limits

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Corollary `cor:liminf`, "This is the smallest value possible for a consistent
learner" and the last sentence] Let `x ∈ (1, ∞)`, let `g` be a grid with `x_ℓ → x`, let `π` be a
learner batched on `g` and consistent at its batch ends, `ν ∈ 𝒫` and `a` a sub-optimal arm. Then
`liminf_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ ≥ x / 𝒦_a`. If moreover `E_ν[N_a(t_ℓ)] = O(log t_ℓ)`, then
`liminf_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ ≥ x² / 𝒦_a`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* `x_ℓ` is `g.ratio ℓ`. The learner is batched on `g`: the corollary says "a consistent learner",
  and the learners of the paper on a grid `g` are batched on `g`.
* "The smallest value possible" is this lower bound together with
  `Incognita.Statements.P014.liminf_attained`. -/
theorem Incognita.Statements.P014.liminf_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α)) {x : ℝ}
    (hx : 1 < x) (hg : Tendsto g.ratio atTop (nhds x))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) :
    (∀ c < x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ)) ∧
    ((∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) →
      ∀ c < x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ)) := by
  sorry
