/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, `cor:critical`: the condition on the batch lengths has the
right scale

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Corollary `cor:critical`] Let `C > 0`. There is a grid `g` with `limsup_ℓ x_ℓ = 2`
and `B_ℓ ≥ C log t_{ℓ-1}` for every `ℓ ≥ 2` such that, for every learner batched on `g` and
consistent at its batch ends, every `ν ∈ 𝒫` and every sub-optimal arm `a`,
`limsup_ℓ E_ν[N_a(t_ℓ)] / log t_{ℓ+2} ≥ 2 / 𝒦_a`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* `x_ℓ` is `g.ratio ℓ`. `limsup_ℓ x_ℓ = 2` is taken in `EReal`, as in `gridClass`.
* `B_ℓ = t_ℓ - t_{ℓ-1}` is a difference of real numbers.
* The grid is chosen after the set `α` of arms and `C`, before the learner, `ν` and `a`. -/
theorem Incognita.Statements.P014.critical_batch_lengths {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {C : ℝ} (hC : 0 < C) :
    ∃ g : Grid (Fintype.card α),
      limsup (fun ℓ ↦ (g.ratio ℓ : EReal)) atTop = ((2 : ℝ) : EReal) ∧
      (∀ ℓ, 2 ≤ ℓ → C * Real.log (g.t (ℓ - 1)) ≤ (g.t ℓ : ℝ) - g.t (ℓ - 1)) ∧
      ∀ alg : Algorithm Unit α ℝ, IsBatched alg g →
        IsConsistentAtBatchEnds alg g (unitBandits α) →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
          ∀ c < 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
            ∃ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
              ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) := by
  sorry
