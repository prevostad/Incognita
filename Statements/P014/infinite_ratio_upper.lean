/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, `cor:infinite`(ii): one batch ahead, up to a slowly diverging factor

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Corollary `cor:infinite`(ii)] Let `g` be a grid with `x_ℓ → ∞`,
`B_ℓ / log t_{ℓ+2} → ∞` and `log log t_{ℓ+2} / log t_ℓ → 0`. For every sequence `ϑ_ℓ → ∞` there is a
learner, batched on `g` and consistent at the batch ends of `g`, such that, for every `ν ∈ 𝒫` and
every sub-optimal arm `a`, `E_ν[N_a(t_ℓ)] ≤ ϑ_ℓ log t_{ℓ+1}` for every `ℓ` large enough.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The hypotheses on the grid are written as in
`Incognita.Statements.P014.infinite_ratio_lower`. The rank from which the bound holds may depend on
`ν` and `a`, the learner does not. -/
theorem Incognita.Statements.P014.infinite_ratio_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : Tendsto g.ratio atTop atTop)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop)
    (hloglog : Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop
      (nhds 0))
    {ϑ : ℕ → ℝ} (hϑ : Tendsto ϑ atTop atTop) :
    ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) ≤ ϑ ℓ * Real.log (g.t (ℓ + 1)) := by
  sorry
