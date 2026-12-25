/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Benchmark
public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, `thm:allgrids`(ii): one learner for any batch lengths

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:allgrids`(ii)] Let `g` be a grid with `limsup_ℓ x_ℓ < ∞`. For every
window `ϑ` with `ϑ_ℓ → ∞` there is a learner, batched on `g` and consistent at the batch ends of
`g`, such that `limsup_ℓ R_ν(t_ℓ) / Γ_ℓ(ϑ) ≤ 1` for every `ν ∈ 𝒫` with a sub-optimal arm.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The ratios, the regret and `Γ_ℓ(ϑ)` are written as
in `Incognita.Statements.P014.allgrids_lower`, and a window is `g.IsWindow ϑ`. The learner is chosen
before `ν`; it may depend on `g` and on `ϑ`. -/
theorem Incognita.Statements.P014.allgrids_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    {ϑ : ℕ → ℝ} (hϑ : g.IsWindow ϑ) (hϑtop : Tendsto ϑ atTop atTop) :
    ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → (∃ a : α, 0 < gap ν a) →
        ∀ c' > (1 : ℝ), ∀ᶠ ℓ in atTop,
          (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / benchmark g ν ϑ ℓ < c' := by
  sorry
