/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Benchmark
public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, `thm:allgrids`(i): the lower bound on the regret for any batch lengths

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:allgrids`(i)] Let `g` be a grid with `limsup_ℓ x_ℓ < ∞`, `π` a learner
batched on `g` and consistent at its batch ends, and `ν ∈ 𝒫` with a sub-optimal arm and
`R_ν(t_ℓ) = O(log t_ℓ)`. For every constant window `ϑ`, `liminf_ℓ R_ν(t_ℓ) / Γ_ℓ(ϑ) ≥ 1`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* `limsup x_ℓ < ∞` is `∃ X, ∀ᶠ ℓ in atTop, x_ℓ ≤ X`, as in `Incognita.Statements.P014.main_lower`,
  and the regret is `R_ν(t) = ∑_c Δ_c E_ν[N_c(t)]`, as in
  `Incognita.Statements.P014.main_regret_lower`.
* `Γ_ℓ(ϑ)` is `benchmark g ν ϑ ℓ`. It is positive for `ℓ ≥ 1`
  (`Incognita.Statements.P014.benchmark_properties`), so that the quotient is not a junk value.
* A constant window is `fun _ ↦ w` with `w > 0`; it is a window by
  `Incognita.BatchedBandits.Grid.isWindow_const`. -/
theorem Incognita.Statements.P014.allgrids_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a)
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ))
    {w : ℝ} (hw : 0 < w) :
    ∀ c' < (1 : ℝ), ∀ᶠ ℓ in atTop,
      c' < (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / benchmark g ν (fun _ ↦ w) ℓ := by
  sorry
