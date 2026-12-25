/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # P014, `thm:conv`: convergent ratios, no knowledge of the grid

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:conv`] Let `x ∈ [1, ∞)` and let `g` be a grid with `x_ℓ → x`. The
learner `TA₀` is consistent at the batch ends of `g` and, for every `ν ∈ 𝒫` and every sub-optimal
arm `a`, `limsup_{t → ∞} E_ν[N_a(t)] / log t ≤ x² / 𝒦_a` and `E_ν[N_a(t_ℓ)] / log t_ℓ → x² / 𝒦_a`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* `TA₀` run on `g` is `ta0Adaptive e g`; `e` and `[Nonempty α]` are as in
  `Incognita.Statements.P014.main_upper`.
* The first claim is over all the rounds: the paper's `N_a(t)` is `pullCount IT.action a t`.
* That `TA₀` belongs to `𝓜_0` is in `Incognita.Statements.P014.learners_infoModel`. It depends on
  `K` only by its definition. -/
theorem Incognita.Statements.P014.convergent_uninformed {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    (g : Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (nhds x)) :
    IsConsistentAtBatchEnds (ta0Adaptive e g) g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        (∀ c > x ^ 2 /
            (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in atTop, (∫ ω, (pullCount IT.action a t ω : ℝ)
            ∂(trajMeasure (ta0Adaptive e g) (Environment.bandit ν))) / Real.log t < c) ∧
        Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (ta0Adaptive e g) (Environment.bandit ν))) / Real.log (g.t ℓ)) atTop
          (nhds (x ^ 2 /
            (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) := by
  sorry
