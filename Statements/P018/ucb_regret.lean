/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.ExampleLearners
public import Incognita.TransferBandits.StructuredModel

/-! # P018, `lem:ucb`: the regret of UCB1 for at most `T` rounds -/

@[expose] public section

open Bandits Learning Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:ucb`] For every `θ ∈ Θ` there is a constant `C_θ` such that, for all
`T ≥ 3` and `1 ≤ n ≤ T`, UCB1 run for `n` rounds with the laws `ν_{θ,k}` has an expected regret of
at most `C_θ log T`.

Form: UCB1 is `ucbAlg e` of [INC-P006], where `e` is the order of the arms (first pulls, ties);
the constant does not depend on it. The regret is LML's `regret`, under the law `trajMeasure` of
the interaction. The lemma does not use `ass:model`. -/
theorem ucb_regret {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) (M : StructuredModel Θ α ι) (θ : Θ) :
    ∃ C : ℝ, ∀ (e : Fin (Fintype.card α) ≃ α) (T n : ℕ), 3 ≤ T → 1 ≤ n → n ≤ T →
      ∫ ω, regret (M.target θ) IT.action n ω
        ∂(trajMeasure (BatchedBandits.ucbAlg e) (Environment.bandit (M.target θ))) ≤
          C * Real.log T := by
  sorry

end Incognita.Statements.P018
