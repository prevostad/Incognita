/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P006.UCB
public import Incognita.TransferBandits.StructuredModel

/-! # P018, `lem:ucb`: the regret of UCB1 for at most `T` rounds

The expected numbers of pulls are nondecreasing in the number of rounds, and those after `T` rounds
are bounded by [INC-P006]: UCB1 is uniformly super-fast convergent on the laws on `[0, 1]`. -/

@[expose] public section

open Bandits Learning Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P018

/-- [INC-P018, Lemma `lem:ucb`] For every `θ ∈ Θ` there is a constant `C_θ` such that, for all
`T ≥ 3` and `1 ≤ n ≤ T`, UCB1 run for `n` rounds with the laws `ν_{θ,k}` has an expected regret of
at most `C_θ log T`. The proof uses neither `K ≥ 2` nor `n ≥ 1`. -/
@[nolint unusedArguments]
theorem ucb_regret {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (_hK : 2 ≤ Fintype.card α) (M : StructuredModel Θ α ι) (θ : Θ) :
    ∃ C : ℝ, ∀ (e : Fin (Fintype.card α) ≃ α) (T n : ℕ), 3 ≤ T → 1 ≤ n → n ≤ T →
      ∫ ω, regret (M.target θ) IT.action n ω
        ∂(trajMeasure (BatchedBandits.ucbAlg e) (Environment.bandit (M.target θ))) ≤
          C * Real.log T := by
  refine ⟨∑ k, gap (M.target θ) k * ((2 * Fintype.card α + 18) / gap (M.target θ) k ^ 2),
    fun e T n hT _ hn ↦ ?_⟩
  rw [integral_regret_eq_sum_gap_mul_integral_pullCount (fun n ↦ IT.measurable_action n),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rcases (gap_nonneg (ν := M.target θ) (a := k)).eq_or_lt with h0 | h0
  · simp [← h0]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  have h1 := P006.isUniformlySuperFastConvergent_ucbAlg e (M.target θ)
    (fun a ↦ ⟨inferInstance, (M.target_mem θ).2 a⟩) k h0 T (by omega)
  rw [div_mul_eq_mul_div]
  refine le_trans (MeasureTheory.integral_mono
    (integrable_pullCount (fun n ↦ IT.measurable_action n) k n)
    (integrable_pullCount (fun n ↦ IT.measurable_action n) k T) fun ω ↦ ?_) h1
  exact_mod_cast pullCount_mono k hn ω

end Incognita.P018
