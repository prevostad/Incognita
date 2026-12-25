/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, `cor:infinite`(iii): the least value at every other end

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Corollary `cor:infinite`(iii)] Let `g` be a grid with `x_ℓ → ∞`,
`B_ℓ / log t_{ℓ+2} → ∞` and `log log t_{ℓ+2} / log t_ℓ → 0`. There is a learner, batched on `g` and
consistent at the batch ends of `g`, such that, for every `ν ∈ 𝒫` and every sub-optimal arm `a`,
`E_ν[N_a(t_ℓ)] / log t_{ℓ+1} → 1 / 𝒦_a` along the even `ℓ` and
`E_ν[N_a(t_ℓ)] / log t_{ℓ+2} → 1 / 𝒦_a` along the odd `ℓ`; and there is another one with the
parities exchanged.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* The hypotheses on the grid are written as in `Incognita.Statements.P014.infinite_ratio_lower`.
* The limit along the even `ℓ` is the limit in `m` at `ℓ = 2 m`, and the limit along the odd `ℓ` the
  limit in `m` at `ℓ = 2 m + 1`: the denominators `log t_{ℓ+1}` and `log t_{ℓ+2}` are `log t_{2m+1}`
  and `log t_{2m+3}`, and `log t_{2m+2}` twice when the parities are exchanged.
* "Another one": the two learners differ, since `x_ℓ → ∞` makes their limits incompatible. -/
theorem Incognita.Statements.P014.infinite_ratio_parity {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : Tendsto g.ratio atTop atTop)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop)
    (hloglog : Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop
      (nhds 0)) :
    (∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        Tendsto (fun m : ℕ ↦ (∫ ω, (pullCount IT.action a (g.t (2 * m)) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (2 * m + 1))) atTop
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
        Tendsto (fun m : ℕ ↦ (∫ ω, (pullCount IT.action a (g.t (2 * m + 1)) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (2 * m + 3))) atTop
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal))) ∧
    ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        Tendsto (fun m : ℕ ↦ (∫ ω, (pullCount IT.action a (g.t (2 * m + 1)) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (2 * m + 2))) atTop
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
        Tendsto (fun m : ℕ ↦ (∫ ω, (pullCount IT.action a (g.t (2 * m)) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (2 * m + 2))) atTop
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) := by
  sorry
