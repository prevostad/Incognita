/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P000, `lem:twobatches`(ii): two batches ahead, in expectation

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:twobatches`(ii)] Let the grid have `liminf_ℓ B_ℓ / t_ℓ > 0`, let the
learner be batched and consistent on `𝒫`, let `ν ∈ 𝒫` and let `a` be a sub-optimal arm. If
`E_ν[N_a(t_ℓ)] = O(log t_(ℓ+1))`, then
`liminf_ℓ E_ν[N_a(t_(ℓ-1))] / log t_(ℓ+1) ≥ 1 / d_a`, with `d_a = 𝒦_inf(ν_a, m⋆)`.

Differences of form with the paper (common to the frozen statements of P000, as in
`Incognita.Statements.P000.one_batch_ahead`):
* Arms: a finite type `α` with the discrete σ-algebra (`Fintype α`, `MeasurableSingletonClass α`),
  `K = Fintype.card α ≥ 2` (`hK`); `DecidableEq α` is needed to count pulls.
* Grid: `g : Grid (Fintype.card α)` [INC-P006]: batch ends `0 = t 0 < t 1 < ⋯` with
  `t 1 ≥ max(2, K)`; `log t_ℓ` is `Real.log (g.t ℓ)`. Rounds are numbered from `0`; quantities at
  the batch ends are unchanged: the paper's `N_c(t_ℓ)` is `pullCount IT.action c (g.t ℓ)`, and
  `E_ν` is the integral under `trajMeasure alg (Environment.bandit ν)`.
* Instances: `ν : Kernel α ℝ` in `unitBandits α`, the class `𝒫`; `[IsMarkovKernel ν]` is implied
  by `ν ∈ unitBandits α` and only makes `Environment.bandit ν` well formed. A sub-optimal arm is
  `0 < Bandits.gap ν a`.
* `d_a = 𝒦_inf(ν_a, m⋆)` is `(LMLExplore.Bandits.dInf unitLaws (ν a) m⋆).toReal` (the primal
  formula, as in every frozen statement of P000), with `m⋆ = ⨆ b, ∫ y, id y ∂(ν b)`.
* Batched learner consistent on `𝒫`: `IsBatched alg g` and
  `IsConsistentAtBatchEnds alg g (unitBandits α)` (the standing assumptions of the lower-bound
  appendix, as in `one_batch_ahead`).
* `liminf_ℓ B_ℓ / t_ℓ > 0`, with `B_ℓ = t_ℓ - t_(ℓ-1)` the length of batch `ℓ`, is written
  `∃ b > 0, ∀ᶠ ℓ in atTop, b < (t_ℓ - t_(ℓ-1)) / t_ℓ` (`hB`): equivalent, since the ratios lie in
  `[0, 1]`.
* `E_ν[N_a(t_ℓ)] = O(log t_(ℓ+1))` is written `∃ C, ∀ᶠ ℓ in atTop, E_ν[N_a(t_ℓ)] ≤ C log t_(ℓ+1)`
  (`hlog`): equivalent, both sides being nonnegative.
* `liminf_ℓ u_ℓ ≥ L` is written `∀ c < L, ∀ᶠ ℓ in atTop, c < u_ℓ` (the sequence may be unbounded,
  AGENTS.md 6.5). The paper's indices are kept; `ℓ - 1` is the natural subtraction, which only
  changes the term at `ℓ = 0`, irrelevant to the `liminf`. -/
theorem Incognita.Statements.P000.two_batches_ahead {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hB : ∃ b > (0 : ℝ), ∀ᶠ ℓ in Filter.atTop, b < ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / g.t ℓ)
    (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      (Incognita.BatchedBandits.unitBandits α))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in Filter.atTop,
      (∫ ω, (Learning.pullCount Learning.IT.action a (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) ≤
        C * Real.log (g.t (ℓ + 1))) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
          (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in Filter.atTop, c < (∫ ω, (Learning.pullCount Learning.IT.action a (g.t (ℓ - 1)) ω : ℝ)
          ∂(Learning.trajMeasure alg
            (Learning.Environment.bandit ν))) /
          Real.log (g.t (ℓ + 1)) := by
  sorry
