/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TiltedMeasure

/-! # P012, `lem:censored`: the observations of the next decision

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:censored`] Let a learner be batched on a grid, let `θ, λ` be instances and
`ℓ ≥ 1`. Let `O_ℓ` be the actions and rewards up to `t_ℓ` followed by the actions of batch `ℓ + 1`.
Then `KL(P_θ^{O_ℓ}, P_λ^{O_ℓ}) = ∑_b E_θ[N_b(t_ℓ)] KL(θ_b, λ_b)`.

Differences of form with the paper: the conventions on the learners are listed in the docstring of
`Incognita.Statements.P012.one_batch_ahead`. An instance is a family of laws on `[0, 1]` (`hθ`,
`hl`), which need not be in a class; `[IsMarkovKernel]` follows from it. `O_ℓ` is `batchObs` at
`r = t_ℓ`, `M = t_{ℓ+1}` (rounds numbered from `0`), and its law under `P_θ` is the image measure.
The identity is in `ℝ≥0∞`, with `0 · ∞ = 0` -/
theorem Incognita.Statements.P012.klDiv_batchObs {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (θ l : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ]
    [ProbabilityTheory.IsMarkovKernel l] (hθ : ∀ b, θ b ∈ Incognita.BatchedBandits.unitLaws)
    (hl : ∀ b, l b ∈ Incognita.BatchedBandits.unitLaws) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    InformationTheory.klDiv
        ((Learning.trajMeasure alg (Learning.Environment.bandit θ)).map
          (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
            (g.t ℓ) (g.t (ℓ + 1))))
        ((Learning.trajMeasure alg (Learning.Environment.bandit l)).map
          (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
            (g.t ℓ) (g.t (ℓ + 1)))) =
      ∑ b, ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) *
        InformationTheory.klDiv (θ b) (l b) := by
  sorry
