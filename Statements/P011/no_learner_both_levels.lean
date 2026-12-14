/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P011, `cor:answer`: no learner of 𝓜_0 is at both levels

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Corollary `cor:answer`] Let `x ∈ (1, ∞)`. There is no learner `π ∈ 𝓜_0` such that,
for every grid `g ∈ 𝒢_x`, `π^g` is consistent at the batch ends of `g` and, for every `ν ∈ 𝒫` and
every sub-optimal arm `a` of `ν`,
`limsup_(t → ∞) E_ν[N_a(t)] / log t ≤ x² / 𝒦_inf(ν_a, m⋆)` and
`liminf_(t → ∞) E_ν[N_a(t)] / log t ≤ x / 𝒦_inf(ν_a, m⋆)`.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.main_lower`
(arms, grids and `𝒢_x`, learners for imposed grids and `𝓜_0`, consistency, instances, `𝒦_inf`,
rounds, the encodings of `liminf` and `limsup`), and:
* "For every `ν ∈ 𝒫`" binds a Markov kernel `ν` with `ν ∈ unitBandits α` (the instance argument
  `[IsMarkovKernel ν]` only makes `Environment.bandit ν` well formed, as in
  `IsConsistentAtBatchEnds`). -/
theorem Incognita.Statements.P011.no_learner_both_levels {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x) :
    ¬ ∃ π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ,
      Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π ∧
      ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
          Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
            (Incognita.BatchedBandits.unitBandits α) ∧
          ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν],
            ν ∈ Incognita.BatchedBandits.unitBandits α → ∀ a : α, 0 < Bandits.gap ν a →
              (∀ c > x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∀ᶠ t : ℕ in Filter.atTop,
                  (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t < c) ∧
              (∀ c > x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∃ᶠ t : ℕ in Filter.atTop,
                  (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t < c) := by
  sorry
