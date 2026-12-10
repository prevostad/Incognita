/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.BlockCappedUCB
public import Incognita.TransferBandits.SourceClasses
public import Mathlib.Probability.Distributions.Bernoulli

/-! # P010, `thm:main`(c): an earlier bandit game defeats `BC-UCB`

One frozen statement of the paper P010 (`papers/P010-deterministic-vs-adaptive-sources`); the
docstring of the theorem gives the statement in words and every difference of form with the
paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

/-- [INC-P010, Theorem `thm:main`(c)] For every `K ≥ 2` and every `L ∈ (0,1)^K`, with
`w = (1 - max_k L_k) / 4`: let `ν_1 = ν'_1 = Ber(1 - w)`, `ν_2 = ν'_2 = δ_{1-2w}` and
`ν_k = ν'_k = δ_0` for `k ≥ 3`. Then `(ν, ν') ∈ 𝒫_L`, arm `2` is suboptimal, and there is a source
strategy whose size rule at every horizon `T` is the vector of counts of a prior bandit game over
`T'(T)` rounds (for `T ≤ 2`, over `0` rounds) such that, for every `T ≥ 3`,
`E[N_2(T)] ≥ (1 - e^{-T}) (T - 1 - (K - 2)(1 + 8 log T))` for `BC-UCB`; in particular `BC-UCB`
does not belong to `𝒞^game_L`, and `𝒞^game_L ⊊ 𝒞^det_L`, `𝒞_L ⊊ 𝒞^det_L`.

Differences of form with the paper:
* arms, `e`, `L` and `BC-UCB` as in `Incognita.Statements.P010.bcucb_fixed_sizes`; the paper's
  arms `1` and `2` are two distinct arms `a₁` and `a₂` (the arms `k ≥ 3` are the other arms), at
  any place in the order `e`; `w` is `bcucbMargin L`;
* `ν = ν'` is one kernel `ν : Kernel α ℝ` with the three prescribed laws (the statement is about
  the pair `(ν, ν)`); `Ber(1 - w)` is Mathlib's `bernoulliMeasure 1 0 p` (the law with mass `p` at
  `1` and `1 - p` at `0`) at `p = projIcc 0 1 (1 - w)`, the element `1 - w` of `[0, 1]` (the
  projection is the identity there, since `w ∈ (0, 1/4)`);
* "arm `2` is suboptimal" is `∃ b, μ_{a₂} < μ_b`; the source strategy is given by prior games
  `g T` and numbers of rounds `T' T` (`priorGameStrategies`), with `T' T = 0` for `T ≤ 2`
  (including `T = 0`, a horizon the paper does not have); the expectation is the Bochner integral
  of the count of `a₂` under the law of the game at horizon `T` with the size rule
  `(g T).counts (T' T)`; `K` is `Fintype.card α`;
* "`BC-UCB` does not belong to `𝒞^game_L`" is `¬ IsConsistentAgainst L priorGameStrategies`, and
  the proof of the paper also gives that it does not belong to `𝒞_L` (stated, as the paper states
  `𝒞_L ⊊ 𝒞^det_L` from it); the strict inclusions are `⊂` between the sets of learners. -/
theorem Incognita.Statements.P010.separation {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ} (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1)
    {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂) (ν : Kernel α ℝ)
    (hν₁ : ν a₁ = bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one (1 - bcucbMargin L)))
    (hν₂ : ν a₂ = Measure.dirac (1 - 2 * bcucbMargin L))
    (hν : ∀ k, k ≠ a₁ → k ≠ a₂ → ν k = Measure.dirac 0) :
    (ν, ν) ∈ meanBand L ∧ (∃ b, (ν a₂)[id] < (ν b)[id]) ∧
      (∃ (g : ℕ → PriorStrategy α) (T' : ℕ → ℕ), (∀ T ≤ 2, T' T = 0) ∧
        ∀ T : ℕ, 3 ≤ T →
          (1 - Real.exp (-(T : ℝ))) *
              ((T : ℝ) - 1 - ((Fintype.card α : ℝ) - 2) * (1 + 8 * Real.log T)) ≤
            ∫ p, (onlineCount a₂ p.2 : ℝ)
              ∂(gameMeasure ν ((g T).counts (T' T)) ν (TransferAlgorithm.bcucb e L) T)) ∧
      ¬ IsConsistentAgainst L priorGameStrategies (TransferAlgorithm.bcucb e L) ∧
      ¬ IsConsistent L (TransferAlgorithm.bcucb e L) ∧
      {π : TransferAlgorithm α | IsConsistentAgainst L priorGameStrategies π} ⊂
        {π | IsConsistentAgainst L deterministicStrategies π} ∧
      {π : TransferAlgorithm α | IsConsistent L π} ⊂
        {π | IsConsistentAgainst L deterministicStrategies π} := by
  sorry
