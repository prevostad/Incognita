/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.FollowTheGame
public import Incognita.StochasticBandits.Minimax

/-! # P017, `lem:run`: the regret of a run before the first outlier -/

@[expose] public section

/-- [INC-P017, Lemma `lem:run`] Under Assumption `ass:blocks`, consider the run `r` of
`Block-follow-the-game` alone, without test rounds and without tests. For `T ≥ 1` let `N'_k(T)` be
the number of pulls of the arm `k` in its first `T` rounds, where only the blocks that begin when no
completed block is an outlier count. There is a constant `C > 0`, which depends only on
`K, a, b, σ̄, σ_p` and `δ`, such that, for every `ν ∈ 𝒞^K`,
`∑_k Δ_k 𝔼_ν[N'_k(T)] ≤ (1 + 3δ) exp(C (2^r m)^{-1/8})
  ((1 + δ) √(σ̄² + δ) W_K √T + 2^r m ∑_k Δ_k)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[LinearOrder α]` (the order
  of `[K]`, which decides between the arms that are requested at the same time; the equality of
  arms is decided by it), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an instance is a
  `Kernel α ℝ`).
* The conditions of Assumption `ass:blocks` on the laws of the class are
  `ν k ∈ subGaussClass a b σbar σp` for every arm `k`; the class of the paper is any subset of it.
  `0 < σ̄` is the convention of Definition `def:regular`. The constant `C` is chosen before the
  integer `m ≥ 2/δ²`, the run `r`, the law `Q`, the instance `ν` and `T`.
* `Q` attains the minimum that defines `W_K`, as in Definition `def:blockpolicy`: the equality of
  the supremum of its normalised risks with `LimitGame.anytimeValue α`, as in the frozen statement
  `value_attained`. `[IsProbabilityMeasure Q]` is needed to write the policy; it is a part of
  `IsHalfLinePolicy`.
* **The run is played block by block.** The run is LML's learner
  `LimitGame.blockFollowTheGame Q σbar δ (2 ^ r * m)`, whose action is the arm of a block and whose
  feedback is the data of this block: its rewards and its noise `G` (`LimitGame.blockKernel ν`:
  independent rewards of law `ν k` and an independent standard Gaussian variable). In the paper the
  arm is chosen at the beginning of a block, from the virtual rewards of the completed blocks, and
  does not change during the block, so the arms and the rewards of the rounds are functions of these
  data. A block has an infinite sequence of rewards, of which it uses the first `B + 2⌈δB⌉`.
* `N'_k(T)` is `LimitGame.earlyPulls`, read on the first `T` blocks of the run, which contain its
  first `T` rounds. The block that is not completed at the round `T` counts for its rounds before
  `T`. The rounds are numbered from `0`.
* `Δ_k` is LML's `gap ν k`, and the means of the arms are `∫ x, x ∂(ν k)`. The inequality is in
  `[0, ∞]`, where `W_K` lives; the expectations are lower Lebesgue integrals of nonnegative
  variables. -/
theorem Incognita.Statements.P017.one_run
    {α : Type*} [Fintype α] [Nontrivial α] [LinearOrder α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {a b σbar σp δ : ℝ} (hσ : 0 < σbar) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 / δ ^ 2 ≤ m → ∀ r : ℕ,
      ∀ (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α))
        [MeasureTheory.IsProbabilityMeasure Q],
      Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q →
      ⨆ (t : NNReal) (_ : 0 < t), ⨆ h : α → ℝ,
          Incognita.StochasticBandits.LimitGame.riskAt Q h t / ENNReal.ofReal (Real.sqrt t) =
        Incognita.StochasticBandits.LimitGame.anytimeValue α →
      ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν],
      (∀ k, ν k ∈ Incognita.StochasticBandits.subGaussClass a b σbar σp) →
      ∀ T : ℕ, 1 ≤ T →
        ∑ k, ENNReal.ofReal (Bandits.gap ν k) *
            ∫⁻ ω, (Incognita.StochasticBandits.LimitGame.earlyPulls σbar δ (2 ^ r * m)
                (fun j ↦ ∫ x, x ∂(ν j)) k T (Learning.IT.hist T ω) : ENNReal)
              ∂(Learning.trajMeasure
                (Incognita.StochasticBandits.LimitGame.blockFollowTheGame Q σbar δ (2 ^ r * m))
                (Learning.Environment.bandit
                  (Incognita.StochasticBandits.LimitGame.blockKernel ν))) ≤
          ENNReal.ofReal ((1 + 3 * δ) *
              Real.exp (C * ((2 : ℝ) ^ r * m) ^ (-(1 / 8) : ℝ))) *
            (ENNReal.ofReal ((1 + δ) * Real.sqrt (σbar ^ 2 + δ)) *
                Incognita.StochasticBandits.LimitGame.anytimeValue α *
                ENNReal.ofReal (Real.sqrt T) +
              ENNReal.ofReal ((2 : ℝ) ^ r * m * ∑ k, Bandits.gap ν k)) := by
  sorry
