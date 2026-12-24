/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ScreenCorePolicy

/-! # The discretization of a batched policy as a learner

The `T`-round policy `π_T[m_0, σ]` of [INC-P001, Definition `def:u-disc`], the discretization of a
batched policy `π` of the limit game, as a learner of its own. Its arms are those of
`ScreenCore.coreArm`, the discretization run by Stage 2 of Screen-Core on a stream of rewards; here
the stream is the rewards of the history. The policy draws its randomization `U`, uniform on
`[0, 1]`, once: it is a family of deterministic LML learners indexed by the value `u` of `U`, and
its regret is the average of theirs (`randomizedRegret`).

## Main definitions

* `ScreenCore.coreAlgorithm e π T m₀ sc u`: the policy `π_T[m_0, σ]` for the value `u` of its
  randomization (`sc` is the paper's scale `σ`).
* `ScreenCore.coreRegret e π T m₀ sc ν`: its regret `R_T(π_T[m_0, σ], ν)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped ENNReal

namespace Incognita.StochasticBandits.ScreenCore

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] (e : α ≃ Fin (Fintype.card α)) (π : LimitGame.DiscretePolicy α)

/-- The **discretization** `π_T[m_0, σ]` of the batched policy `π` [INC-P001, Definition
`def:u-disc`] for the value `u` of its randomization (`sc` is the paper's `σ`): the deterministic
LML learner whose action at the round `t` is `coreArm`, read from the rewards of the rounds `< t`
(LMLExplore's `histReward`). The enumeration `e` gives the order of the arms (the pulls of a batch
in increasing index, the leftover rounds to the arm of index `0`, the paper's arm `1`). -/
noncomputable def coreAlgorithm (T : ℕ) (m₀ sc u : ℝ) : Algorithm Unit α ℝ :=
  Algorithm.deterministic
    (fun t h ↦ coreArm e π T m₀ sc u (fun s _ ↦ LMLExplore.Bandits.histReward h.1 s) t)
    fun t ↦ by
      have hr : Measurable fun h : Hist Unit α ℝ t × Unit ↦
          (m₀, fun (s : ℕ) (_ : α) ↦ LMLExplore.Bandits.histReward h.1 s) :=
        measurable_const.prodMk (Measurable.of_eval fun s ↦ Measurable.of_eval fun _ ↦
          (measurable_pi_apply s).comp
            ((LMLExplore.Bandits.measurable_histReward t).comp measurable_fst))
      have h1 := (measurable_coreArm e π T sc u t).comp hr
      exact h1

/-- The regret `R_T(π_T[m_0, σ], ν)` of the discretization at its horizon `T` on the instance `ν`
[INC-P001, Definitions `def:u-disc`, `def:regret`]: the average over the randomization `u`, uniform
on `[0, 1]`, of the regrets of the deterministic learners `coreAlgorithm e π T m₀ sc u`, in
`ℝ≥0∞`. -/
noncomputable def coreRegret (T : ℕ) (m₀ sc : ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν] : ℝ≥0∞ :=
  randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1)) (coreAlgorithm e π T m₀ sc) ν T

end Incognita.StochasticBandits.ScreenCore
