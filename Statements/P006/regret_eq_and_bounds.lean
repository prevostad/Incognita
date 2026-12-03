/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import LeanMachineLearning.Online.Bandit.Regret
public import LeanMachineLearning.SequentialLearning.IonescuTulceaSpace

/-! # P006, `lem:counts`(ii): three forms of the regret and its bounds

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Lemma `lem:counts`(ii)] For every learner `π`, every instance `ν` with `ν_c ∈ 𝓜`
for all `c`, and every `t ≥ 0`, the regret `ℛ(t) = ∑_c Δ_c E[N_c(t)]` satisfies
`ℛ(t) = E[∑_{s ≤ t} Δ_{A_s}] = t m⋆ - E[∑_{s ≤ t} m_{A_s}]` and `0 ≤ ℛ(t) ≤ t max_c Δ_c ≤ t`.

Differences of form with the paper:
* The arms are a finite type `α` with the discrete σ-algebra (`Fintype α`,
  `MeasurableSingletonClass α`); `DecidableEq α` is needed to count. A learner is an LML algorithm
  `Algorithm Unit α ℝ`; the law `ℙ_{ν,π}` is `trajMeasure alg (Environment.bandit ν)`, which
  needs `ν` to be a Markov kernel (`IsMarkovKernel ν`, implied by `hν`: an instance binder, not a
  new hypothesis).
* `𝓜` is `unitLaws`; the mean `m(Q)` is `∫ x, x ∂Q`, `m⋆ = ⨆ c, m(ν_c)`, `Δ_c = gap ν c`
  (LML: `m⋆ - m(ν_c)`), `max_c Δ_c = ⨆ c, gap ν c`.
* Rounds from `0`: `N_c(t) = pullCount IT.action c t` and the sums `∑_{s ≤ t}` of the paper (rounds
  `1, …, t`) are over `s ∈ Finset.range t` (rounds `0, …, t - 1`); no shift.
* `ℛ(t)` is written with the paper's definition `def:counts` (the `let`); its third form,
  `t m⋆ - E[∑ m_{A_s}]`, is the expectation of LML's pathwise `regret ν IT.action t`.
* The paper's convention `K ≥ 2` is not needed and not added. -/
theorem Incognita.Statements.P006.regret_eq_and_bounds {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (alg : Learning.Algorithm Unit α ℝ)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ∀ c, ν c ∈ Incognita.BatchedBandits.unitLaws) (t : ℕ) :
    let P := Learning.trajMeasure alg (Learning.Environment.bandit ν)
    let R := ∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ) ∂P
    R = ∫ ω, ∑ s ∈ Finset.range t, Bandits.gap ν (Learning.IT.action s ω) ∂P ∧
      R = t * (⨆ c, ∫ x, x ∂(ν c)) -
        ∫ ω, ∑ s ∈ Finset.range t, ∫ x, x ∂(ν (Learning.IT.action s ω)) ∂P ∧
      0 ≤ R ∧ R ≤ t * (⨆ c, Bandits.gap ν c) ∧ (t : ℝ) * (⨆ c, Bandits.gap ν c) ≤ t := by
  sorry
