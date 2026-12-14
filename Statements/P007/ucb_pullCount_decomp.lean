/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.UCB
public import LeanMachineLearning.Online.Bandit.RewardByCountMeasure

/-! # P007, `lem:ucb-decomp`: the decomposition of the count of a suboptimal arm of `UCB`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:ucb-decomp`] For `UCB` with any tie rule, an instance `ν ∈ 𝒫[0, 1]^α`,
a suboptimal arm `a` with `Δ = Δ_a`, an optimal arm `a⋆`, `T ≥ 1` and
`u = max {1, ⌈8 log T / Δ²⌉}`, almost surely on the enlarged run of Lemma `lem:stack`,
`N_a(T) ≤ u + ∑_{t=1}^{T-1} 1(E_t) + ∑_{s ≥ u} 1(Ȳ_{a,s} - m_a > Δ / 2)`, where
`E_t = {N_{a⋆}(t) ≥ 1} ∩ {U_{a⋆}(t) ≤ m⋆}` (Lemma `lem:ucb-basic`) and
`Ȳ_{a,s} = (1 / s) ∑_{j=1}^s Y_{a,j}`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K ≥ 2`, Definition `def:instance`),
  `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* "`UCB` with some tie rule" is `IsHoeffdingUCB alg` (Definition `def:ucb`); `U_{a⋆}(t)` is
  `hoeffdingIndex t (history … t ω.1) aStar` (index (`eq:ucb`), in `EReal`); `m⋆` is
  `⨆ b, ∫ x, id x ∂(ν b)` and `m_a` is `∫ x, id x ∂(ν a)`; `Δ` is `gap ν a`; "`a` suboptimal" is
  `0 < gap ν a` and "`a⋆` optimal" is `gap ν aStar = 0`. `𝒫[0, 1]^α` is
  `productClass (fun _ ↦ unitLaws)`; the instance is a Markov kernel.
* The enlarged run of Lemma `lem:stack` is `(trajMeasure alg (Environment.bandit ν)).prod
  (streamMeasure ν)`, with `ω.1` the run; `N_a(T)` is `pullCount IT.action a T ω.1` and
  `Y_{a,j}` is LML's `rewardByCount IT.action IT.feedback a j ω`.
* The number `u` is a variable with its defining equation `hu`. The random variables are in
  `ℝ≥0∞`, since the sum over `s ≥ u` may be infinite; it is written `∑' i, 1(B_{u+i})` with
  `s = u + i`, and `1(·)` is `Set.indicator · 1`. -/
theorem Incognita.Statements.P007.ucb_pullCount_decomp {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsHoeffdingUCB alg)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.BatchedBandits.unitLaws)
    {a : α} (ha : 0 < Bandits.gap ν a) {aStar : α} (haStar : Bandits.gap ν aStar = 0)
    {T : ℕ} (hT : 1 ≤ T) {u : ℕ} (hu : u = max 1 ⌈8 * Real.log T / Bandits.gap ν a ^ 2⌉₊) :
    ∀ᵐ ω ∂((Learning.trajMeasure alg (Learning.Environment.bandit ν)).prod
        (Bandits.streamMeasure ν)),
      (Learning.pullCount Learning.IT.action a T ω.1 : ENNReal) ≤ u +
        ∑ t ∈ Finset.Ico 1 T, Set.indicator
          {ω' | 1 ≤ Learning.pullCount Learning.IT.action aStar t ω'.1 ∧
            Incognita.StochasticBandits.hoeffdingIndex t (Learning.history Learning.IT.obs
                Learning.IT.action Learning.IT.feedback t ω'.1) aStar ≤
              ((⨆ b, ∫ x, id x ∂(ν b) : ℝ) : EReal)} (fun _ ↦ (1 : ENNReal)) ω +
        ∑' i : ℕ, Set.indicator
          {ω' | Bandits.gap ν a / 2 <
            (∑ j ∈ Finset.Icc 1 (u + i),
                Learning.rewardByCount Learning.IT.action Learning.IT.feedback a j ω') /
              ((u + i : ℕ) : ℝ) - ∫ x, id x ∂(ν a)} (fun _ ↦ (1 : ENNReal)) ω := by
  sorry
