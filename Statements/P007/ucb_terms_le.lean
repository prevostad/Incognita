/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.UCB
public import LeanMachineLearning.Online.Bandit.RewardByCountMeasure

/-! # P007, `lem:ucb-terms`: the two random terms of the decomposition of `UCB`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:ucb-terms`] With the notation of Lemma `lem:ucb-decomp` (`UCB` with any
tie rule, `ν ∈ 𝒫[0, 1]^α`, a suboptimal arm `a` with `Δ = Δ_a`, an optimal arm `a⋆`, `T ≥ 1`,
`u = max {1, ⌈8 log T / Δ²⌉}`, the enlarged run of Lemma `lem:stack`), the terms
`A = ∑_{t=1}^{T-1} 1(E_t)` and `B = ∑_{s ≥ u} 1(Ȳ_{a,s} - m_a > Δ / 2)` satisfy `E[A] ≤ 1 / 4` and
`E[B] ≤ 2 / Δ²`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K ≥ 2`, Definition `def:instance`),
  `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `A` and `B` are written as in the frozen statement
  `Incognita.Statements.P007.ucb_pullCount_decomp` (`lem:ucb-decomp`): `U_{a⋆}(t)` is
  `hoeffdingIndex t (history … t ω.1) aStar`, `m⋆` is `⨆ b, ∫ x, id x ∂(ν b)`, `m_a` is
  `∫ x, id x ∂(ν a)`, `Δ` is `gap ν a`, `Y_{a,j}` is LML's
  `rewardByCount IT.action IT.feedback a j`, the enlarged run is
  `(trajMeasure alg (Environment.bandit ν)).prod (streamMeasure ν)`, `u` is a variable with its
  defining equation `hu`, and the sum over `s ≥ u` is `∑' i` with `s = u + i`.
* The expectations are lower Lebesgue integrals in `ℝ≥0∞` (`B` may be infinite), and the bounds
  are `ENNReal.ofReal (1 / 4)` and `ENNReal.ofReal (2 / Δ²)`. -/
theorem Incognita.Statements.P007.ucb_terms_le {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsHoeffdingUCB alg)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.BatchedBandits.unitLaws)
    {a : α} (ha : 0 < Bandits.gap ν a) {aStar : α} (haStar : Bandits.gap ν aStar = 0)
    {T : ℕ} (hT : 1 ≤ T) {u : ℕ} (hu : u = max 1 ⌈8 * Real.log T / Bandits.gap ν a ^ 2⌉₊) :
    ∫⁻ ω, ∑ t ∈ Finset.Ico 1 T, Set.indicator
        {ω' | 1 ≤ Learning.pullCount Learning.IT.action aStar t ω'.1 ∧
          Incognita.StochasticBandits.hoeffdingIndex t (Learning.history Learning.IT.obs
              Learning.IT.action Learning.IT.feedback t ω'.1) aStar ≤
            ((⨆ b, ∫ x, id x ∂(ν b) : ℝ) : EReal)} (fun _ ↦ (1 : ENNReal)) ω
        ∂((Learning.trajMeasure alg (Learning.Environment.bandit ν)).prod
          (Bandits.streamMeasure ν)) ≤ ENNReal.ofReal (1 / 4) ∧
      ∫⁻ ω, ∑' i : ℕ, Set.indicator
        {ω' | Bandits.gap ν a / 2 <
          (∑ j ∈ Finset.Icc 1 (u + i),
              Learning.rewardByCount Learning.IT.action Learning.IT.feedback a j ω') /
            ((u + i : ℕ) : ℝ) - ∫ x, id x ∂(ν a)} (fun _ ↦ (1 : ENNReal)) ω
        ∂((Learning.trajMeasure alg (Learning.Environment.bandit ν)).prod
          (Bandits.streamMeasure ν)) ≤ ENNReal.ofReal (2 / Bandits.gap ν a ^ 2) := by
  sorry
