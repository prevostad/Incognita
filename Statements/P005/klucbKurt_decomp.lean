/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.KLUCBKurt
public import Incognita.StochasticBandits.KurtosisDual
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P005, `lem:decomp`: the decomposition of the pulls of a suboptimal arm

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:decomp`] Let `κ > 1`, `ν ∈ 𝓗_κ^α`, `a` a suboptimal arm and `a⋆` an arm
with `m_{a⋆} = m⋆`. For every `δ > 0`, every `T ≥ 3` and every run of `KL-UCB-Kurt`,
`N_a(T) ≤ 1 + A + B` with `A = ∑_{t=K}^{T-1} 1{U_{a⋆}(t) < m⋆}` and
`B = ∑_{s=1}^{T} 1{s 𝒦(P̂_{a,s}, m⋆ - δ) ≤ g(T, s)}`.

Differences of form with the paper:
* The arms are a finite type `α` with at least two elements (`K = Fintype.card α ≥ 2`),
  `[DecidableEq α]`, `[MeasurableSpace α] [MeasurableSingletonClass α]`; the instance is
  `ν : Kernel α ℝ` (Markov) in `productClass fun _ ↦ kurtosisLaws κ` (`𝓗_κ^α`);
  `m⋆ = ⨆ b, ∫ x, id x ∂(ν b)`, gaps are LML's `gap ν b`; `a⋆` is an arm with `gap ν a⋆ = 0`.
  The `ε` of the standing hypotheses of the appendix does not enter the lemma.
* The run is LML's array model (the paper's stack model, `def:bandit`): the probability space
  `Bandits.ArrayModel.ProbSpace α ℝ` with `arrayMeasure ν`, whose entry `ω.2 j b` is the reward of
  the `(j + 1)`-th pull of `b`; `action alg t ω` is the arm of the Lean round `t` (the paper's
  `A_{t+1}`), `hist alg ω t` the history of the rounds `0, …, t - 1`, and `N_a(T)` is
  `pullCount (action alg) a T ω`, the pulls of the rounds `0, …, T - 1` (decision 6 of
  `blueprint.md`).
* `KL-UCB-Kurt` is every learner with `IsKLUCBKurt κ alg` (decision 7). "Every run" is "almost
  surely" (`∀ᵐ ω ∂arrayMeasure ν`): in the array model, the arm drawn by the policy is in the set
  of mass `1` that `IsKLUCBKurt` prescribes only almost surely.
* `U_{a⋆}(t)` is `klucbKurtIndex κ t (hist alg ω t) a⋆` in `EReal` (decision 8), compared with
  `m⋆`; `P̂_{a,s}` is `(s : ℝ≥0∞)⁻¹ • ∑_{l < s} δ_{ω.2 l a}`, the empirical law of the first `s`
  rewards of `a` (decision 13); `s 𝒦` is the product in `ℝ≥0∞` and `g(T, s)` enters through
  `ENNReal.ofReal` (decision 2). The sums of indicators are the numbers of elements of the
  filters of `Finset.Ico K T = {K, …, T - 1}` and of `Finset.Icc 1 T`, in `ℕ`. -/
theorem Incognita.Statements.P005.klucbKurt_decomp {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    {a : α} (ha : 0 < Bandits.gap ν a) {aStar : α} (haStar : Bandits.gap ν aStar = 0)
    {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (hT : 3 ≤ T)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsKLUCBKurt κ alg) :
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν),
      Learning.pullCount (Bandits.ArrayModel.action alg) a T ω ≤
        1 + ((Finset.Ico (Fintype.card α) T).filter fun t ↦
              Incognita.StochasticBandits.klucbKurtIndex κ t (Bandits.ArrayModel.hist alg ω t)
                aStar < (((⨆ b, ∫ x, id x ∂(ν b)) : ℝ) : EReal)).card +
          ((Finset.Icc 1 T).filter fun s : ℕ ↦
              (s : ENNReal) * LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
                ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l a))
                ((⨆ b, ∫ x, id x ∂(ν b)) - δ) ≤
              ENNReal.ofReal (Incognita.StochasticBandits.klucbKurtThreshold T s)).card := by
  sorry
