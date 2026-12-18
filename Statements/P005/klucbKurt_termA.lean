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

/-! # P005, `lem:termA`: the rounds at which the optimal arm is underestimated

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:termA`] Let `κ > 1`, `ν ∈ 𝓗_κ^α` and `a⋆` an arm with `m_{a⋆} = m⋆`. For
`T ≥ 3`, with `A = ∑_{t=K}^{T-1} 1{U_{a⋆}(t) < m⋆}` as in Lemma `lem:decomp`, `KL-UCB-Kurt`
satisfies `E[A] ≤ 3/2`.

Differences of form with the paper:
* The arms, the instance, `m⋆`, `a⋆`, the learner (`IsKLUCBKurt κ alg`), the run (LML's array
  model `arrayMeasure ν`, rounds from `0`), the index `U_{a⋆}(t)` and `A` are as in
  `klucbKurt_decomp` ([INC-P005, Lemma `lem:decomp`]); `A` is the number of elements of the
  filter of `Finset.Ico K T`, cast to `ℝ≥0∞`.
* `E[A]` is the lower integral of `A` against `arrayMeasure ν`, the law of the run, in `ℝ≥0∞`.
* The suboptimal arm `a`, `ε` and `δ` of the standing hypotheses of the appendix do not enter `A`
  nor the claim, so they are not arguments; `T ≥ 3` is the hypothesis of Lemma `lem:decomp`,
  which defines `A`. -/
theorem Incognita.Statements.P005.klucbKurt_termA {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    {aStar : α} (haStar : Bandits.gap ν aStar = 0) {T : ℕ} (hT : 3 ≤ T)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsKLUCBKurt κ alg) :
    ∫⁻ ω, ((((Finset.Ico (Fintype.card α) T).filter fun t ↦
          Incognita.StochasticBandits.klucbKurtIndex κ t (Bandits.ArrayModel.hist alg ω t)
            aStar < (((⨆ b, ∫ x, id x ∂(ν b)) : ℝ) : EReal)).card : ℕ) : ENNReal)
        ∂(Bandits.ArrayModel.arrayMeasure ν) ≤ 3 / 2 := by
  sorry
