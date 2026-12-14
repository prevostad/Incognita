/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P004, `lem:decomp`: the decomposition of the pulls of an arm

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:decomp`] Let `ν ∈ 𝒮^α`, let `i` be an arm, `μ ∈ ℝ` and `T ≥ 1`, and
consider IMED with any tie rule. Then on every run
`N_i(T) ≤ 1 + ∑_{t=K}^{T-1} 1{A_t = i, m̂⋆(t) ≤ μ} + ∑_{t=K}^{T-1} 1{A_t = i, m̂⋆(t) > μ}`.

Differences of form with the paper:
* The arms, the instance, the learner and the run are as in `imed_count_index_le`
  ([INC-P004, Lemma `lem:sup`(a)]): `[Fintype α] [Nontrivial α]`, `K = Fintype.card α`,
  `ν ∈ productClass (fun _ ↦ semiBoundedLaws)`, `IsIMED alg`, LML's array model
  (`Bandits.ArrayModel.arrayMeasure ν`, `action alg t ω`, `hist alg ω t`, rounds from `0`).
  `N_i(T)` is `pullCount (action alg) i T ω`, the pulls of `i` in the rounds `0, …, T - 1`, and
  `m̂⋆(t)` is `imedBestMean t (hist alg ω t)`.
* The two sums of indicators are the numbers of elements of the filters of
  `Finset.Ico K T = {K, …, T - 1}`, in `ℕ`.
* "On every run" is "almost surely" (`∀ᵐ ω ∂arrayMeasure ν`), as in `imed_count_index_le`: the arm
  drawn minimises the index only almost surely. -/
theorem Incognita.Statements.P004.imed_decomp {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (i : α) (μ : ℝ) {T : ℕ} (hT : 1 ≤ T)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν),
      Learning.pullCount (Bandits.ArrayModel.action alg) i T ω ≤
        1 + ((Finset.Ico (Fintype.card α) T).filter fun t ↦
              Bandits.ArrayModel.action alg t ω = i ∧
                Incognita.StochasticBandits.imedBestMean t
                  (Bandits.ArrayModel.hist alg ω t) ≤ μ).card +
          ((Finset.Ico (Fintype.card α) T).filter fun t ↦
              Bandits.ArrayModel.action alg t ω = i ∧
                μ < Incognita.StochasticBandits.imedBestMean t
                  (Bandits.ArrayModel.hist alg ω t)).card := by
  sorry
