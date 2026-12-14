/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P004, `lem:sup`(b): the rounds at which every empirical mean is low, counted by a supremum

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:sup`(b)] Let `ν ∈ 𝒮^α` and consider IMED with any tie rule. Then, for
every outcome, all arms `i, j` and every `μ ∈ ℝ`,
`|{t ≥ K : A_t = i, m̂⋆(t) ≤ μ}| ≤ sup_{s ≥ 1} w_s(X_{j,·}; μ)`.

Differences of form with the paper:
* The arms, the instance, the learner and the run are as in `imed_count_index_le`
  ([INC-P004, Lemma `lem:sup`(a)]): `[Fintype α] [Nontrivial α]`, `K = Fintype.card α`,
  `ν ∈ productClass (fun _ ↦ semiBoundedLaws)`, `IsIMED alg`, LML's array model
  (`Bandits.ArrayModel.arrayMeasure ν`, `action alg t ω`, `hist alg ω t`).
* `m̂⋆(t)` is `imedBestMean t (hist alg ω t)` (Definition `def:imed`).
* The sequence `X_{j,·} = (X_{j,1}, X_{j,2}, …)` is the row `fun l ↦ ω.2 l j` of the reward array,
  indexed from `0`; `w_s` is `devWeight μ s` (Definition `def:dev`, in `ℝ≥0∞`), and
  `sup_{s ≥ 1} w_s` is `⨆ s : ℕ, devWeight μ (s + 1)`.
* "For every outcome" is "for almost every outcome", as in `imed_count_index_le` (the arm drawn
  minimises the index, and the rewards are at most `1`, only almost surely); the almost sure event
  is the same for all `i`, `j` and `μ`.
* The number of rounds is `Set.encard` of the set of rounds, in `ℕ∞ ⊆ ℝ≥0∞`. -/
theorem Incognita.Statements.P004.imed_count_bestMean_le {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν), ∀ (i j : α) (μ : ℝ),
      (({t : ℕ | Fintype.card α ≤ t ∧ Bandits.ArrayModel.action alg t ω = i ∧
          Incognita.StochasticBandits.imedBestMean t (Bandits.ArrayModel.hist alg ω t) ≤ μ}.encard :
            ℕ∞) : ENNReal) ≤
        ⨆ s : ℕ, Incognita.StochasticBandits.devWeight μ (s + 1) (fun l ↦ ω.2 l j) := by
  sorry
