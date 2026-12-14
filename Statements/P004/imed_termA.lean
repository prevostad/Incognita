/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P004, `lem:termA`: the rounds at which every empirical mean is low

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:termA`] Let `ν ∈ 𝒮^α`, let `i, j` be arms, `μ ∈ ℝ` and `T ≥ 1`, and
consider IMED with any tie rule. Then, with `T_A = ∑_{t=K}^{T-1} 1{A_t = i, m̂⋆(t) ≤ μ}` as in
Lemma `lem:decomp`, on every run `T_A ≤ sup_{s ≥ 1} w_s(X_{j,·}; μ)`, hence `E T_A ≤ Γ(ν_j, μ)`.
If moreover `ν_j ∈ 𝒮_2` and `μ < m_j`, then `Γ(ν_j, μ) < ∞`.

Differences of form with the paper:
* The arms, the instance, the learner and the run are as in `imed_decomp`
  ([INC-P004, Lemma `lem:decomp`]): `[Fintype α] [Nontrivial α]`, `K = Fintype.card α`,
  `ν ∈ productClass (fun _ ↦ semiBoundedLaws)`, `IsIMED alg`, LML's array model
  (`Bandits.ArrayModel.arrayMeasure ν`, `action alg t ω`, `hist alg ω t`, rounds from `0`), and
  `T_A` is the number of elements of the filter of `Finset.Ico K T`, cast to `ℝ≥0∞`.
* As in `imed_count_bestMean_le` ([INC-P004, Lemma `lem:sup`(b)]), `X_{j,·}` is the row
  `fun l ↦ ω.2 l j` of the reward array, indexed from `0`, and `sup_{s ≥ 1} w_s` is
  `⨆ s : ℕ, devWeight μ (s + 1)`; "on every run" is "almost surely".
* `E T_A` is the lower integral of `T_A` against `arrayMeasure ν`, the law of the run
  (Definition `def:run`); `Γ` is `devFunctional` (Definition `def:dev`), in `ℝ≥0∞`.
* `ν_j ∈ 𝒮_2` is `ν j ∈ semiBoundedMomentLaws 2`, and `m_j` is `∫ x, id x ∂(ν j)`. -/
theorem Incognita.Statements.P004.imed_termA {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (i j : α) (μ : ℝ) {T : ℕ} (hT : 1 ≤ T)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    (∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν),
      ((((Finset.Ico (Fintype.card α) T).filter fun t ↦
          Bandits.ArrayModel.action alg t ω = i ∧
            Incognita.StochasticBandits.imedBestMean t
              (Bandits.ArrayModel.hist alg ω t) ≤ μ).card : ℕ) : ENNReal) ≤
        ⨆ s : ℕ, Incognita.StochasticBandits.devWeight μ (s + 1) (fun l ↦ ω.2 l j)) ∧
    ∫⁻ ω, ((((Finset.Ico (Fintype.card α) T).filter fun t ↦
          Bandits.ArrayModel.action alg t ω = i ∧
            Incognita.StochasticBandits.imedBestMean t
              (Bandits.ArrayModel.hist alg ω t) ≤ μ).card : ℕ) : ENNReal)
        ∂(Bandits.ArrayModel.arrayMeasure ν) ≤
      Incognita.StochasticBandits.devFunctional (ν j) μ ∧
    (ν j ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 2 → μ < ∫ x, id x ∂(ν j) →
      Incognita.StochasticBandits.devFunctional (ν j) μ < ⊤) := by
  sorry
