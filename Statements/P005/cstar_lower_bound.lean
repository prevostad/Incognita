/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `cor:exact`(i): the constant `C⋆(ν)` and the lower bound for consistent learners

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Corollary `cor:exact`(i)] Let `κ > 1` and `ν ∈ 𝓗_κ^α` with at least one suboptimal
arm. Then `0 < C⋆(ν) < ∞`, and every algorithm consistent over `𝓗_κ^α` satisfies
`liminf_{T → ∞} R_T / log T ≥ C⋆(ν)`, where `C⋆(ν) = ∑_{a : Δ_a > 0} Δ_a / 𝒦(ν_a, m⋆)`.

Differences of form with the paper:
* The arms are a finite type `α` with at least two elements (`K ≥ 2`),
  `[MeasurableSpace α] [MeasurableSingletonClass α]`; the instance is `ν : Kernel α ℝ` (Markov)
  in `productClass fun _ ↦ kurtosisLaws κ` (`𝓗_κ^α`); `m⋆ = ⨆ b, ∫ x, id x ∂(ν b)`, gaps are
  LML's `gap ν a`; "at least one suboptimal arm" is `∃ a, 0 < gap ν a`.
* `C⋆(ν)` (`eq:cstar`) is `∑_{a : 0 < Δ_a} ofReal Δ_a / 𝒦(ν_a, m⋆)` in `ℝ≥0∞`, with
  `𝒦(ν_a, m⋆) = dInf (kurtosisLaws κ) (ν a) m⋆`: the constant of LMLExplore's Lai–Robbins bound
  (`eventually_mul_log_le_integral_regret_of_isConsistent`); `0 < C⋆(ν) < ∞` is stated in `ℝ≥0∞`.
* A learner is an LML `Algorithm Unit α ℝ`; "consistent over `𝓗_κ^α`" is LMLExplore's
  `IsConsistent alg 𝓗_κ^α` (for every Markov instance of the class and every `p > 0`,
  `E R_T / T^p → 0`; every kernel of the class is Markov); `R_T` is the expectation of LML's
  `regret ν IT.action T` under `trajMeasure alg (Environment.bandit ν)`.
* The `liminf` is written in eventual form (the roadmap's convention): for every real `c` with
  `ofReal c < C⋆(ν)`, eventually `c log T ≤ E R_T`, as in LMLExplore's bound. -/
theorem Incognita.Statements.P005.cstar_lower_bound {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    (hsub : ∃ a, 0 < Bandits.gap ν a) :
    0 < ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
        ENNReal.ofReal (Bandits.gap ν a) /
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b)) ∧
    ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
        ENNReal.ofReal (Bandits.gap ν a) /
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b)) < ⊤ ∧
    ∀ alg : Learning.Algorithm Unit α ℝ,
      LMLExplore.Bandits.IsConsistent alg (Incognita.StochasticBandits.productClass
        (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ)) →
      ∀ c : ℝ, ENNReal.ofReal c < ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
          ENNReal.ofReal (Bandits.gap ν a) /
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
              (⨆ b, ∫ x, id x ∂(ν b)) →
        ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
          ∫ ω, Bandits.regret ν Learning.IT.action T ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  sorry
