/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.KLUCBKurt
public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `cor:exact`(ii): `KL-UCB-Kurt` is consistent and attains `C⋆(ν)`

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Corollary `cor:exact`(ii)] Let `κ > 1` and `ν ∈ 𝓗_κ^α` with at least one suboptimal
arm. Then `KL-UCB-Kurt` is consistent over `𝓗_κ^α`, and
`lim_{T → ∞} R_T / log T = C⋆(ν) = ∑_{a : Δ_a > 0} Δ_a / 𝒦(ν_a, m⋆)`.

Differences of form with the paper:
* The arms, the instance (`ν ∈ productClass fun _ ↦ kurtosisLaws κ`, Markov), `m⋆`, the gaps and
  "at least one suboptimal arm" (`∃ a, 0 < gap ν a`) are as in `cstar_lower_bound`
  ([INC-P005, Corollary `cor:exact`(i)]). The consistency claim does not involve `ν`.
* `KL-UCB-Kurt` is every learner with `IsKLUCBKurt κ alg` (decision 7 of `blueprint.md`);
  consistency is LMLExplore's `IsConsistent alg 𝓗_κ^α`; `R_T` is the expectation of LML's
  `regret ν IT.action T` under `trajMeasure alg (Environment.bandit ν)`.
* `C⋆(ν)` is the sum `∑_{a : 0 < Δ_a} ofReal Δ_a / 𝒦(ν_a, m⋆)` in `ℝ≥0∞` of `cstar_lower_bound`,
  used through `ENNReal.toReal`: it is finite under these hypotheses (`cstar_lower_bound`), so
  `toReal` is `C⋆(ν)` itself. The limit is Mathlib's `Tendsto` of the real sequence
  `E R_T / log T` (`log 0 = log 1 = 0` gives junk values at `T ≤ 1` only, which do not affect a
  limit). -/
theorem Incognita.Statements.P005.klucbKurt_tendsto_regret {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ}
    (hκ : 1 < κ) {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    (hsub : ∃ a, 0 < Bandits.gap ν a)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsKLUCBKurt κ alg) :
    LMLExplore.Bandits.IsConsistent alg (Incognita.StochasticBandits.productClass
        (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ)) ∧
      Filter.Tendsto (fun T : ℕ ↦ (∫ ω, Bandits.regret ν Learning.IT.action T ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) / Real.log T)
        Filter.atTop
        (nhds (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
          ENNReal.ofReal (Bandits.gap ν a) /
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
              (⨆ b, ∫ x, id x ∂(ν b))).toReal) := by
  sorry
