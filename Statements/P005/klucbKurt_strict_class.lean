/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.KLUCBKurt
public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `cor:exact`(iv), item (ii) for the strict class `𝓗_κ^<`

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Corollary `cor:exact`(iv), item (ii) for `𝓗_κ^<`] Let `κ > 1`. Item (ii) holds for
every `ν ∈ (𝓗_κ^<)^α` with at least one suboptimal arm, with `𝓗_κ^<` in place of `𝓗_κ`, for the
same algorithm `KL-UCB-Kurt`: it is consistent over `(𝓗_κ^<)^α`, and
`lim_{T → ∞} R_T / log T = C⋆(ν) = ∑_{a : Δ_a > 0} Δ_a / 𝒦_inf(ν_a, m⋆; 𝓗_κ^<)`.

Differences of form with the paper:
* `𝓗_κ^<` is `{Q ∈ kurtosisLaws κ | kurtosis Q < κ}` (decision 1 of `blueprint.md`).
* "(ii) with `𝓗_κ^<` in place of `𝓗_κ`, for the same algorithm" is `klucbKurt_tendsto_regret`
  ([INC-P005, Corollary `cor:exact`(ii)]) with `kurtosisLaws κ` replaced by `𝓗_κ^<` in the class
  of the instance (`ν ∈ productClass fun _ ↦ 𝓗_κ^<`, Markov), in the consistency
  (`IsConsistent alg (productClass fun _ ↦ 𝓗_κ^<)`) and in `C⋆(ν)` (the sum in `ℝ≥0∞` of
  `ofReal Δ_a / dInf 𝓗_κ^< (ν a) m⋆`, finite by `strict_class_lower_bound`, used through
  `ENNReal.toReal`), but not in the algorithm: `IsKLUCBKurt κ alg` uses the index of `𝓗_κ`
  (decision 7). The arms, `m⋆`, the gaps, `R_T` and the limit are as in
  `klucbKurt_tendsto_regret`. -/
theorem Incognita.Statements.P005.klucbKurt_strict_class {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ}
    (hκ : 1 < κ) {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass (fun _ : α ↦
      {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
        Incognita.StochasticBandits.kurtosis Q < κ}))
    (hsub : ∃ a, 0 < Bandits.gap ν a)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsKLUCBKurt κ alg) :
    LMLExplore.Bandits.IsConsistent alg (Incognita.StochasticBandits.productClass (fun _ : α ↦
        {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
          Incognita.StochasticBandits.kurtosis Q < κ})) ∧
      Filter.Tendsto (fun T : ℕ ↦ (∫ ω, Bandits.regret ν Learning.IT.action T ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) / Real.log T)
        Filter.atTop
        (nhds (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
          ENNReal.ofReal (Bandits.gap ν a) /
            LMLExplore.Bandits.dInf {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
              Incognita.StochasticBandits.kurtosis Q < κ} (ν a)
              (⨆ b, ∫ x, id x ∂(ν b))).toReal) := by
  sorry
