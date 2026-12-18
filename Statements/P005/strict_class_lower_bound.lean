/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `cor:exact`(iv), item (i) for the strict class `𝓗_κ^<`

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Corollary `cor:exact`(iv), the identity and item (i) for `𝓗_κ^<`] Let `κ > 1`.
`𝒦_inf(P, μ; 𝓗_κ^<) = 𝒦(P, μ)` for every law `P` and `μ ∈ ℝ`; and (i) holds for every
`ν ∈ (𝓗_κ^<)^α` with at least one suboptimal arm, with `𝓗_κ^<` in place of `𝓗_κ`:
`0 < C⋆(ν) < ∞`, and every algorithm consistent over `(𝓗_κ^<)^α` satisfies
`liminf_{T → ∞} R_T / log T ≥ C⋆(ν)`, where `C⋆(ν) = ∑_{a : Δ_a > 0} Δ_a / 𝒦_inf(ν_a, m⋆; 𝓗_κ^<)`.

Differences of form with the paper:
* `𝓗_κ^<` is `{Q ∈ kurtosisLaws κ | kurtosis Q < κ}` (decision 1 of `blueprint.md`); a law is a
  probability measure `P` on `ℝ`; `𝒦_inf(P, μ; 𝒟)` is LMLExplore's `dInf 𝒟 P μ` in `ℝ≥0∞`. The
  identity is the claim of `kinf_strict_class` ([INC-P005, Lemma `lem:strict`(b)]).
* "(i) with `𝓗_κ^<` in place of `𝓗_κ`" is `cstar_lower_bound` ([INC-P005, Corollary
  `cor:exact`(i)]) with `kurtosisLaws κ` replaced by `𝓗_κ^<` everywhere: in the class of the
  instance (`ν ∈ productClass fun _ ↦ 𝓗_κ^<`, Markov), in `C⋆(ν)` (the sum in `ℝ≥0∞` of
  `ofReal Δ_a / dInf 𝓗_κ^< (ν a) m⋆`, equal to that of `𝓗_κ` by the identity) and in the
  consistency (`IsConsistent alg (productClass fun _ ↦ 𝓗_κ^<)`). The arms, `m⋆`, the gaps, the
  learners, `R_T` and the eventual form of the `liminf` are as in `cstar_lower_bound`. -/
theorem Incognita.Statements.P005.strict_class_lower_bound {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ}
    (hκ : 1 < κ) {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass (fun _ : α ↦
      {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
        Incognita.StochasticBandits.kurtosis Q < κ}))
    (hsub : ∃ a, 0 < Bandits.gap ν a) :
    (∀ (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] (μ : ℝ),
      LMLExplore.Bandits.dInf {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
          Incognita.StochasticBandits.kurtosis Q < κ} P μ =
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ) ∧
    0 < ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
        ENNReal.ofReal (Bandits.gap ν a) /
          LMLExplore.Bandits.dInf {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
            Incognita.StochasticBandits.kurtosis Q < κ} (ν a) (⨆ b, ∫ x, id x ∂(ν b)) ∧
    ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
        ENNReal.ofReal (Bandits.gap ν a) /
          LMLExplore.Bandits.dInf {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
            Incognita.StochasticBandits.kurtosis Q < κ} (ν a) (⨆ b, ∫ x, id x ∂(ν b)) < ⊤ ∧
    ∀ alg : Learning.Algorithm Unit α ℝ,
      LMLExplore.Bandits.IsConsistent alg (Incognita.StochasticBandits.productClass (fun _ : α ↦
        {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
          Incognita.StochasticBandits.kurtosis Q < κ})) →
      ∀ c : ℝ, ENNReal.ofReal c < ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
          ENNReal.ofReal (Bandits.gap ν a) /
            LMLExplore.Bandits.dInf {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
              Incognita.StochasticBandits.kurtosis Q < κ} (ν a) (⨆ b, ∫ x, id x ∂(ν b)) →
        ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
          ∫ ω, Bandits.regret ν Learning.IT.action T ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  sorry
