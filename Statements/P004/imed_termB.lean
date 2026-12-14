/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P004, `lem:termB`: the rounds at which some empirical mean is high

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:termB`] Let `ν ∈ 𝒮^α` with `m⋆ < 1`, let `i` be a suboptimal arm,
`δ ∈ (0, (1 - m⋆) 𝒦_i / 2)`, `μ = m⋆ - δ` and `T ≥ 1`, and let `u_i = 𝒦_i - δ/(1 - m⋆)` and
`M_T = log T / (𝒦_i - 2δ/(1 - m⋆))`. Consider IMED with any tie rule. Then, with
`T_B = ∑_{t=K}^{T-1} 1{A_t = i, m̂⋆(t) > μ}` as in Lemma `lem:decomp`, on every run
`T_B ≤ ∑_{s ≥ 1} 1{s 𝒦_inf(ν̂_{i,s}, μ) ≤ log T} ≤ M_T + T_C`, where
`T_C = ∑_{s ≥ 1} 1{𝒦_inf(ν̂_{i,s}, m⋆) ≤ u_i}`.

Differences of form with the paper:
* The arms, the instance, the learner and the run are as in `imed_decomp`
  ([INC-P004, Lemma `lem:decomp`]): `[Fintype α] [Nontrivial α]`, `K = Fintype.card α`,
  `ν ∈ productClass (fun _ ↦ semiBoundedLaws)`, `IsIMED alg`, LML's array model
  (`Bandits.ArrayModel.arrayMeasure ν`, `action alg t ω`, `hist alg ω t`, rounds from `0`);
  `T_B` is the number of elements of the filter of `Finset.Ico K T`, cast to `ℝ≥0∞`; "on every
  run" is "almost surely".
* `m⋆` is `⨆ a, ∫ x, id x ∂(ν a)`, gaps are LML's `gap ν a`, and
  `𝒦_i = 𝒦_inf(ν_i, m⋆)` is `dInf semiBoundedLaws (ν i) m⋆` used through `ENNReal.toReal`
  (finite under these hypotheses, `main_constants`), as in `imed_pullCount_le`.
* `ν̂_{i,s}` is the empirical law of the first `s` rewards `ω.2 0 i, …, ω.2 (s - 1) i` of the
  row `i` of the reward array, `(s : ℝ≥0∞)⁻¹ • ∑_{l < s} δ_{ω.2 l i}` (Definition `def:run`).
* The sums over `s ≥ 1` of indicators are the numbers of elements (`Set.encard`, in
  `ℕ∞ ⊆ ℝ≥0∞`) of the sets of `s ≥ 1` satisfying the conditions. The condition
  `s 𝒦_inf(ν̂_{i,s}, μ) ≤ log T` is written in `ℝ≥0∞` (`log T ≥ 0`, through `ENNReal.ofReal`);
  the condition `𝒦_inf(ν̂_{i,s}, m⋆) ≤ u_i` compares a value of `[0, ∞]` with a real number, in
  `EReal`, as in `subopt_chernoff`. `M_T ≥ 0` enters through `ENNReal.ofReal`. -/
theorem Incognita.Statements.P004.imed_termB {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1)
    {i : α} (hi : 0 < Bandits.gap ν i) {δ : ℝ} (hδ : 0 < δ)
    (hδK : δ < (1 - ⨆ a, ∫ x, id x ∂(ν a)) *
      (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
        (⨆ a, ∫ x, id x ∂(ν a))).toReal / 2)
    {T : ℕ} (hT : 1 ≤ T)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν),
      ((((Finset.Ico (Fintype.card α) T).filter fun t ↦
          Bandits.ArrayModel.action alg t ω = i ∧
            (⨆ a, ∫ x, id x ∂(ν a)) - δ <
              Incognita.StochasticBandits.imedBestMean t (Bandits.ArrayModel.hist alg ω t)).card :
                ℕ) : ENNReal) ≤
        (({s : ℕ | 1 ≤ s ∧ (s : ENNReal) *
            LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
              ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l i))
              ((⨆ a, ∫ x, id x ∂(ν a)) - δ) ≤
            ENNReal.ofReal (Real.log T)}.encard : ℕ∞) : ENNReal) ∧
      (({s : ℕ | 1 ≤ s ∧ (s : ENNReal) *
            LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
              ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l i))
              ((⨆ a, ∫ x, id x ∂(ν a)) - δ) ≤
            ENNReal.ofReal (Real.log T)}.encard : ℕ∞) : ENNReal) ≤
        ENNReal.ofReal (Real.log T /
          ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
            (⨆ a, ∫ x, id x ∂(ν a))).toReal - 2 * δ / (1 - ⨆ a, ∫ x, id x ∂(ν a)))) +
        (({s : ℕ | 1 ≤ s ∧
            ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
              ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l i))
              (⨆ a, ∫ x, id x ∂(ν a)) : ENNReal) : EReal) ≤
            (((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
              (⨆ a, ∫ x, id x ∂(ν a))).toReal - δ / (1 - ⨆ a, ∫ x, id x ∂(ν a)) : ℝ) :
                EReal)}.encard : ℕ∞) : ENNReal) := by
  sorry
