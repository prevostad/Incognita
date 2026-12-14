/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P004, `lem:termC`: the deviations of the suboptimal arm

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:termC`] Under the hypotheses of Lemma `lem:termB` (`ν ∈ 𝒮^α` with
`m⋆ < 1`, `i` a suboptimal arm, `δ ∈ (0, (1 - m⋆) 𝒦_i / 2)`), `Λ̃_i(δ) > 0` and
`E T_C ≤ 1 / (1 - e^{-Λ̃_i(δ)})`, where `T_C = ∑_{s ≥ 1} 1{𝒦_inf(ν̂_{i,s}, m⋆) ≤ u_i}`,
`u_i = 𝒦_i - δ/(1 - m⋆)` and `Λ̃_i(δ) = Λ̃(ν_i, m⋆, u_i)`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` and `[MeasurableSpace α]`; the instance
  `ν : Kernel α ℝ` with `ν ∈ productClass (fun _ ↦ semiBoundedLaws)` and `[IsMarkovKernel ν]`;
  `m⋆`, gaps, `𝒦_i` (through `ENNReal.toReal`) and `Λ̃` (`chernoffRate`) as in
  `imed_pullCount_le`.
* `T_C` is a function of the reward array only, as in `imed_termB` ([INC-P004, Lemma `lem:termB`]):
  the number of elements (`Set.encard`, in `ℕ∞ ⊆ ℝ≥0∞`) of the set of `s ≥ 1` with
  `𝒦_inf(ν̂_{i,s}, m⋆) ≤ u_i` (compared in `EReal`), `ν̂_{i,s}` the empirical law of
  `ω.2 0 i, …, ω.2 (s - 1) i`. `E T_C` is its lower integral against LML's array measure
  `Bandits.ArrayModel.arrayMeasure ν`, the law of the run (Definition `def:run`).
* The learner, the horizon `T` and the level `μ` of the hypotheses of Lemma `lem:termB` do not
  enter `T_C` nor the claim, so they are not arguments (with the learner `imed` and `T = 1` the
  statement with these arguments is equivalent to this one).
* `1 / (1 - e^{-Λ̃_i(δ)})` is a positive real number by the first claim, written
  `ENNReal.ofReal (1 / (1 - Real.exp (-Λ̃_i(δ))))`. -/
theorem Incognita.Statements.P004.imed_termC {α : Type*} [Finite α] [Nontrivial α]
    [MeasurableSpace α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1)
    {i : α} (hi : 0 < Bandits.gap ν i) {δ : ℝ} (hδ : 0 < δ)
    (hδK : δ < (1 - ⨆ a, ∫ x, id x ∂(ν a)) *
      (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
        (⨆ a, ∫ x, id x ∂(ν a))).toReal / 2) :
    0 < Incognita.StochasticBandits.chernoffRate (ν i) (⨆ a, ∫ x, id x ∂(ν a))
        ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
          (⨆ a, ∫ x, id x ∂(ν a))).toReal - δ / (1 - ⨆ a, ∫ x, id x ∂(ν a))) ∧
    ∫⁻ ω, (({s : ℕ | 1 ≤ s ∧
          ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
            ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l i))
            (⨆ a, ∫ x, id x ∂(ν a)) : ENNReal) : EReal) ≤
          (((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
            (⨆ a, ∫ x, id x ∂(ν a))).toReal - δ / (1 - ⨆ a, ∫ x, id x ∂(ν a)) : ℝ) :
              EReal)}.encard : ℕ∞) : ENNReal) ∂(Bandits.ArrayModel.arrayMeasure ν) ≤
      ENNReal.ofReal (1 / (1 - Real.exp (-Incognita.StochasticBandits.chernoffRate (ν i)
        (⨆ a, ∫ x, id x ∂(ν a))
        ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
          (⨆ a, ∫ x, id x ∂(ν a))).toReal - δ / (1 - ⨆ a, ∫ x, id x ∂(ν a)))))) := by
  sorry
