/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.KurtosisDual
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P005, `lem:termC`: the deviations of the suboptimal arm

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:termC`] Let `κ > 1`, `ν ∈ 𝓗_κ^α`, `a` a suboptimal arm,
`𝒦_a = 𝒦(ν_a, m⋆)` and `ε ∈ (0, 𝒦_a)`. Let `(δ, J, η)` be given by Theorem `thm:deviation`(ii)
applied to `(P, μ, ε) := (ν_a, m⋆, ε)`, and let `C = ∑_{s ≥ 1} 1{𝒦(P̂_{a,s}, m⋆ - δ) ≤ 𝒦_a - ε}` be
as in Lemma `lem:termB` for this `δ`. Then `E[C] ≤ C_a(ε) := 2J / (e^{2η²} - 1) < ∞`.

Differences of form with the paper:
* "`(δ, J, η)` given by Theorem `thm:deviation`(ii)" is every triple `δ > 0`, `J ∈ ℕ`, `η > 0`
  satisfying the conclusion of `kinf_lower_deviation` ([INC-P005, Theorem `thm:deviation`(ii)])
  at `(ν_a, m⋆, ε)`: for every probability space `Ω : Type u` and every independent sequence
  `X 0, X 1, …` of law `ν_a` on it, `ℙ(𝒦(P̂_n, m⋆ - δ) + ε ≤ 𝒦_a) ≤ 2 J e^{-2 n η²}` for `n ≥ 1`
  (the hypothesis `hdev`, written as the conclusion of that statement). The arms are in the same
  universe `u` (`α : Type u`), so that the array model is one of these probability spaces.
* The arms are a finite type `α` with at least two elements and `[MeasurableSpace α]`; the
  instance is `ν : Kernel α ℝ` (Markov) in `productClass fun _ ↦ kurtosisLaws κ` (`𝓗_κ^α`),
  `m⋆ = ⨆ b, ∫ x, id x ∂(ν b)`, gaps LML's `gap ν b`; `𝒦_a` is `dInf (kurtosisLaws κ) (ν a) m⋆` in
  `ℝ≥0∞`, used through `ENNReal.toReal` in the hypothesis `ε < 𝒦_a` (it is finite,
  `kinf_le_kinfInfty`).
* `C` is a function of the rewards of `a` only, as in `klucbKurt_termB` ([INC-P005, Lemma
  `lem:termB`]): the number of elements (`Set.encard`, in `ℕ∞ ⊆ ℝ≥0∞`) of the set of `s ≥ 1`
  with `𝒦(P̂_{a,s}, m⋆ - δ) + ofReal ε ≤ 𝒦_a`, where `P̂_{a,s}` is the empirical law of the
  first `s` entries `ω.2 0 a, …, ω.2 (s - 1) a` of the row `a` of LML's reward array. `E[C]` is
  its lower integral against `Bandits.ArrayModel.arrayMeasure ν`, the law of the run.
* The learner, `T` and the lemma `lem:decomp` do not enter `C` nor the claim, so they are not
  arguments. `C_a(ε) < ∞` holds since `2J / (e^{2η²} - 1)` is a real number (`η > 0`); the bound
  enters through `ENNReal.ofReal`. -/
theorem Incognita.Statements.P005.klucbKurt_termC.{u} {α : Type u} [Finite α] [Nontrivial α]
    [MeasurableSpace α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    {a : α} (ha : 0 < Bandits.gap ν a) {ε : ℝ} (hε : 0 < ε)
    (hεK : ε < (LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
      (⨆ b, ∫ x, id x ∂(ν b))).toReal)
    {δ : ℝ} (hδ : 0 < δ) {J : ℕ} {η : ℝ} (hη : 0 < η)
    (hdev : ∀ (Ω : Type u) [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure ℙ] (X : ℕ → Ω → ℝ),
        (∀ n, ProbabilityTheory.HasLaw (X n) (ν a) ℙ) → ProbabilityTheory.iIndepFun X ℙ →
        ∀ n : ℕ, 1 ≤ n →
          ℙ {ω | LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
              ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
              ((⨆ b, ∫ x, id x ∂(ν b)) - δ) + ENNReal.ofReal ε ≤
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
              (⨆ b, ∫ x, id x ∂(ν b))} ≤
          ENNReal.ofReal (2 * J * Real.exp (-(2 * n * η ^ 2)))) :
    ∫⁻ ω, (({s : ℕ | 1 ≤ s ∧
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l a))
            ((⨆ b, ∫ x, id x ∂(ν b)) - δ) + ENNReal.ofReal ε ≤
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b))}.encard : ℕ∞) : ENNReal)
        ∂(Bandits.ArrayModel.arrayMeasure ν) ≤
      ENNReal.ofReal (2 * J / (Real.exp (2 * η ^ 2) - 1)) := by
  sorry
