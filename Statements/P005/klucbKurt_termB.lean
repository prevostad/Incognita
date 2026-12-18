/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.KLUCBKurt
public import Incognita.StochasticBandits.KurtosisDual
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P005, `lem:termB`: counting the suboptimal pulls

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:termB`] Let `κ > 1`, `ν ∈ 𝓗_κ^α`, `a` a suboptimal arm,
`𝒦_a = 𝒦(ν_a, m⋆)` and `ε ∈ (0, 𝒦_a)`. For every `δ > 0`, every `T ≥ 3` and every run, with `B` as
in Lemma `lem:decomp` for this `δ`, `B ≤ n_T(ε) + C` where
`C = ∑_{s ≥ 1} 1{𝒦(P̂_{a,s}, m⋆ - δ) ≤ 𝒦_a - ε}`; and, with `k_ε = 𝒦_a - ε` and
`L_T = log T + 2 log log T + 1`,
`n_T(ε) ≤ (L_T + 2 log (1 + 2 (L_T + 2 log (4/k_ε))/k_ε))/k_ε` and
`limsup_{T → ∞} n_T(ε) / log T ≤ 1/k_ε`, where `n_T(ε) = max {n ≥ 0 : n (𝒦_a - ε) ≤ g(T, n)}`.

Differences of form with the paper:
* The arms, the instance, `m⋆` and the gaps are as in `klucbKurt_decomp`
  ([INC-P005, Lemma `lem:decomp`]); `𝒦_a` is `dInf (kurtosisLaws κ) (ν a) m⋆` in `ℝ≥0∞`, used
  through `ENNReal.toReal` (finite: at most `𝒦_∞(κ)`, `kinf_le_kinfInfty`).
* `B` and `C` depend only on the rewards of `a`, the row `ω.2 · a` of the reward array of LML's
  array model (`ω : Bandits.ArrayModel.ProbSpace α ℝ`), not on the learner: "every run" is every
  `ω`. `B` is the number of elements of the filter of `Finset.Icc 1 T` of `klucbKurt_decomp`, and
  `C` the number of elements (`Set.encard`, in `ℕ∞`) of the set of `s ≥ 1` with
  `𝒦(P̂_{a,s}, m⋆ - δ) ≤ 𝒦_a - ε`, written `𝒦(P̂_{a,s}, m⋆ - δ) + ofReal ε ≤ 𝒦_a` in `ℝ≥0∞`
  (decision 2 of `blueprint.md`; the same condition since `𝒦_a` is finite). `P̂_{a,s}` is
  `(s : ℝ≥0∞)⁻¹ • ∑_{l < s} δ_{ω.2 l a}` (decision 13). The inequality `B ≤ n_T(ε) + C` is in `ℕ∞`.
* `n_T(ε)` is the `sSup` in `ℕ` of `S_T = {n | n (𝒦_a - ε) ≤ g(T, n)}` (`g = klucbKurtThreshold`);
  the claim that `S_T` is bounded above (the paper's "max") is stated, so that `sSup` is its
  maximum (`0 ∈ S_T`).
* The `limsup` is written in eventual form (the roadmap's convention): for every real
  `c > 1/k_ε`, eventually `n_T(ε) ≤ c log T`. -/
theorem Incognita.Statements.P005.klucbKurt_termB {α : Type*} [Finite α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    {a : α} (ha : 0 < Bandits.gap ν a) {ε : ℝ} (hε : 0 < ε)
    (hεK : ε < (LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
      (⨆ b, ∫ x, id x ∂(ν b))).toReal) :
    (∀ δ : ℝ, 0 < δ → ∀ T : ℕ, 3 ≤ T → ∀ ω : Bandits.ArrayModel.ProbSpace α ℝ,
      ((((Finset.Icc 1 T).filter fun s : ℕ ↦
          (s : ENNReal) * LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l a))
            ((⨆ b, ∫ x, id x ∂(ν b)) - δ) ≤
          ENNReal.ofReal (Incognita.StochasticBandits.klucbKurtThreshold T s)).card : ℕ) : ℕ∞) ≤
        ((sSup {n : ℕ | (n : ℝ) * ((LMLExplore.Bandits.dInf
            (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε) ≤
            Incognita.StochasticBandits.klucbKurtThreshold T n} : ℕ) : ℕ∞) +
          {s : ℕ | 1 ≤ s ∧
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
              ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l a))
              ((⨆ b, ∫ x, id x ∂(ν b)) - δ) + ENNReal.ofReal ε ≤
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
              (⨆ b, ∫ x, id x ∂(ν b))}.encard) ∧
    (∀ T : ℕ, 3 ≤ T →
      BddAbove {n : ℕ | (n : ℝ) * ((LMLExplore.Bandits.dInf
          (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
          (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε) ≤
          Incognita.StochasticBandits.klucbKurtThreshold T n} ∧
      ((sSup {n : ℕ | (n : ℝ) * ((LMLExplore.Bandits.dInf
          (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
          (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε) ≤
          Incognita.StochasticBandits.klucbKurtThreshold T n} : ℕ) : ℝ) ≤
        (Real.log T + 2 * Real.log (Real.log T) + 1 +
            2 * Real.log (1 + 2 * (Real.log T + 2 * Real.log (Real.log T) + 1 +
              2 * Real.log (4 / ((LMLExplore.Bandits.dInf
                (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
                (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε))) /
              ((LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
                (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε))) /
          ((LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε)) ∧
    ∀ c : ℝ, 1 / ((LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
        (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε) < c →
      ∀ᶠ T : ℕ in Filter.atTop,
        ((sSup {n : ℕ | (n : ℝ) * ((LMLExplore.Bandits.dInf
            (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε) ≤
            Incognita.StochasticBandits.klucbKurtThreshold T n} : ℕ) : ℝ) ≤ c * Real.log T := by
  sorry
