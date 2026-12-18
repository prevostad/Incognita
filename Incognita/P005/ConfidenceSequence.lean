/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.UpperDeviation

/-! # P005, `cor:confseq`: a scale-free confidence sequence for the mean

Proof of the frozen statement `Incognita.Statements.P005.confidence_sequence` ([INC-P005,
Corollary `cor:confseq`]), as in the paper: the law of `-X_1` is in `𝓗_κ` (P007's
`map_affine_mem_kurtosisLaws`) with mean `-m(P)`; outside the two events of `thm:deviation`(i)
(`kinf_upper_deviation`) for `X` and for `-X`, `m(P)` is in the set defining `U⁺_n` and `-m(P)` in
the set defining `U⁻_n`, for every `n ≥ 1`.
-/

@[expose] public section

open MeasureTheory Finset

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- [INC-P005, Corollary `cor:confseq`] Let `κ > 1`, `P ∈ 𝓗_κ`, `X_1, X_2, …` independent with law
`P`, `P̂_n = (1/n) ∑_{i ≤ n} δ_{X_i}`, `P̂⁻_n` the empirical law of `-X_1, …, -X_n`, `x ≥ 0` and
`b_n := x + 1 + 2 log (n + 1)`. Let `U⁺_n := sup {μ : n 𝒦(P̂_n, μ) ≤ b_n}` and
`U⁻_n := sup {μ : n 𝒦(P̂⁻_n, μ) ≤ b_n}`. Then `ℙ(∀ n ≥ 1 : -U⁻_n ≤ m(P) ≤ U⁺_n) ≥ 1 - 2 e^{-x}`.
The proof is the paper's: a union bound on the events of `thm:deviation`(i) for `X` and `-X`. -/
theorem confidence_sequence {κ : ℝ} (hκ : 1 < κ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.kurtosisLaws κ)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ) (x : ℝ) (hx : 0 ≤ x) :
    1 - ENNReal.ofReal (2 * Real.exp (-x)) ≤
      ℙ {ω | ∀ n : ℕ, 1 ≤ n →
        -sSup ((fun μ : ℝ ↦ (μ : EReal)) '' {μ : ℝ | (n : ENNReal) *
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
              ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (-X l ω)) μ ≤
            ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1))}) ≤
          ((∫ y, id y ∂P : ℝ) : EReal) ∧
        ((∫ y, id y ∂P : ℝ) : EReal) ≤
          sSup ((fun μ : ℝ ↦ (μ : EReal)) '' {μ : ℝ | (n : ENNReal) *
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
              ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω)) μ ≤
            ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1))})} := by
  have : IsProbabilityMeasure P := hP.1
  set m := ∫ y, id y ∂P with hm
  -- the law of `-X_1`: in `𝓗_κ`, with mean `-m`
  set Pn := P.map fun y ↦ -y with hPn
  have hneg : (fun y : ℝ ↦ 0 + (-1) * y) = fun y ↦ -y := by
    ext y
    ring
  have hPnmem : Pn ∈ kurtosisLaws κ := by
    rw [hPn, ← hneg]
    exact Incognita.P007.map_affine_mem_kurtosisLaws hP 0 (by norm_num)
  have hmn : ∫ y, id y ∂Pn = -m := by
    rw [hPn, integral_map (by fun_prop) (by fun_prop)]
    exact integral_neg _
  have hXn : ∀ n, ProbabilityTheory.HasLaw (fun ω ↦ -X n ω) Pn ℙ := fun n ↦
    (⟨by fun_prop, rfl⟩ : ProbabilityTheory.HasLaw (fun y : ℝ ↦ -y) Pn P).fun_comp (hX n)
  have hindn : ProbabilityTheory.iIndepFun (fun n ω ↦ -X n ω) ℙ :=
    hind.comp (fun _ y ↦ -y) fun _ ↦ measurable_neg
  have hplus := (kinf_upper_deviation hκ hP hX hind).1 x hx
  have hminus := (kinf_upper_deviation hκ hPnmem hXn hindn).1 x hx
  rw [hmn] at hminus
  set Ep := {ω | ∃ n : ℕ, 1 ≤ n ∧
    ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1)) ≤
      (n : ℝ≥0∞) * LMLExplore.Bandits.dInf (kurtosisLaws κ)
        ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (X l ω)) m} with hEp
  set Em := {ω | ∃ n : ℕ, 1 ≤ n ∧
    ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1)) ≤
      (n : ℝ≥0∞) * LMLExplore.Bandits.dInf (kurtosisLaws κ)
        ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (-X l ω)) (-m)} with hEm
  -- outside `Ep ∪ Em`, the two inequalities hold for every `n ≥ 1`
  have hsub : (Ep ∪ Em)ᶜ ⊆ {ω | ∀ n : ℕ, 1 ≤ n →
      -sSup ((fun μ : ℝ ↦ (μ : EReal)) '' {μ : ℝ | (n : ℝ≥0∞) *
          LMLExplore.Bandits.dInf (kurtosisLaws κ)
            ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (-X l ω)) μ ≤
          ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1))}) ≤ (m : EReal) ∧
      (m : EReal) ≤ sSup ((fun μ : ℝ ↦ (μ : EReal)) '' {μ : ℝ | (n : ℝ≥0∞) *
          LMLExplore.Bandits.dInf (kurtosisLaws κ)
            ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (X l ω)) μ ≤
          ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1))})} := by
    intro ω hω n hn
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, hEp, hEm, Set.mem_ofPred_eq,
      not_exists, not_and, not_le] at hω
    refine ⟨?_, le_sSup ⟨m, (hω.1 n hn).le, rfl⟩⟩
    rw [EReal.neg_le]
    exact le_sSup ⟨-m, (hω.2 n hn).le, by simp⟩
  -- the union bound
  have hunion : ℙ (Ep ∪ Em) ≤ ENNReal.ofReal (2 * Real.exp (-x)) := by
    calc ℙ (Ep ∪ Em) ≤ ℙ Ep + ℙ Em := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-x)) + ENNReal.ofReal (Real.exp (-x)) := add_le_add hplus hminus
      _ = ENNReal.ofReal (2 * Real.exp (-x)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
  calc 1 - ENNReal.ofReal (2 * Real.exp (-x)) ≤ 1 - ℙ (Ep ∪ Em) := tsub_le_tsub_left hunion 1
    _ ≤ ℙ (Ep ∪ Em)ᶜ := by
        rw [tsub_le_iff_left, ← measure_univ (μ := ℙ), ← Set.union_compl_self (Ep ∪ Em)]
        exact measure_union_le _ _
    _ ≤ _ := measure_mono hsub

end Incognita.P005
