/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.TransferBandits.DriftSets
public import Incognita.TransferBandits.LawDrift
public import LMLExplore.Bandits.LaiRobbins
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # P008, `lem:alternative`: the alternative stays in the drift set

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore.Bandits Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P008

/-- [INC-P008, Lemma `lem:alternative`] Let `K ≥ 2`, `L ∈ (0, ∞)^K`, let `ℐ` be one of the four
drift sets `𝒫_L`, `𝒫^<_L`, `𝒫^+_L`, `𝒫^{+,<}_L`, let `(ν, ν') ∈ ℐ` with `μ⋆ < 1`, let `a` be a
suboptimal arm of `ν` and `ε > 0`. There are `Q, Q' ∈ 𝒫` such that the pair `(ν₂, ν₂')` agreeing
with `(ν, ν')` outside `a` and taking values `Q, Q'` at `a` satisfies:
(a) `(ν₂, ν₂') ∈ ℐ`;
(b) `m(Q) > μ⋆`, hence every arm `k ≠ a` is suboptimal for `ν₂`;
(c) `KL(ν_a, Q) ≤ 𝒦_inf(ν_a, μ⋆) + ε` and `KL(ν'_a, Q') ≤ 𝒦_inf(ν'_a, μ⋆ - L_a) + ε`;
(d) if `μ'_a > μ⋆ - L_a`, then `Q' = ν'_a`.

Differences of form with the paper:
* Arms are a finite type `α` with `[Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]`
  and `2 ≤ Fintype.card α`.
* Instead of existential `Q, Q'` plus an update map, the statement directly asserts the existence
  of kernels `ν₂, ν₂' : Kernel α ℝ` with `ν₂ a ∈ unitLaws`, `ν₂' a ∈ unitLaws`, and
  `∀ k, k ≠ a → ν₂ k = ν k ∧ ν₂' k = ν' k` (equivalent since `α` has measurable singletons).
* Means are Bochner integrals `(ν k)[id]`, `μ⋆` is `bestMean ν`, suboptimality of `k` under `ν₂`
  is `(ν₂ k)[id] < bestMean ν₂`, and the divergence bounds are in `ℝ≥0∞` using `klDiv`, `dInf`
  and `ENNReal.ofReal ε`. -/
theorem alternative_in_drift_set {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I) (h1 : bestMean ν < 1)
    {a : α} (ha : (ν a)[id] < bestMean ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν₂ ν₂' : Kernel α ℝ,
      ν₂ a ∈ Incognita.BatchedBandits.unitLaws ∧
      ν₂' a ∈ Incognita.BatchedBandits.unitLaws ∧
      (∀ k, k ≠ a → ν₂ k = ν k ∧ ν₂' k = ν' k) ∧
      (ν₂, ν₂') ∈ I ∧
      bestMean ν < (ν₂ a)[id] ∧
      (∀ k, k ≠ a → (ν₂ k)[id] < bestMean ν₂) ∧
      klDiv (ν a) (ν₂ a) ≤ dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) +
        ENNReal.ofReal ε ∧
      klDiv (ν' a) (ν₂' a) ≤ dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) +
        ENNReal.ofReal ε ∧
      (bestMean ν - L a < (ν' a)[id] → ν₂' a = ν' a) := by
  sorry

end Incognita.Statements.P008
