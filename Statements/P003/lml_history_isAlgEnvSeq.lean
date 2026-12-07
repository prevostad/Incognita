/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency
public import Mathlib.Probability.HasCondDistrib

/-! # P003, lem:lml-history (second paragraph): LML algorithm-environment sequences

[INC-P003, Lemma (lem:lml-history), second paragraph]. For an algorithm-environment sequence of LML
of a bandit algorithm `σ` against the bandit environment given by `ν ∈ 𝒫^K`, the actions and
rewards of index `t - 1` satisfy the conditional-law conditions of the first paragraph, and the law
of the LML history of `T` rounds is the image of `ι_T # Q^T_{σ,ν}` by `j_T⁻¹`.

Differences of form with the paper (conventions of `Incognita.TransferBandits.Setting`,
Modelling Decisions 2, 7 and 8):

* arms are a finite type `α` with `2 ≤ Fintype.card α` (the paper's `K ≥ 2`);
* `ν ∈ 𝒫^K` is given by `[IsMarkovKernel ν]` and `∀ a, ∀ᵐ x ∂(ν a), x ∈ Set.Icc 0 1` so that LML's
  `Environment.bandit ν` elaborates directly;
* `σ` is already an LML `Algorithm Unit α ℝ` acting on real-valued histories (no clamping `c` or
  inclusion `ι_T` is needed), `j_T⁻¹` is `pairsHist`, and `Q^T_{σ,ν}` is
  `onlineKernel (TransferAlgorithm.ofAlgorithm σ) ν T s` (independent of `s`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Incognita.TransferBandits

namespace Incognita.Statements.P003

/-- [INC-P003, lem:lml-history, second paragraph] For an LML algorithm-environment sequence
`(O, A, Y)` of `σ` against `Environment.bandit ν`, the actions and rewards satisfy the
conditional-law conditions of the first paragraph, and for every `T` the law of `history O A Y T`
is the image of `Q^T_{σ,ν}` by `pairsHist` (`j_T⁻¹`). -/
theorem lml_history_isAlgEnvSeq {α : Type*} [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (σ : Algorithm Unit α ℝ) {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ∀ a, ∀ᵐ x ∂(ν a), x ∈ Set.Icc 0 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}
    (h : IsAlgEnvSeq O A Y σ (Environment.bandit ν) P) :
    (∀ t, HasCondDistrib (A t) (fun ω (i : Fin t) ↦ (A i ω, Y i ω))
      ((σ.policy t).comap (fun h ↦ (pairsHist h, ()))
        ((measurable_pairsHist t).prodMk measurable_const)) P) ∧
    (∀ t, HasCondDistrib (Y t) (fun ω ↦ (fun (i : Fin t) ↦ (A i ω, Y i ω), A t ω))
      (ν.prodMkLeft (Fin t → α × ℝ)) P) ∧
    ∀ (T : ℕ) (s : Source α),
      P.map (history O A Y T) =
        (onlineKernel (TransferAlgorithm.ofAlgorithm σ) ν T s).map pairsHist := by
  sorry

end Incognita.Statements.P003
