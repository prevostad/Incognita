/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CriticalArm
public import Incognita.TransferBandits.SourceStrategy

/-! # P016, cor:nobest: no learner is optimal for all sizes

[INC-P016, Corollary (cor:nobest)]. Let `d`, `K`, `L` and `I` be as in thm:main, `(ν, ν') ∈ I`, and
let `a` be a critical arm. For every learner `π ∈ 𝒞_det(I)` there are a learner `π' ∈ 𝒞_det(I)` and
deterministic sizes such that, for these sizes, `liminf_T E_π[N_a(T)]/log T ≥ 1/𝒦^∞_a > 0` and
`sup_{T ≥ 1} E_{π'}[N_a(T)] < ∞`.

Form: the conventions are those of `Incognita.Statements.P016.learner_rate`. A critical arm is a
suboptimal arm (def:constant) with `IsCriticalArm`. The `liminf` and the supremum are in `ℝ≥0∞`; the
supremum includes `T = 0`, where the number of pulls is `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P016

/-- [INC-P016, Corollary `cor:nobest`] At a critical arm, for every learner `π` consistent for all
deterministic sizes there are another one `π'` and deterministic sizes for which `π` pulls the arm
at least `(1/𝒦^∞_a - o(1)) log T` times, with `1/𝒦^∞_a > 0`, and `π'` a bounded number of times. -/
theorem no_best_learner {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {a : α} (ha : (ν a)[id] < bestMean ν) (hcrit : IsCriticalArm 𝓕 L ν ν' a)
    {π : ℕ → PriorDataAlgorithm (Source α) α} (hπ : IsConsistentOnAllSizes I π) :
    ∃ (π' : ℕ → PriorDataAlgorithm (Source α) α) (n : ℕ → α → ℕ), IsConsistentOnAllSizes I π' ∧
      (unitLimitKinf 𝓕 (L a) (ν a) (ν' a) (bestMean ν))⁻¹ ≤ liminf (fun T : ℕ ↦
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' (fun T ↦ constSize (n T)) ν π T)) /
          ENNReal.ofReal (Real.log T)) atTop ∧
      0 < (unitLimitKinf 𝓕 (L a) (ν a) (ν' a) (bestMean ν))⁻¹ ∧
      (⨆ T : ℕ, ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(sourceGame ν' (fun T ↦ constSize (n T)) ν π' T)) < ∞ := by
  sorry

end Incognita.Statements.P016
