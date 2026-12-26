/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CappedTransfer
public import Incognita.TransferBandits.SourceStrategy

/-! # P016, cor:exact: exact asymptotics for random sizes

[INC-P016, Corollary (cor:exact)]. Let `d`, `K`, `L` and `I` be as in thm:main, let `N'(T)` be a
size rule for every `T`, `(ν, ν') ∈ I` and `a` a suboptimal arm. Assume that `a` is not critical or
that `(N'_a(T)/log T)_{T ≥ 2}` is tight. Then Capped-Transfer belongs to `𝒞(I, N')` and
`E |N_a(T)/log T - D_a(N'_a(T)/log T)| → 0`, while every learner of `𝒞(I, N')` satisfies the lower
bound (iii) of thm:main.

Form: the conventions are those of `Incognita.Statements.P016.sample_path_lower_bound` and
`Incognita.Statements.P016.capped_upper_bound`; the schedule `S` is any one. The expectation of the
absolute value is a lower integral in `ℝ≥0∞`. The lower bound is written as in
`sample_path_lower_bound` (iii).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P016

/-- [INC-P016, Corollary `cor:exact`] For size rules, if the arm is not critical or its ratios are
tight, Capped-Transfer is consistent and `N_a(T)/log T - D_a(N'_a(T)/log T) → 0` in `L¹`; every
consistent learner pulls the arm at least `(E[D_a(N'_a(T)/log T)] - o(1)) log T` times on
average. -/
theorem exact_asymptotics {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ) {a : α}
    (ha : (ν a)[id] < bestMean ν) (hcrit : ¬ IsCriticalArm 𝓕 L ν ν' a ∨ HasTightRatio ν' ρ a) :
    IsConsistentUnder I ρ (fun _ ↦ (cappedTransfer h𝓕 L S).toPriorData) ∧
    Tendsto (fun T : ℕ ↦ ∫⁻ x, ENNReal.ofReal |(onlineCount a x.2 : ℝ) / Real.log T -
        unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T)|
      ∂(sourceGame ν' ρ ν (fun _ ↦ (cappedTransfer h𝓕 L S).toPriorData) T)) atTop (𝓝 0) ∧
    ∀ π : ℕ → PriorDataAlgorithm (Source α) α, IsConsistentUnder I ρ π →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
        ∫⁻ x, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
            ∂(sourceGame ν' ρ ν π T) ≤
          (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) /
            ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε := by
  sorry

end Incognita.Statements.P016
