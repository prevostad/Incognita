/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustExponent

/-! # P021, cor:sharp (ii): no part of a profile is superfluous

[INC-P021, Corollary (cor:sharp), item (ii)]. Let `M = 1`, `K = 2`, let `β` be a profile, and let
`x ∈ (0, 1)` be a point of continuity of `β_1`. For every `η > 0` there is an instance of `Θ` with
the single best arm `1` and `δ_1 = x` on which, when `N'_1(T) ≥ (log T)²`, every learner satisfying
the hypothesis of thm:exponent (i) has a regret exponent at least `β_1(x) - η`.

Form: that of `Incognita.Statements.P021.exponent_lower`. The two arms are `k` (the paper's arm `1`)
and `j`, so `μ_(2)` is the mean of `j`. The profile is defined on `[0, 1]`, so its continuity is
that within the box. The instance is chosen before the source strategy and the learner. The sizes
satisfy `N'_1(T) ≥ (log T)²` almost surely.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

namespace Incognita.Statements.P021

/-- [INC-P021, Corollary `cor:sharp`(ii)] **No part of a profile is superfluous**: at a point of
continuity `x ∈ (0, 1)` of the profile, some instance with the drift `x` forces a regret exponent at
least `β_k(x) - η` on every learner that is as good as Robust-Transfer when `k` is suboptimal. -/
theorem profile_sharp {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : Fintype.card α = 2) {k j : α} (hjk : j ≠ k) {β : α → (Fin 1 → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousWithinAt (β k) (Set.Icc 0 1) fun _ ↦ x) {η : ℝ} (hη : 0 < η) :
    ∃ (ν : Kernel α ℝ) (ν' : Kernel (α × Fin 1) ℝ), (ν, ν') ∈ unitSourceInstances α (Fin 1) ∧
      (ν j)[id] < (ν k)[id] ∧ meanDrift ν ν' k = (fun _ ↦ x) ∧
      ∀ ρ : ℕ → SourceSpace (α × Fin 1) → α × Fin 1 → ℕ, (∀ T, Measurable (ρ T)) →
        (∀ T : ℕ, ∀ᵐ ω ∂(sourceMeasure ν'), Real.log T ^ 2 ≤ ρ T ω (k, 0)) →
        ∀ π : ℕ → PriorDataAlgorithm (Source (α × Fin 1)) α,
          HasLargeSourceBound ν' ρ ν π k (ν j)[id]
            (β k fun i ↦ max ((ν j)[id] - (ν' (k, i))[id]) 0) →
          β k (fun _ ↦ x) - η ≤ regretExponent ν' ρ ν π := by
  sorry

end Incognita.Statements.P021
