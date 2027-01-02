/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustProfile

/-! # P021, thm:main (i): the lower bound in expectation

[INC-P021, the sentence after Theorem (thm:main)]. In the setting of thm:main (i), "since `D_a` is
bounded, (i) also gives the bound in expectation: the lower limit of
`E[N_a(T)]/log T - E[D_a(N'_a(T)/log T)]` is at least `0`".

Form: that of `Incognita.Statements.P021.lower_bound`. The lower limit is written "for every
`ε > 0`, for all large `T`, `E[D_a(N'_a(T)/log T)] ≤ E[N_a(T)]/log T + ε`". The integrals are those
of bounded measurable functions of `x`: `N_a(T) ≤ T` and `0 ≤ D_a ≤ 1/𝒦_a`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

namespace Incognita.Statements.P021

/-- [INC-P021, Theorem `thm:main`(i), its consequence in expectation, stated after the theorem] The
lower limit of `E[N_a(T)]/log T - E[D_a(N'_a(T)/log T)]` is at least `0` for a learner that is
robust for the profile `β`. -/
theorem lower_bound_mean {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : IsSourceStrategy ρ) {π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : IsRobustUnder β ρ π) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hreg : IsTightOrNoJump β ν ν' ρ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      ∫ x, robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T)
          ∂(sourceGame ν' ρ ν π T) ≤
        (∫ x, (onlineCount a x.2 : ℝ) ∂(sourceGame ν' ρ ν π T)) / Real.log T + ε := by
  sorry

end Incognita.Statements.P021
