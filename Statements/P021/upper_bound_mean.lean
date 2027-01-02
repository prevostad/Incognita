/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustTransfer

/-! # P021, thm:main (iii): the upper bound in expectation

[INC-P021, Theorem (thm:main), item (iii)]. In the setting of item (ii), if moreover
`β_j(δ_j) = 0`, then Robust-Transfer satisfies
`E[(N_a(T)/log T - D_a(N'_a(T)/log T))_+] → 0`.

Form: that of `Incognita.Statements.P021.upper_bound`. The expectation is a lower integral, and
`ENNReal.ofReal` is the positive part.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P021

/-- [INC-P021, Theorem `thm:main`(iii)] **Upper bound in expectation**: if the profile asks for a
consistent learner at the drift of a best arm, the mean excess of `N_a(T)/log T` over
`D_a(N'_a(T)/log T)` tends to `0` for Robust-Transfer. -/
theorem upper_bound_mean {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : ∀ T, Measurable (ρ T)) {π : PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : IsRobustTransfer β π) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {j : α} (hj : (ν j)[id] = bestMean ν)
    (hβj : β j (meanDrift ν ν' j) = 0) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hreg : IsTightOrNoJump β ν ν' ρ a) :
    Tendsto (fun T : ℕ ↦ ∫⁻ x, ENNReal.ofReal (onlineCount a x.2 / Real.log T -
      robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T))
        ∂(sourceGame ν' ρ ν (fun _ ↦ π) T)) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P021
