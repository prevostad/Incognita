/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustTransfer

/-! # P021, thm:main (ii): the upper bound in probability

[INC-P021, Theorem (thm:main), item (ii), second sentence]. Let `K ≥ 2`, `M ≥ 1`, let `β` be a
profile and `N'` any source strategy. For every `(ν, ν') ∈ Θ` with a best arm `j` such that
`β_j(δ_j) < 1`, every suboptimal arm `a` satisfying ass:regular and every `ε > 0`, Robust-Transfer
satisfies `ℙ(N_a(T) > (D_a(N'_a(T)/log T) + ε) log T) → 0`.

Form: that of `Incognita.Statements.P021.lower_bound` and, for the strategy and the learner, of
`Incognita.Statements.P021.transfer_robust`. The best arm `j` need not be the only one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped Topology

namespace Incognita.Statements.P021

/-- [INC-P021, Theorem `thm:main`(ii), the bound] **Upper bound in probability**: if the profile
asks for a sublinear regret at the drift of a best arm, then, with probability tending to `1`,
Robust-Transfer pulls a suboptimal arm `a` at most `(D_a(N'_a(T)/log T) + ε) log T` times. -/
theorem upper_bound {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : ∀ T, Measurable (ρ T)) {π : PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : IsRobustTransfer β π) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {j : α} (hj : (ν j)[id] = bestMean ν)
    (hβj : β j (meanDrift ν ν' j) < 1) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hreg : IsTightOrNoJump β ν ν' ρ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν (fun _ ↦ π) T
      {x | (robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T) + ε) *
        Real.log T < (onlineCount a x.2 : ℝ)}) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P021
