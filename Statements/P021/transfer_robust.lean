/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustTransfer

/-! # P021, thm:main (ii): Robust-Transfer is robust

[INC-P021, Theorem (thm:main), item (ii), first sentence]. Let `K ≥ 2`, `M ≥ 1`, let `β` be a
profile and `N'` any source strategy. Then Robust-Transfer belongs to `𝒞(β, N')`.

Form: that of `Incognita.Statements.P021.lower_bound`. "Any source strategy" is a sequence `ρ` of
measurable size maps, with no stopping property. Ties are broken arbitrarily in the paper, so the
statement is for every learner `π` with the property `IsRobustTransfer β`; it does not depend on the
horizon, and the sequence of learners is `fun _ ↦ π`.
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P021

/-- [INC-P021, Theorem `thm:main`(ii), membership of the class] Robust-Transfer with the profile `β`
belongs to `𝒞(β, N')`, for every source strategy: at every instance with a single best arm `k`, its
regret exponent is at most `β_k(δ_k)`. -/
theorem transfer_robust {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : ∀ T, Measurable (ρ T)) {π : PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : IsRobustTransfer β π) :
    IsRobustUnder β ρ fun _ ↦ π := by
  sorry

end Incognita.Statements.P021
