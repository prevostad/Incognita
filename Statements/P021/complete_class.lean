/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustRuns

/-! # P021, cor:complete (i): the exponents of Robust-Transfer against those of any learner

[INC-P021, Corollary (cor:complete), item (i)]. Let `π` be any learner, let `N'(T)` be a size rule
for every `T`, and run Robust-Transfer with the own profile `β^π` of `π` (eq:own). For every
`(ν, ν') ∈ Θ` with a single best arm `k`, the regret exponent of Robust-Transfer is at most
`β^π_k(δ_k)`.

Form: that of `Incognita.Statements.P021.transfer_robust`. `β^π` is `ownProfile ρ π`, for the
learner `π`, which may depend on the horizon, and the source strategy `ρ`. Robust-Transfer is any
learner `π'` with the property `IsRobustTransfer (ownProfile ρ π)`. The conclusion is
`IsRobustUnder` for the profile `β^π`.
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P021

/-- [INC-P021, Corollary `cor:complete`(i)] **Complete class, the exponents**: with the own profile
of a learner `π`, the regret exponent of Robust-Transfer at an instance with a single best arm `k`
is at most the worst exponent of `π` over the instances with the best arm `k` and no larger
drift. -/
theorem complete_class {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M)
    {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ} (hρ : IsSourceStrategy ρ)
    (π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α)
    {π' : PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ' : IsRobustTransfer (ownProfile ρ π) π') :
    IsRobustUnder (ownProfile ρ π) ρ fun _ ↦ π' := by
  sorry

end Incognita.Statements.P021
