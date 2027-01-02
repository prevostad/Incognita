/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustExponent

/-! # P021, thm:logsize (ii), second claim: the exponent of Robust-Transfer-T

[INC-P021, Theorem (thm:logsize), item (ii)]. In the setting of item (i), the regret of
Robust-Transfer-T satisfies `lim_T log (1 ∨ R_T) / log T = max (0, Γ_1)`.

Form: that of `Incognita.Statements.P021.log_sources_exponent`. The learner is any sequence with the
property `IsRobustTransferT β`, for every rule for the ties, and `Γ_1` is `logExponentAt` at
`u = 1`. The first claim of the item, on the conclusions of thm:main, is
`Incognita.Statements.P021.horizon_conclusions`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped Topology

namespace Incognita.Statements.P021

/-- [INC-P021, Theorem `thm:logsize`(ii), the exponent] **The exact exponent when the horizon is
known**: with `⌊c_i log T⌋` samples of the best arm from each source `i`, the regret of
Robust-Transfer-T is `T^{max(0, Γ_1) + o(1)}`. -/
theorem horizon_exponent {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {k : α}
    (hk : ∀ j, j ≠ k → (ν j)[id] < (ν k)[id]) {m : ℝ}
    (hm : IsGreatest ((fun j ↦ (ν j)[id]) '' {k}ᶜ) m) (hlow : 0 < ν k (Set.Ico 0 m)) {j : α}
    (hjk : j ≠ k) (hj : (ν j)[id] = m) (hβj : β j (meanDrift ν ν' j) < 1) {c : Fin M → ℝ}
    (hc : ∀ i, 0 < c i) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : IsSourceStrategy ρ) (hsize : ∀ T ω i, ρ T ω (k, i) = ⌊c i * Real.log T⌋₊)
    {π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α} (hπ : IsRobustTransferT β π) :
    Tendsto (fun T : ℕ ↦ Real.log (max 1 (sourceRegret ν' ρ ν π T)) / Real.log T) atTop
      (𝓝 (max 0
        (logExponentAt (β k) m c (lowStartRatio (ν k) m).toReal (fun i ↦ ν' (k, i)) 1))) := by
  sorry

end Incognita.Statements.P021
