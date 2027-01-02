/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustExponent

/-! # P021, thm:exponent (ii): the exponent of Robust-Transfer with large sources

[INC-P021, Theorem (thm:exponent), item (ii)]. In the setting of item (i), if some arm `k ≠ 1` has
`μ_k = μ_(2)` and `β_k(δ_k) < 1`, then Robust-Transfer with the profile `β` satisfies the hypothesis
of (i), and `lim_T log (1 ∨ R_T) / log T = Γ_+` under `(ν, ν')`.

Form: that of `Incognita.Statements.P021.exponent_lower`. The arm `1` of the paper is `k`, and its
arm `k` is `j`. The learner is any learner with the property `IsRobustTransfer β`, for every rule
for the ties.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped Topology

namespace Incognita.Statements.P021

/-- [INC-P021, Theorem `thm:exponent`(ii)] **The exact exponent**: with large sources,
Robust-Transfer satisfies the hypothesis of (i), and its regret is `T^{Γ_+ + o(1)}` with
`Γ = 1 - (1 - b) r`. -/
theorem exponent_exact {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {k : α}
    (hk : ∀ j, j ≠ k → (ν j)[id] < (ν k)[id]) {m : ℝ}
    (hm : IsGreatest ((fun j ↦ (ν j)[id]) '' {k}ᶜ) m) (hlow : 0 < ν k (Set.Ico 0 m)) {b : ℝ}
    (hb : b = β k fun i ↦ max (m - (ν' (k, i))[id]) 0)
    (hB : ∀ i, NoJumpAt (β k) i (max (m - (ν' (k, i))[id]) 0))
    {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ} (hρ : ∀ T, Measurable (ρ T)) {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop)
    (hsize : ∀ i T, ∀ᵐ ω ∂(sourceMeasure ν'), g T * Real.log T ≤ ρ T ω (k, i)) {j : α}
    (hjk : j ≠ k) (hj : (ν j)[id] = m) (hβj : β j (meanDrift ν ν' j) < 1)
    {π : PriorDataAlgorithm (Source (α × Fin M)) α} (hπ : IsRobustTransfer β π) :
    HasLargeSourceBound ν' ρ ν (fun _ ↦ π) k m b ∧
      Tendsto (fun T : ℕ ↦ Real.log (max 1 (sourceRegret ν' ρ ν (fun _ ↦ π) T)) / Real.log T) atTop
        (𝓝 (max 0 (1 - (1 - b) * (lowStartRatio (ν k) m).toReal))) := by
  sorry

end Incognita.Statements.P021
