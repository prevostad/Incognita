/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustExponent

/-! # P021, thm:logsize (i): the exponent of Robust-Transfer with logarithmic sources

[INC-P021, Theorem (thm:logsize), item (i)]. Let `(ν, ν') ∈ Θ` have the single best arm `1`, with
`ν_1([0, μ_(2))) > 0`, and let `β` be a profile. Assume that some arm `k ≠ 1` has `μ_k = μ_(2)` and
`β_k(δ_k) < 1`, and that `N'(T)` is a size rule for every `T`, with `N'_{1,i}(T) = ⌊c_i log T⌋` and
`c ∈ (0, ∞)^M`. Then the regret of Robust-Transfer satisfies
`lim_T log (1 ∨ R_T) / log T = Γ^log`.

Form: that of `Incognita.Statements.P021.exponent_exact` for the instance, the arms (`k` is the
paper's arm `1`, and `j` its arm `k`), the ratio `r` and the learner. `Γ^log` is `logExponent`, for
the profile `β k`, the level `m = μ_(2)` and the source laws of `k`. The sizes of the arm `k` are
given at every source point.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped Topology

namespace Incognita.Statements.P021

/-- [INC-P021, Theorem `thm:logsize`(i)] **The exact exponent, logarithmic sources**: with
`⌊c_i log T⌋` samples of the best arm from each source `i`, the regret of Robust-Transfer is
`T^{Γ^log + o(1)}`. -/
theorem log_sources_exponent {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M)
    {β : α → (Fin M → ℝ) → ℝ} (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ}
    {ν' : Kernel (α × Fin M) ℝ} (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {k : α}
    (hk : ∀ j, j ≠ k → (ν j)[id] < (ν k)[id]) {m : ℝ}
    (hm : IsGreatest ((fun j ↦ (ν j)[id]) '' {k}ᶜ) m) (hlow : 0 < ν k (Set.Ico 0 m)) {j : α}
    (hjk : j ≠ k) (hj : (ν j)[id] = m) (hβj : β j (meanDrift ν ν' j) < 1) {c : Fin M → ℝ}
    (hc : ∀ i, 0 < c i) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : IsSourceStrategy ρ) (hsize : ∀ T ω i, ρ T ω (k, i) = ⌊c i * Real.log T⌋₊)
    {π : PriorDataAlgorithm (Source (α × Fin M)) α} (hπ : IsRobustTransfer β π) :
    Tendsto (fun T : ℕ ↦ Real.log (max 1 (sourceRegret ν' ρ ν (fun _ ↦ π) T)) / Real.log T) atTop
      (𝓝 (logExponent (β k) m c (lowStartRatio (ν k) m).toReal fun i ↦ ν' (k, i))) := by
  sorry

end Incognita.Statements.P021
