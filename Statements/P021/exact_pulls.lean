/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustTransfer

/-! # P021, thm:main, last sentence: the exact number of pulls of Robust-Transfer

[INC-P021, Theorem (thm:main), last sentence]. "Hence, if `N'(T)` is a size rule for every `T`, the
difference `N_a(T)/log T - D_a(N'_a(T)/log T)` tends to `0` in probability in (ii), and in `L¹` in
(iii)."

Form: that of `Incognita.Statements.P021.upper_bound`, with size rules. The law of the game changes
with `T`, so the convergence in probability is written out: for every `ε > 0`, the probability that
the absolute value of the difference exceeds `ε` tends to `0`. The `L¹` norm is a lower integral.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P021

/-- [INC-P021, Theorem `thm:main`, last sentence ("Hence…")] For size rules, `N_a(T)/log T` of
Robust-Transfer is `D_a(N'_a(T)/log T) + o(1)`: in probability if `β_j(δ_j) < 1` for a best arm `j`,
and in `L¹` if `β_j(δ_j) = 0`. -/
theorem exact_pulls {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : IsSourceStrategy ρ) {π : PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : IsRobustTransfer β π) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {j : α} (hj : (ν j)[id] = bestMean ν)
    {a : α} (ha : (ν a)[id] < bestMean ν) (hreg : IsTightOrNoJump β ν ν' ρ a) :
    (β j (meanDrift ν ν' j) < 1 → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν (fun _ ↦ π) T
        {x | ε < |onlineCount a x.2 / Real.log T -
          robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T)|})
        atTop (𝓝 0)) ∧
    (β j (meanDrift ν ν' j) = 0 →
      Tendsto (fun T : ℕ ↦ ∫⁻ x, ENNReal.ofReal |onlineCount a x.2 / Real.log T -
        robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T)|
          ∂(sourceGame ν' ρ ν (fun _ ↦ π) T)) atTop (𝓝 0)) := by
  sorry

end Incognita.Statements.P021
