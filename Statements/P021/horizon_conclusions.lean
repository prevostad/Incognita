/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustTransfer

/-! # P021, thm:logsize (ii), first claim: Robust-Transfer-T has the constants of thm:main

[INC-P021, Theorem (thm:logsize), item (ii)]. "Robust-Transfer-T satisfies all the conclusions of
Theorem (thm:main) (ii) and (iii), and of its last sentence."

Form: those of `Incognita.Statements.P021.transfer_robust`, `upper_bound`, `upper_bound_mean` and
`exact_pulls`, with Robust-Transfer-T (`IsRobustTransferT β π`, for every rule for the ties) in
place of Robust-Transfer. The conclusions are those of thm:main, so the claim is stated in the
setting of thm:main: for every source strategy, every instance of `Θ` and every suboptimal arm that
satisfies ass:regular. It contains the instances and the sizes of thm:logsize, and the paper proves
it in this generality. The size rules are assumed for the last sentence only, as in thm:main.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P021

/-- [INC-P021, Theorem `thm:logsize`(ii), first claim] **Robust-Transfer-T has the exact
constants**, the conclusions of thm:main: it is robust for its profile; if `β_j(δ_j) < 1` for a best
arm `j`, it pulls a suboptimal arm `a` at most `(D_a(N'_a(T)/log T) + ε) log T` times with
probability tending to `1`, and in mean if `β_j(δ_j) = 0`; for size rules,
`N_a(T)/log T - D_a(N'_a(T)/log T)` tends to `0` in the same senses. -/
theorem horizon_conclusions {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M)
    {β : α → (Fin M → ℝ) → ℝ} (hβ : IsRobustnessProfile β)
    {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ} (hρ : ∀ T, Measurable (ρ T))
    {π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α} (hπ : IsRobustTransferT β π) :
    IsRobustUnder β ρ π ∧
    ∀ (ν : Kernel α ℝ) (ν' : Kernel (α × Fin M) ℝ), (ν, ν') ∈ unitSourceInstances α (Fin M) →
      ∀ j, (ν j)[id] = bestMean ν → β j (meanDrift ν ν' j) < 1 →
      ∀ a, (ν a)[id] < bestMean ν → IsTightOrNoJump β ν ν' ρ a →
        (∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
          {x | (robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T) + ε) *
            Real.log T < (onlineCount a x.2 : ℝ)}) atTop (𝓝 0)) ∧
        (β j (meanDrift ν ν' j) = 0 →
          Tendsto (fun T : ℕ ↦ ∫⁻ x, ENNReal.ofReal (onlineCount a x.2 / Real.log T -
            robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T))
              ∂(sourceGame ν' ρ ν π T)) atTop (𝓝 0)) ∧
        (IsSourceStrategy ρ →
          (∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
            {x | ε < |onlineCount a x.2 / Real.log T -
              robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T)|})
            atTop (𝓝 0)) ∧
          (β j (meanDrift ν ν' j) = 0 →
            Tendsto (fun T : ℕ ↦ ∫⁻ x, ENNReal.ofReal |onlineCount a x.2 / Real.log T -
              robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T)|
                ∂(sourceGame ν' ρ ν π T)) atTop (𝓝 0))) := by
  sorry

end Incognita.Statements.P021
