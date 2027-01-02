/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustRuns

/-! # P021, cor:complete (ii): the pulls of Robust-Transfer against those of any learner

[INC-P021, Corollary (cor:complete), item (ii)]. In the setting of item (i), for every
`(ν, ν') ∈ Θ` with a best arm `j` such that `β^π_j(δ_j) < 1`, every suboptimal arm `a` satisfying
ass:regular for `β^π` and every `ε > 0`, the numbers of pulls `N^RT_a(T)` of Robust-Transfer and
`N^π_a(T)` of `π`, run on the same stacks and source data, satisfy
`ℙ(N^RT_a(T) > N^π_a(T) + ε log T) → 0`.

Form: that of `Incognita.Statements.P021.complete_class`. The two learners are run together: `Q T`
is a law of the triples (source data, history of `π`, history of Robust-Transfer) at the horizon
`T`, whose pairs (source data, history) have the laws of the two games. The statement is for every
such `Q`, that is, for every way to run the two learners on the same source data. The run on the
same target stacks of the paper is one of them, whatever the joint law of the two randomisations,
which the paper does not fix.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped Topology

namespace Incognita.Statements.P021

/-- [INC-P021, Corollary `cor:complete`(ii)] **Complete class, the pulls**: with the own profile of
a learner `π`, and on the same source data, Robust-Transfer pulls a suboptimal arm at most
`ε log T` times more than `π`, with probability tending to `1`. -/
theorem complete_class_pulls {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M)
    {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ} (hρ : IsSourceStrategy ρ)
    {π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α}
    {π' : PriorDataAlgorithm (Source (α × Fin M)) α} (hπ' : IsRobustTransfer (ownProfile ρ π) π')
    {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ} (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M))
    {j : α} (hj : (ν j)[id] = bestMean ν) (hβj : ownProfile ρ π j (meanDrift ν ν' j) < 1) {a : α}
    (ha : (ν a)[id] < bestMean ν) (hreg : IsTightOrNoJump (ownProfile ρ π) ν ν' ρ a)
    {Q : (T : ℕ) → Measure (Source (α × Fin M) × (Fin T → α × ℝ) × (Fin T → α × ℝ))}
    (hQ : ∀ T, (Q T).map (fun x ↦ (x.1, x.2.1)) = sourceGame ν' ρ ν π T)
    (hQ' : ∀ T, (Q T).map (fun x ↦ (x.1, x.2.2)) = sourceGame ν' ρ ν (fun _ ↦ π') T) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ Q T
      {x | (onlineCount a x.2.1 : ℝ) + ε * Real.log T < onlineCount a x.2.2}) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P021
