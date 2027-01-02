/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustExponent

/-! # P021, thm:exponent (i): the least exponent with large sources

[INC-P021, Theorem (thm:exponent), item (i)]. Let `(ν, ν') ∈ Θ` have the single best arm `1`, with
`ν_1([0, μ_(2))) > 0`, where `μ_(2)` is the second best mean. Let `β` be a profile,
`z_i = (μ_(2) - μ'_{1,i})_+` and `b = β_1(z)`. Assume that `β_1` satisfies condition (B) of
ass:regular at `z_i` for every `i`, and that `N'_{1,i}(T) ≥ g(T) log T` almost surely with
`g(T) → ∞`. Let `Γ = 1 - (1 - b) r`. Consider a learner such that, for every law `P` with
`m(P) < μ_(2)` and `KL(P, ν_1) < ∞` and every `ε > 0`, when `ν_1` is replaced by `P`,
`ℙ(N_1(T) ≤ ((1 - b)/𝒦_inf(P, μ_(2)) + ε) log T) → 1`. Then, under `(ν, ν')`,
`liminf_T log (1 ∨ R_T) / log T ≥ Γ_+`.

Form: that of `Incognita.Statements.P021.lower_bound` for the game. The arm `1` is `k`, and
`μ_(2)` is the number `m` given by `hm`. The hypothesis on the learner is `HasLargeSourceBound`, and
`r` is `lowStartRatio (ν k) m`, finite here. The sequence of the lower limit is in `[0, 1]`, so the
real `liminf` is the paper's. The source strategy is any sequence of measurable size maps. As in the
paper, (B) and the sizes are assumed in both items, though (i) does not need them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped Topology

namespace Incognita.Statements.P021

/-- [INC-P021, Theorem `thm:exponent`(i)] **The exponent, lower bound**: with large sources, a
learner that is as good as Robust-Transfer when the arm `k` is suboptimal has a regret exponent at
least `(1 - (1 - b) r)_+` when `k` is the best arm. -/
theorem exponent_lower {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {k : α}
    (hk : ∀ j, j ≠ k → (ν j)[id] < (ν k)[id]) {m : ℝ}
    (hm : IsGreatest ((fun j ↦ (ν j)[id]) '' {k}ᶜ) m) (hlow : 0 < ν k (Set.Ico 0 m)) {b : ℝ}
    (hb : b = β k fun i ↦ max (m - (ν' (k, i))[id]) 0)
    (hB : ∀ i, NoJumpAt (β k) i (max (m - (ν' (k, i))[id]) 0))
    {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ} (hρ : ∀ T, Measurable (ρ T)) {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop)
    (hsize : ∀ i T, ∀ᵐ ω ∂(sourceMeasure ν'), g T * Real.log T ≤ ρ T ω (k, i))
    {π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : HasLargeSourceBound ν' ρ ν π k m b) :
    max 0 (1 - (1 - b) * (lowStartRatio (ν k) m).toReal) ≤
      liminf (fun T : ℕ ↦ Real.log (max 1 (sourceRegret ν' ρ ν π T)) / Real.log T) atTop := by
  sorry

end Incognita.Statements.P021
