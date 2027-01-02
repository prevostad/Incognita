/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustProfile

/-! # P021, thm:main (i): the lower bound

[INC-P021, Theorem (thm:main), item (i)]. Let `K ≥ 2`, `M ≥ 1`, let `β` be a profile, and let
`N'(T)` be a size rule for every `T`. For every learner in `𝒞(β, N')`, every `(ν, ν') ∈ Θ`, every
suboptimal arm `a` satisfying ass:regular and every `ε > 0`,
`ℙ(N_a(T) < (D_a(N'_a(T)/log T) - ε) log T) → 0`.

Form, common to the statements of P021 on this game. The arms are a finite type `α`, the sources are
`Fin M`, and the source stacks are indexed by `α × Fin M`. The source strategy `ρ` and the learner
`π` may depend on the horizon. The probability is under the law `sourceGame ν' ρ ν π T` of the pairs
`x` (source data, online history), where `N'_{a,i}(T)` is `sourceCount (a, i) x.1` and `N_a(T)` is
`onlineCount a x.2`. The randomisation `ξ` of the learner is in its kernels, and `U'` is a sequence
of independent uniform variables, in the paper a variable in any measurable space: nothing is lost,
since the sizes use `U'` only through countably many events ([INC-P016], blueprint, decision 4).
`𝒦_inf` is an infimum over the laws of mean `> μ`, equal to the paper's for the levels `μ < 1`, the
only ones here. The values at `T ≤ 1`, where `log T = 0`, do not matter for the limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped Topology

namespace Incognita.Statements.P021

/-- [INC-P021, Theorem `thm:main`(i)] **Lower bound**: with probability tending to `1`, a learner
that is robust for the profile `β` pulls a suboptimal arm `a` at least
`(D_a(N'_a(T)/log T) - ε) log T` times. -/
theorem lower_bound {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : IsSourceStrategy ρ) {π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : IsRobustUnder β ρ π) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hreg : IsTightOrNoJump β ν ν' ρ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
      {x | (onlineCount a x.2 : ℝ) <
        (robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T) - ε) *
          Real.log T}) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P021
