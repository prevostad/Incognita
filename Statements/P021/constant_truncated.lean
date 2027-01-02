/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustProfile

/-! # P021, lem:constant (b): large sizes may be truncated

[INC-P021, Lemma (lem:constant), item (b)]. Let `(ν, ν') ∈ Θ`, `a` a suboptimal arm, `β` a profile,
and `J ⊂ [M]` a set of indices that satisfy condition (B) of ass:regular. For `c ∈ [0, ∞)^M` and
`B > 0`, let `c^B` be the vector with coordinates `min(c_i, B)` for `i ∈ J` and `c_i` for `i ∉ J`.
For every `ζ > 0` there is `B_0` such that, for every `B ≥ B_0` and every `c ∈ [0, ∞)^M`,
`D_a(c) ≤ D_a(c^B) ≤ D_a(c) + ζ`.

Form: that of `Incognita.Statements.P021.constant_lipschitz`. `B_0` is taken positive, since `c^B`
is defined for `B > 0`. Condition (B) for `i` is `NoJumpAt (β a) i δ̄_{a,i}`, with
`δ̄_{a,i} = (μ⋆ - μ'_{a,i})_+`. The set `J` need not contain every such index.
-/

@[expose] public section

open ProbabilityTheory Incognita.TransferBandits

namespace Incognita.Statements.P021

/-- [INC-P021, Lemma `lem:constant`(b)] For the sources where the profile has no jump, the sizes
beyond a large `B` change the constant by at most `ζ`, uniformly in `c`. -/
theorem constant_truncated {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {a : α} (ha : (ν a)[id] < bestMean ν)
    {J : Finset (Fin M)}
    (hJ : ∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B, B₀ ≤ B → ∀ c, 0 ≤ c →
      robustConstant β ν ν' a c ≤
        robustConstant β ν ν' a (fun i ↦ if i ∈ J then min (c i) B else c i) ∧
      robustConstant β ν ν' a (fun i ↦ if i ∈ J then min (c i) B else c i) ≤
        robustConstant β ν ν' a c + ζ := by
  sorry

end Incognita.Statements.P021
