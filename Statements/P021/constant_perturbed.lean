/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustConstant

/-! # P021, lem:constant (d): the constant is stable under small perturbations

[INC-P021, Lemma (lem:constant), item (d)]. In the setting of lem:constant, with a set `J ⊂ [M]` of
indices that satisfy condition (B) of ass:regular: for all `ζ, B > 0` there are `ε_0, η_0 > 0` such
that, for all `ε ∈ (0, ε_0]`, `η ∈ (0, η_0]` and `c ∈ [0, ∞)^M` with `c_i ≤ B` for `i ∉ J`,
`Φ_{ε,η}(c) ≤ 𝒦_a D_a(c) + ζ`.

Form: that of `Incognita.Statements.P021.constant_truncated`. `Φ_{ε,η}` is
`perturbedRobustConstant`. It is defined in the paper for `ε ∈ (0, μ⋆/2)`, so `ε_0` is taken below
`μ⋆/2`, which is positive since `a` is suboptimal.
-/

@[expose] public section

open ProbabilityTheory LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

namespace Incognita.Statements.P021

/-- [INC-P021, Lemma `lem:constant`(d)] For small `ε` and `η`, the perturbed constant `Φ_{ε,η}(c)`
exceeds `𝒦_a D_a(c)` by at most `ζ`, uniformly in the `c` whose coordinates are bounded for the
sources where the profile may jump. -/
theorem constant_perturbed {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {a : α} (ha : (ν a)[id] < bestMean ν)
    {J : Finset (Fin M)}
    (hJ : ∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) {ζ B : ℝ} (hζ : 0 < ζ)
    (hB : 0 < B) :
    ∃ ε₀ η₀ : ℝ, 0 < ε₀ ∧ ε₀ < bestMean ν / 2 ∧ 0 < η₀ ∧
      ∀ ε ∈ Set.Ioc 0 ε₀, ∀ η ∈ Set.Ioc 0 η₀, ∀ c, 0 ≤ c → (∀ i ∉ J, c i ≤ B) →
        perturbedRobustConstant β ν ν' a ε η c ≤
          (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c + ζ := by
  sorry

end Incognita.Statements.P021
