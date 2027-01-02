/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustProfile

/-! # P021, lem:constant (c): the constant for large sources

[INC-P021, Lemma (lem:constant), item (c)]. In the setting of lem:constant, if every index satisfies
condition (B) of ass:regular (`J = [M]`), then `D_a(c) → (1 - β_a(δ̄_a))/𝒦_a` when
`min_i c_i → ∞`, where `δ̄_{a,i} = (μ⋆ - μ'_{a,i})_+`.

Form: that of `Incognita.Statements.P021.constant_truncated`. "When `min_i c_i → ∞`" is the filter
`atTop` of `Fin M → ℝ` for the order of the product: its sets are those that contain
`{c : c_i ≥ B for every i}` for some `B`. So `c ≥ 0` holds eventually.
-/

@[expose] public section

open ProbabilityTheory Filter LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped Topology

namespace Incognita.Statements.P021

/-- [INC-P021, Lemma `lem:constant`(c)] When all the sizes are large and the profile has no jump at
the drifts that the sources reveal, `D_a(c)` tends to `(1 - β_a(δ̄_a))/𝒦_a`. -/
theorem constant_large_sources {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M)
    {β : α → (Fin M → ℝ) → ℝ} (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ}
    {ν' : Kernel (α × Fin M) ℝ} (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {a : α}
    (ha : (ν a)[id] < bestMean ν)
    (hJ : ∀ i, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) :
    Tendsto (robustConstant β ν ν' a) atTop
      (𝓝 ((1 - β a (fun i ↦ max (bestMean ν - (ν' (a, i))[id]) 0)) /
        (dInf unitLaws (ν a) (bestMean ν)).toReal)) := by
  sorry

end Incognita.Statements.P021
