/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P016, lem:convex: the constant is convex in the source ratio

[INC-P016, Lemma (lem:convex)]. If `μ_a < μ⋆`, the function `D_a` is convex on `[0, ∞)`.

Form: the setting is that of def:constant: `K ≥ 2` arms, one of the four distances, `L_k > 0` and
any pair of instances with laws on `[0, 1]`, with one source stack per arm (no drift condition is
asked). `D_a` is `unitArmConstant 𝓕 L ν ν' a`, a real number; it is `0` for `μ⋆ = 1`, as in the
paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

namespace Incognita.Statements.P016

/-- [INC-P016, Lemma `lem:convex`] For a suboptimal arm `a`, the constant `c ↦ D_a(c)` is convex on
`[0, ∞)`. -/
theorem constant_convex {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α)
    {a : α} (ha : (ν a)[id] < bestMean ν) :
    ConvexOn ℝ (Set.Ici 0) (unitArmConstant 𝓕 L ν ν' a) := by
  sorry

end Incognita.Statements.P016
