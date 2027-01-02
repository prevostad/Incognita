/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustConstant

/-! # P021, eq:trim: a logarithmic regret with at most `q` corrupted sources

[INC-P021, eq:trim, the case of Corollary (cor:count) stated before and after it]. Let
`L ∈ [0, 1]^{K × M}` and `0 ≤ q ≤ M`. The learner must have a logarithmic regret whenever at most
`q` sources violate the bound of the best arm: `b_0 = … = b_q = 0` and `b_{q+1} = … = b_M = 1`. Then
`D_a(c) = (1/𝒦_a) (1 - min_{I ⊂ [M], #I = M - q} ∑_{i ∈ I} c_i 𝒦_inf(ν'_{a,i}, (μ⋆ - L_{a,i})_+))_+`
for every suboptimal arm `a` of an instance of `Θ` and every `c ∈ [0, ∞)^M`.

Form: that of `Incognita.Statements.P021.corrupted_sources`. The profile is written as its two
values. The minimum over the sets `I` of `M - q` sources is the definition of `trimmedSum q`.
-/

@[expose] public section

open ProbabilityTheory LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

namespace Incognita.Statements.P021

/-- [INC-P021, Corollary `cor:count`, its case eq:trim] When the regret must be logarithmic as long
as at most `q` sources violate their bounds, the constant is that of a learner that trusts all its
sources except the `q` most informative ones. -/
theorem corrupted_sources_trim {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M)
    {L : α → Fin M → ℝ} (hL : ∀ k i, L k i ∈ Set.Icc (0 : ℝ) 1) {q : ℕ} (hq : q ≤ M)
    {β : α → (Fin M → ℝ) → ℝ}
    (hβ : ∀ k, ∀ z ∈ Set.Icc (0 : Fin M → ℝ) 1,
      β k z = if (Finset.univ.filter fun i ↦ L k i < z i).card ≤ q then 0 else 1)
    {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ} (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M))
    {a : α} (ha : (ν a)[id] < bestMean ν) {c : Fin M → ℝ} (hc : 0 ≤ c) :
    robustConstant β ν ν' a c = (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ *
      max (1 - trimmedSum q fun i ↦
        c i * (dInf unitLaws (ν' (a, i)) (max (bestMean ν - L a i) 0)).toReal) 0 := by
  sorry

end Incognita.Statements.P021
