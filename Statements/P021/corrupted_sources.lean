/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustConstant

/-! # P021, cor:count: the constant when some sources are corrupted

[INC-P021, Corollary (cor:count)]. Let `L ∈ [0, 1]^{K × M}`, `0 ≤ b_0 ≤ b_1 ≤ … ≤ b_M ≤ 1` and
`β_k(z) = b_{#{i : z_i > L_{k,i}}}` for `z ∈ [0, 1]^M`. Let `a` be a suboptimal arm of an instance
of `Θ`. Then, for every `c ∈ [0, ∞)^M`,
`D_a(c) = (1/𝒦_a) max_{0 ≤ q ≤ M} {1 - b_q - trim_q((c_i 𝒦_inf(ν'_{a,i}, (μ⋆ - L_{a,i})_+))_i)}`,
where `trim_q(y)` is the sum of the `M - q` smallest coordinates of `y`.

Form. The levels are a sequence `b : ℕ → ℝ`, of which only `b_0, …, b_M` are used, and the maximum
is over `q ∈ {0, …, M} = Finset.range (M + 1)`. `trim_q` is `trimmedSum q`. The divergences are
finite, and enter through `toReal`, as in `Incognita.Statements.P021.step_profile`.
-/

@[expose] public section

open ProbabilityTheory LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

namespace Incognita.Statements.P021

/-- [INC-P021, Corollary `cor:count`] **Corrupted sources**: when the profile is `b_q` if `q` of the
sources violate their bounds, the constant `D_a(c)` is the largest over `q` of the constants of a
learner that accepts a regret `T^{b_q}` and ignores the `q` most informative sources. -/
theorem corrupted_sources {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {L : α → Fin M → ℝ}
    (hL : ∀ k i, L k i ∈ Set.Icc (0 : ℝ) 1) {b : ℕ → ℝ} (hb0 : 0 ≤ b 0)
    (hb : MonotoneOn b (Set.Iic M)) (hb1 : b M ≤ 1) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : ∀ k, ∀ z ∈ Set.Icc (0 : Fin M → ℝ) 1,
      β k z = b (Finset.univ.filter fun i ↦ L k i < z i).card)
    {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ} (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M))
    {a : α} (ha : (ν a)[id] < bestMean ν) {c : Fin M → ℝ} (hc : 0 ≤ c) :
    robustConstant β ν ν' a c = (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ *
      (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one fun q ↦
        1 - b q - trimmedSum q fun i ↦
          c i * (dInf unitLaws (ν' (a, i)) (max (bestMean ν - L a i) 0)).toReal := by
  sorry

end Incognita.Statements.P021
