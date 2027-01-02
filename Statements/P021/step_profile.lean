/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustProfile

/-! # P021, cor:levels: the constant of a step profile

[INC-P021, Corollary (cor:levels)]. Let `M = 1`, `0 ≤ L_0 < L_1 < … < L_J = 1` and
`0 ≤ b_0 ≤ b_1 ≤ … ≤ b_J ≤ 1`. Let `a` be a suboptimal arm of an instance of `Θ`, and let
`β_a(z) = b_0` for `z ∈ [0, L_0]` and `β_a(z) = b_l` for `z ∈ (L_{l-1}, L_l]`, `1 ≤ l ≤ J`. Then,
for every `c ≥ 0`,
`D_a(c) = (1/𝒦_a) max_{0 ≤ l ≤ J} {1 - b_l - c 𝒦_inf(ν'_a, (μ⋆ - L_l)_+)}`.

Form. The one source is the element `0` of `Fin 1`, and `c` is the constant vector `fun _ ↦ c`. The
levels are indexed by `Fin (J + 1)`; `l : Fin J` gives the step `(L_l, L_{l+1}]`, the paper's
`(L_{l-1}, L_l]`. Only `β_a` enters the constant, so nothing is asked of the other functions of `β`.
`𝒦_a` and the `𝒦_inf(ν'_a, ·)` are finite, and enter through `toReal`
(`Incognita.TransferBandits.toReal_dInf_bestMean_pos`).
-/

@[expose] public section

open ProbabilityTheory LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

namespace Incognita.Statements.P021

/-- [INC-P021, Corollary `cor:levels`] **Step profile**: with one source and a profile equal to
`b_l` on the step `l`, the constant `D_a(c)` is the largest of the constants of the levels. -/
theorem step_profile {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {J : ℕ} {L b : Fin (J + 1) → ℝ} (hL0 : 0 ≤ L 0) (hL : StrictMono L)
    (hL1 : L (Fin.last J) = 1) (hb0 : 0 ≤ b 0) (hb : Monotone b) (hb1 : b (Fin.last J) ≤ 1)
    {ν : Kernel α ℝ} {ν' : Kernel (α × Fin 1) ℝ} (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin 1))
    {a : α} (ha : (ν a)[id] < bestMean ν) {β : α → (Fin 1 → ℝ) → ℝ}
    (hβ0 : ∀ z ∈ Set.Icc (0 : Fin 1 → ℝ) 1, z 0 ≤ L 0 → β a z = b 0)
    (hβ : ∀ z ∈ Set.Icc (0 : Fin 1 → ℝ) 1, ∀ l : Fin J, L l.castSucc < z 0 → z 0 ≤ L l.succ →
      β a z = b l.succ) {c : ℝ} (hc : 0 ≤ c) :
    robustConstant β ν ν' a (fun _ ↦ c) = (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ *
      Finset.univ.sup' Finset.univ_nonempty fun l ↦
        1 - b l - c * (dInf unitLaws (ν' (a, 0)) (max (bestMean ν - L l) 0)).toReal := by
  sorry

end Incognita.Statements.P021
