/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftLR

/-! # P002: the likelihood-ratio order

Proof of [INC-P002, lem:lr] (`lr_order`), from
`Incognita.TransferBandits.sum_mul_sub_nonneg_of_lr` (likelihood-ratio order gives
`∑_y g(y) (Q - P)(y) ≥ 0` for every nondecreasing `g`), applied to `g = -𝟙_{(-∞, s]}` and to
`g = id`.
-/

@[expose] public section

open Incognita.TransferBandits Finset

namespace Incognita.P002

/-- [INC-P002, Lemma `lem:lr`] If `P(y')Q(y) ≤ P(y)Q(y')` for all `y < y'`, then `F_Q ≤ F_P` and
`m(P) ≤ m(Q)`. `S ⊆ [0,1]` and `|S| ≥ 2` are not used. -/
theorem lr_order
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    {P Q : S → ℝ} (hP : P ∈ probVecs S) (hQ : Q ∈ probVecs S)
    (hPQ : ∀ y y' : S, (y : ℝ) < y' → P y' * Q y ≤ P y * Q y') :
    (∀ s : ℝ, ∑ z ∈ Finset.univ.filter (fun z : S ↦ (z : ℝ) ≤ s), Q z ≤
        ∑ z ∈ Finset.univ.filter (fun z : S ↦ (z : ℝ) ≤ s), P z) ∧
      vecMean P ≤ vecMean Q := by
  have hlr : ∀ y y' : S, (y' : ℝ) ≤ y → Q y' * P y ≤ Q y * P y' := fun y y' h ↦ by
    rcases h.lt_or_eq with h | h
    · linarith [hPQ y' y h]
    · rw [Subtype.ext h]
  refine ⟨fun s ↦ ?_, ?_⟩
  · have h := sum_mul_sub_nonneg_of_lr hQ hP hlr (g := fun y ↦ -if (y : ℝ) ≤ s then 1 else 0)
      fun y y' hy ↦ by
        split_ifs <;> norm_num
        linarith
    rw [sum_filter, sum_filter]
    have e : ∑ y : S, (-if (y : ℝ) ≤ s then (1 : ℝ) else 0) * (Q y - P y) =
        (∑ y : S, if (y : ℝ) ≤ s then P y else 0) - ∑ y : S, if (y : ℝ) ≤ s then Q y else 0 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    linarith
  · have h := sum_mul_sub_nonneg_of_lr hQ hP hlr (g := fun y ↦ (y : ℝ)) fun _ _ hy ↦ hy
    rw [← vecMean_sub] at h
    linarith

end Incognita.P002
