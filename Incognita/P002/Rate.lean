/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferRate
public import Incognita.TransferBandits.LawTransferReduction

/-! # P002: the exploration rate

Proof of [INC-P002, lem:delta] (`exploration_rate`): the sum is
`Incognita.TransferBandits.sum_exp_neg_explorationRate_le`; the count is
`card_explorationRate_le` (the rounds among `1, …, N`), and the set
`{t ≥ 1 : δ_t ≤ z}` is finite because `δ_t` is nondecreasing (`explorationRate_mono`): if it
contains `t`, it contains `1, …, t`, so `t ≤ e^z`.
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.P002

/-- [INC-P002, Lemma `lem:delta`] `∑_{t=1}^{T-1} e^{-δ_t} ≤ 1 + log log T` for `T ≥ 3`, and
`{t ≥ 1 : δ_t ≤ z}` is finite with at most `e^z` elements for `z ≥ 0` (the bound holds for every
real `z`). -/
theorem exploration_rate :
    (∀ T : ℕ, 3 ≤ T →
      ∑ t ∈ Finset.Ico 1 T, Real.exp (-explorationRate t) ≤ 1 + Real.log (Real.log T)) ∧
      ∀ z : ℝ, 0 ≤ z →
        {t : ℕ | 1 ≤ t ∧ explorationRate t ≤ z}.Finite ∧
          ({t : ℕ | 1 ≤ t ∧ explorationRate t ≤ z}.ncard : ℝ) ≤ Real.exp z := by
  refine ⟨fun T hT ↦ sum_exp_neg_explorationRate_le hT, fun z _ ↦ ?_⟩
  set N := ⌊Real.exp z⌋₊
  -- every round of the set is at most `e^z`
  have hle : ∀ t, 1 ≤ t → explorationRate t ≤ z → t ≤ N := by
    intro t ht1 htz
    have hfilter : (Finset.Icc 1 t).filter (fun u ↦ explorationRate u ≤ z) = Finset.Icc 1 t :=
      Finset.filter_true_of_mem fun u hu ↦
        (explorationRate_mono (Finset.mem_Icc.1 hu).2).trans htz
    have h := card_explorationRate_le z t
    rw [hfilter, Nat.card_Icc, Nat.add_sub_cancel] at h
    exact Nat.le_floor h
  have hset : {t : ℕ | 1 ≤ t ∧ explorationRate t ≤ z} =
      ↑((Finset.Icc 1 N).filter fun t ↦ explorationRate t ≤ z) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨⟨h.1, hle t h.1 h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [hset, Set.ncard_coe_finset]
  exact ⟨Finset.finite_toSet _, card_explorationRate_le z N⟩

end Incognita.P002
