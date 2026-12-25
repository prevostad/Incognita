/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.InformedFit
public import Incognita.P014.MainUpper
public import Incognita.P014.PriceLower

/-! # P014, `cor:three`(iii): with three known ends the factor is one

* `TwoAhead.next_eq_of_t_eq`: what `TwoAhead` reads of its grid, its levels and its nets at a round
  [INC-P014, proof of Lemma `lem:member`, first sentence].
* `infoModel_ta3`: `TA₃ ∈ 𝓜_3`, a part of [INC-P014, Lemma `lem:member`].
* `three_ends_sufficient`: the frozen statement of [INC-P014, Corollary `cor:three`(iii)]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P014

/-- [INC-P014, proof of Lemma `lem:member`] At a round `n` of batch `ℓ + 1`, `TwoAhead` uses of its
inputs the numbers `t_1`, `t_ℓ`, `U_ℓ`, `h_ℓ`, `U_{ℓ+1}` and `lev_{n+1}` only. -/
lemma TwoAhead.next_eq_of_t_eq {K : ℕ} {α : Type*} [DecidableEq α] [Nonempty α] (e : Fin K ≃ α)
    {g g' : Grid K} {lev lev' : ℕ → ℝ} {U U' : ℕ → ℕ} {ℓ n : ℕ} (hb : g.batchOf n = ℓ + 1)
    (hb' : g'.batchOf n = ℓ + 1) (h1 : g.t 1 = g'.t 1) (ht : g.t ℓ = g'.t ℓ) (hU : U ℓ = U' ℓ)
    (hl : lev (g.t ℓ) = lev' (g'.t ℓ)) (hU' : U (ℓ + 1) = U' (ℓ + 1))
    (hn : lev (n + 1) = lev' (n + 1)) :
    TwoAhead.next e g lev U n = TwoAhead.next e g' lev' U' n := by
  funext h
  have hL : TwoAhead.leader e g U ℓ h = TwoAhead.leader e g' U' ℓ h := by
    rw [TwoAhead.leader, TwoAhead.leader, ht, hU]
  have hκ : TwoAhead.kinfHat e g U ℓ h = TwoAhead.kinfHat e g' U' ℓ h := by
    funext c
    rw [TwoAhead.kinfHat, TwoAhead.kinfHat, hL, ht]
  have hR : TwoAhead.IsRejected e g lev U ℓ h = TwoAhead.IsRejected e g' lev' U' ℓ h := by
    funext c
    rw [TwoAhead.IsRejected, TwoAhead.IsRejected, hL, hκ, hl, ht]
  have hB : TwoAhead.IsBelowTarget e g lev U ℓ h = TwoAhead.IsBelowTarget e g' lev' U' ℓ h := by
    funext c
    unfold TwoAhead.IsBelowTarget TwoAhead.target TwoAhead.margin
    rw [hL, hκ, hR, hl, hU', hn]
  unfold TwoAhead.next
  rw [hb, hb', Nat.add_sub_cancel, h1, hL, hB]

/-- `TA₃ ∈ 𝓜_3` [INC-P014, Lemma `lem:member`]: in batch `ℓ + 1`, the levels and the nets read by
`TwoAhead` are functions of `t_1, …, t_{ℓ+3}`. -/
lemma infoModel_ta3 {K : ℕ} {α : Type*} [DecidableEq α] [Nonempty α] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (e : Fin K ≃ α) : InfoModel (3 : ℕ∞) (ta3 e) := by
  refine ⟨fun g ↦ isBatched_twoAhead e g _ _, fun g g' ℓ n hb hb' h ↦ ?_⟩
  have ht (j : ℕ) (hj : j ≤ ℓ + 3) : g.t j = g'.t j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact h j hj0 (by exact_mod_cast hj)
  have hl (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ ℓ + 1) :
      g.levelThree (g.t j) = g'.levelThree (g'.t j) := by
    rw [g.levelThree_t hj1, g'.levelThree_t hj1, ht (j + 2) (by omega)]
  have hU (j : ℕ) (hj : j ≤ ℓ + 1) :
      g.informedNet g.levelThree j = g'.informedNet g'.levelThree j := by
    unfold Grid.informedNet
    split_ifs with h1
    · rfl
    · rw [hl (j - 1) (by omega) (by omega), ht j (by omega), ht (j - 1) (by omega)]
  have hn : g.levelThree (n + 1) = g'.levelThree (n + 1) := by
    rw [Grid.levelThree, Grid.levelThree, Nat.add_sub_cancel, hb, hb', ht (ℓ + 1 + 2) (by omega)]
  have hnext : TwoAhead.next e g g.levelThree (g.informedNet g.levelThree) n =
      TwoAhead.next e g' g'.levelThree (g'.informedNet g'.levelThree) n := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · -- in the first batch the arms are pulled in turn
      funext h
      rw [TwoAhead.next_of_lt e g _ _ (g.batchOf_eq_iff.mp hb).2,
        TwoAhead.next_of_lt e g' _ _ (g'.batchOf_eq_iff.mp hb').2]
    · exact TwoAhead.next_eq_of_t_eq e hb hb' (ht 1 (by omega)) (ht ℓ (by omega)) (hU ℓ (by omega))
        (hl ℓ hℓ (by omega)) (hU (ℓ + 1) le_rfl) hn
  ext x : 1
  rw [ta3, ta3, twoAhead_policy, twoAhead_policy, hnext]

/-- **With three known ends the factor is one** [INC-P014, Corollary `cor:three`(iii)]: `main_upper`
on each grid of `𝒢_X`, and `price_lower` for the lower bound. -/
theorem three_ends_sufficient {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) :
    InfoModel (3 : ℕ∞) (ta3 e) ∧
      (∀ X : ℝ, 1 ≤ X → ∀ g ∈ gridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (ta3 e g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        ∀ X : ℝ, 1 ≤ X → priceFactor (ta3 e) ν a X = 1 := by
  have hmain {X : ℝ} {g : Grid (Fintype.card α)} (hg : g ∈ gridClass (Fintype.card α) X) :=
    main_upper hK e g ⟨X + 1, eventually_ratio_le_of_mem_gridClass hg (lt_add_one X)⟩ hg.2
  refine ⟨infoModel_ta3 e, fun X _ g hg ↦ (hmain hg).1, fun ν _ hν a ha X hX ↦
    le_antisymm (iSup₂_le fun g hg ↦ ?_) ?_⟩
  · have h := ENNReal.tendsto_ofReal (((hmain hg).2 ν hν a ha).const_mul
      (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
    rw [mul_one_div_cancel (P000.toReal_dInf_pos hν ha).ne', ENNReal.ofReal_one] at h
    simp only [← mul_div_assoc] at h
    exact h.limsup_eq.le
  · simpa using price_lower hK hX 3 (ta3 e) (infoModel_ta3 e) (fun g hg ↦ (hmain hg).1) ν hν ha

end Incognita.P014
