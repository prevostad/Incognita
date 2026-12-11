/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P010.FixedSizes

/-! # P010, proof of `thm:main`(c): the online game after a block of zeros

[INC-P010, proof of Theorem `thm:main`(c), "The online game on `G`"], for one source data and one
history. Let the source data `s` hold at least `b_T` values of the arm `a₁`, the last `b_T` of them
zeros, and only the value `1 - 2w` for the arm `a₂`; let the online rewards be `1 - 2w` on `a₂` and
`0` on the arms other than `a₁` and `a₂`. Then at every round `t ∈ [K, T)` the cap of `a₁` is
`L_{a₁} + w < 1 - 2w` while the index of `a₂` exceeds `1 - 2w`, so `BC-UCB` pulls `a₁` only once,
and it pulls another arm `k` at a round `t ≥ K` only if `√(2 log t / N_k(t)) > 1 - 2w ≥ 1/2`, that
is `N_k(t) < 8 log T`; so `N_{a₂}(T) ≥ T - 1 - (K - 2)(1 + 8 log T)`.

## Main statements

* `empMean'_pairsHist_eq`: the empirical mean of an arm whose rewards all equal `v` is `v`.
* `onlineCount_le_ceil_of_bcucbArm`: an arm pulled at the rounds `t ≥ K` only while its count is
  below `x` is pulled at most `⌈x⌉` times.
* `le_onlineCount_of_zeroBlock`: the bound on `N_{a₂}(T)` for one source data and one history.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning Incognita.TransferBandits

namespace Incognita.P010

variable {α : Type*} [DecidableEq α]

/-- The empirical mean of an arm `k` already pulled, all of whose rewards equal `v`, is `v`. -/
lemma empMean'_pairsHist_eq {n : ℕ} {x : Fin n → α × ℝ} {k : α} {v : ℝ}
    (hv : ∀ i, (x i).1 = k → (x i).2 = v) (hN : onlineCount k x ≠ 0) :
    empMean' n (pairsHist x) k = v := by
  have hc : (pullCount' n (pairsHist x) k : ℝ) = onlineCount k x := by
    simp only [pullCount', onlineCount, pairsHist]
    congr
  have hs : sumRewards' n (pairsHist x) k = onlineCount k x * v := by
    have : sumRewards' n (pairsHist x) k = ∑ i, if (x i).1 = k then v else 0 := by
      unfold sumRewards'
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if (x i).1 = k then (x i).2 else 0) = _
      split_ifs with h
      exacts [hv i h, rfl]
    rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, onlineCount]
    congr
  rw [empMean', hs, hc]
  field_simp

/-- The UCB1 index of an arm `k` already pulled, all of whose rewards equal `v`, is
`v + √(2 log n / N_k(n))`. -/
lemma ucbIndex_pairsHist_eq {n : ℕ} {x : Fin n → α × ℝ} {k : α} {v : ℝ}
    (hv : ∀ i, (x i).1 = k → (x i).2 = v) (hN : onlineCount k x ≠ 0) :
    BatchedBandits.ucbIndex (pairsHist x) k = v + √(2 * Real.log n / onlineCount k x) := by
  have hc : (pullCount' n (pairsHist x) k : ℝ) = onlineCount k x := by
    simp only [pullCount', onlineCount, pairsHist]
    congr
  have h1 : (1 : ℝ) ≤ onlineCount k x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  rw [BatchedBandits.ucbIndex, empMean'_pairsHist_eq hv hN, hc, max_eq_left h1]

omit [DecidableEq α] in
/-- Let a history `h` pull `c_{i+1} = e i` at each round `i < K`, and an arm `k` at a round `i ≥ K`
only while `N_k(i) < x`. Then `k` is pulled at most `⌈x⌉` times, if `x > 0`: the counts `N_k(i)` of
the rounds that pull `k` are distinct (`eq_of_onlineCount_take_eq`), that of a round `i < K` is `0`,
and the others are below `x`. -/
lemma onlineCount_le_ceil_of_bcucbArm [Fintype α] {T : ℕ} (e : Fin (Fintype.card α) ≃ α)
    (h : Fin T → α × ℝ) (k : α) {x : ℝ} (hx : 0 < x)
    (hlow : ∀ (i : Fin T) (hi : (i : ℕ) < Fintype.card α), (h i).1 = e ⟨i, hi⟩)
    (hhigh : ∀ i : Fin T, Fintype.card α ≤ (i : ℕ) → (h i).1 = k →
      (onlineCount k (Fin.take i i.isLt.le h) : ℝ) < x) :
    (onlineCount k h : ℝ) ≤ ⌈x⌉₊ := by
  classical
  have hlow' : ∀ i : Fin T, (h i).1 = k → (i : ℕ) < Fintype.card α →
      onlineCount k (Fin.take i i.isLt.le h) = 0 := by
    intro i hik hiK
    rw [onlineCount_take, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j - ⟨hji, hjk⟩
    have hjK : (j : ℕ) < Fintype.card α := hji.trans hiK
    have : e ⟨j, hjK⟩ = e ⟨i, hiK⟩ := by rw [← hlow i hiK, ← hlow j hjK, hik, hjk]
    have := congrArg Fin.val (e.injective this)
    simp only at this
    omega
  have hmaps : ∀ i ∈ (Finset.univ.filter fun i : Fin T ↦ (h i).1 = k),
      onlineCount k (Fin.take i i.isLt.le h) ∈ Finset.range ⌈x⌉₊ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_range]
    by_cases hiK : (i : ℕ) < Fintype.card α
    · rw [hlow' i hi hiK]
      exact Nat.ceil_pos.mpr hx
    · exact Nat.lt_ceil.mpr (hhigh i (not_lt.mp hiK) hi)
  have hinj : Set.InjOn (fun i : Fin T ↦ onlineCount k (Fin.take i i.isLt.le h))
      (Finset.univ.filter fun i : Fin T ↦ (h i).1 = k) := by
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    exact eq_of_onlineCount_take_eq hi hj hij
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_range] at this
  have h2 : onlineCount k h = #{i | (h i).1 = k} := by
    unfold onlineCount
    congr
  rw [h2]
  exact_mod_cast this

/-- [INC-P010, proof of Theorem `thm:main`(c), "The online game on `G`"] Let the source data `s`
hold at least `b_T` values of `a₁`, the last `b_T` of them zeros, and only the value `1 - 2w` for
`a₂`. Let `h` be a history of `T ≥ 2` rounds of `BC-UCB` at `s` whose rewards are `1 - 2w` on `a₂`
and `0` on the arms other than `a₁` and `a₂`. Then `N_{a₂}(T) ≥ T - 1 - (K - 2)(1 + 8 log T)`. -/
lemma le_onlineCount_of_zeroBlock [Fintype α] [Nonempty α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ} (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) {a₁ a₂ : α}
    (h₁₂ : a₁ ≠ a₂) (s : Source α) {T : ℕ} (hT : 2 ≤ T) (hs₁ : bcucbBlock L T ≤ s.1 a₁)
    (hs₁' : ∀ j, s.1 a₁ - bcucbBlock L T ≤ j → j < s.1 a₁ → s.2 a₁ j = 0)
    (hs₂ : ∀ j < s.1 a₂, s.2 a₂ j = 1 - 2 * bcucbMargin L) (h : Fin T → α × ℝ)
    (hf : ∀ i : Fin T, (h i).1 = bcucbArm e L i (s, Fin.take i i.isLt.le h))
    (hr₂ : ∀ i, (h i).1 = a₂ → (h i).2 = 1 - 2 * bcucbMargin L)
    (hr₀ : ∀ i, (h i).1 ≠ a₁ → (h i).1 ≠ a₂ → (h i).2 = 0) :
    (T : ℝ) - 1 - ((Fintype.card α : ℝ) - 2) * (1 + 8 * Real.log T) ≤ onlineCount a₂ h := by
  set w := bcucbMargin L with hw
  have hw0 : 0 < w := bcucbMargin_pos hL
  have hsup : (⨆ k, L k) = 1 - 4 * w := by rw [hw, bcucbMargin]; ring
  have hLle : ∀ k, L k ≤ 1 - 4 * w := fun k ↦ hsup ▸ le_ciSup (Finite.bddAbove_range L) k
  have hw4 : w < 1 / 4 := by
    have := (hL a₁).1
    have := hLle a₁
    linarith
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  -- the first `K` rounds pull `c_1, …, c_K`
  have hlow : ∀ (i : Fin T) (hi : (i : ℕ) < Fintype.card α), (h i).1 = e ⟨i, hi⟩ := by
    intro i hi
    simp only [hf i, bcucbArm, hi, ↓reduceDIte]
  -- a round `i ≥ K` does not pull `a₁`, and pulls another arm than `a₂` only if its count is
  -- below `8 log T`
  have key : ∀ i : Fin T, Fintype.card α ≤ (i : ℕ) → (h i).1 ≠ a₁ ∧
      ((h i).1 ≠ a₂ → (onlineCount (h i).1 (Fin.take i i.isLt.le h) : ℝ) < 8 * Real.log T) := by
    intro i hiK
    set x := Fin.take i i.isLt.le h with hx
    have hxi : ∀ j : Fin i, x j = h (Fin.castLE i.isLt.le j) := fun j ↦ Fin.take_apply _ _ _ j
    have hN : ∀ k, onlineCount k x ≠ 0 := by
      intro k
      rw [hx, onlineCount_take, ← Nat.pos_iff_ne_zero, Finset.card_pos]
      have hk : ((e.symm k : ℕ)) < T := (e.symm k).isLt.trans_le (hiK.trans i.isLt.le)
      refine ⟨⟨e.symm k, hk⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(e.symm k).isLt.trans_le hiK, ?_⟩
      rw [hlow ⟨e.symm k, hk⟩ (e.symm k).isLt]
      simp
    have hi2 : (2 : ℝ) ≤ (i : ℕ) := by exact_mod_cast hK.trans hiK
    have hlog : 0 < Real.log (i : ℕ) := Real.log_pos (by linarith)
    have hlogle : Real.log (i : ℕ) ≤ Real.log T :=
      Real.log_le_log (by linarith) (by exact_mod_cast i.isLt.le)
    have hbt : bcucbBlock L i ≤ bcucbBlock L T :=
      Nat.ceil_mono (div_le_div_of_nonneg_right hlogle (sq_nonneg _))
    have hbt1 : 0 < bcucbBlock L i := Nat.ceil_pos.mpr (by positivity)
    have hU₁ : bcucbIndex L s x a₁ < 1 - 2 * w := by
      have hbm : blockMean s (bcucbBlock L i) a₁ = 0 := by
        rw [blockMean, Finset.sum_eq_zero, zero_div]
        intro j hj
        rw [Finset.mem_Ico] at hj
        exact hs₁' j (by omega) hj.2
      simp only [bcucbIndex, hbt.trans hs₁, ↓reduceIte, hbm]
      have := hLle a₁
      exact (min_le_right _ _).trans_lt (by linarith)
    have hU₂ : 1 - 2 * w < bcucbIndex L s x a₂ := by
      have hucb : 1 - 2 * w < BatchedBandits.ucbIndex (pairsHist x) a₂ := by
        rw [ucbIndex_pairsHist_eq (v := 1 - 2 * w) ?_ (hN a₂)]
        · have hN0 : (0 : ℝ) < onlineCount a₂ x := by exact_mod_cast Nat.pos_of_ne_zero (hN a₂)
          have : 0 < √(2 * Real.log (i : ℕ) / onlineCount a₂ x) :=
            Real.sqrt_pos.mpr (by positivity)
          linarith
        · intro j hj
          rw [hxi] at hj ⊢
          exact hr₂ _ hj
      unfold bcucbIndex
      split_ifs with hb
      · refine lt_min hucb ?_
        have hbm : blockMean s (bcucbBlock L i) a₂ = 1 - 2 * w := by
          rw [blockMean, Finset.sum_congr rfl fun j hj ↦ hs₂ j (Finset.mem_Ico.mp hj).2,
            Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_sub_self hb]
          field_simp
        rw [hbm]
        have := (hL a₂).1
        linarith
      · exact hucb
    have harm : (h i).1 = BatchedBandits.firstArgmax e (bcucbIndex L s x) := by
      simp only [hf i, bcucbArm, not_lt.mpr hiK, ↓reduceDIte, hx]
    have hmax := BatchedBandits.firstArgmax_spec e (bcucbIndex L s x) a₂
    rw [← harm] at hmax
    have h1 : (h i).1 ≠ a₁ := fun h1 ↦ by rw [h1] at hmax; linarith
    refine ⟨h1, fun h2 ↦ ?_⟩
    have hucbk : BatchedBandits.ucbIndex (pairsHist x) (h i).1 =
        0 + √(2 * Real.log (i : ℕ) / onlineCount (h i).1 x) := by
      refine ucbIndex_pairsHist_eq (fun j hj ↦ ?_) (hN _)
      rw [hxi] at hj ⊢
      exact hr₀ _ (hj ▸ h1) (hj ▸ h2)
    have hle : bcucbIndex L s x (h i).1 ≤ BatchedBandits.ucbIndex (pairsHist x) (h i).1 := by
      unfold bcucbIndex
      split_ifs
      exacts [min_le_left _ _, le_rfl]
    have hsq : 1 / 2 < √(2 * Real.log (i : ℕ) / onlineCount (h i).1 x) := by linarith
    have hN0 : (0 : ℝ) < onlineCount (h i).1 x := by exact_mod_cast Nat.pos_of_ne_zero (hN _)
    have h4 : (1 / 2) ^ 2 < 2 * Real.log (i : ℕ) / onlineCount (h i).1 x :=
      (Real.lt_sqrt (by norm_num)).mp hsq
    rw [lt_div_iff₀ hN0] at h4
    linarith
  -- the counts
  have hN₁ : onlineCount a₁ h ≤ 1 := by
    unfold onlineCount
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hiK : (i : ℕ) < Fintype.card α := not_le.mp fun hiK ↦ (key i hiK).1 hi
    have hjK : (j : ℕ) < Fintype.card α := not_le.mp fun hjK ↦ (key j hjK).1 hj
    have : e ⟨i, hiK⟩ = e ⟨j, hjK⟩ := by rw [← hlow i hiK, ← hlow j hjK, hi, hj]
    exact Fin.ext (Fin.mk.inj_iff.mp (e.injective this))
  have hNk : ∀ k, k ≠ a₁ → k ≠ a₂ → (onlineCount k h : ℝ) ≤ 1 + 8 * Real.log T := by
    intro k hk₁ hk₂
    refine (onlineCount_le_ceil_of_bcucbArm e h k (x := 8 * Real.log T) (by positivity) hlow
      fun i hiK hik ↦ ?_).trans (Nat.ceil_lt_add_one (by positivity)).le |>.trans (by linarith)
    have := (key i hiK).2 (hik ▸ hk₂)
    rwa [hik] at this
  have hsum : ((T : ℕ) : ℝ) = ∑ k, (onlineCount k h : ℝ) := by
    rw [← Nat.cast_sum, P002.sum_onlineCount]
  have h₂mem : a₂ ∈ (Finset.univ : Finset α) := Finset.mem_univ _
  have h₁mem : a₁ ∈ (Finset.univ : Finset α).erase a₂ := Finset.mem_erase.mpr ⟨h₁₂, by simp⟩
  rw [← Finset.add_sum_erase _ _ h₂mem, ← Finset.add_sum_erase _ _ h₁mem] at hsum
  have hcard : (((Finset.univ : Finset α).erase a₂).erase a₁).card = Fintype.card α - 2 := by
    rw [Finset.card_erase_of_mem h₁mem, Finset.card_erase_of_mem h₂mem, Finset.card_univ]
    rfl
  have hrest : ∑ k ∈ ((Finset.univ : Finset α).erase a₂).erase a₁, (onlineCount k h : ℝ) ≤
      ((Fintype.card α : ℝ) - 2) * (1 + 8 * Real.log T) := by
    refine (Finset.sum_le_card_nsmul _ _ (1 + 8 * Real.log T) fun k hk ↦ ?_).trans_eq ?_
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      exact hNk k hk.1 hk.2
    · rw [hcard, nsmul_eq_mul, Nat.cast_sub hK]
      rfl
  have h1' : (onlineCount a₁ h : ℝ) ≤ 1 := by exact_mod_cast hN₁
  linarith

end Incognita.P010
