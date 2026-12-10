/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.BlockCappedUCB
public import Incognita.TransferBandits.LawDrift

/-! # P010, `lem:decomposition`: the deterministic decomposition of the count of `BC-UCB`

Proof of [INC-P010, Lemma `lem:decomposition`], following the paper: the pulls of the suboptimal
arm `a` made while it had fewer than `ℓ` earlier pulls are at most `ℓ` (one for each value of the
count); every other pull happens at a round `t ≥ K` (each arm is pulled once in the first `K`
rounds and `ℓ ≥ 1`), where `U_a(t) ≥ U_{k⋆}(t)`, so `UCB_{k⋆}(t) < μ⋆`, or `Γ_{k⋆}(t) < μ⋆`, or
`UCB_a(t) ≥ U_a(t) ≥ U_{k⋆}(t) ≥ μ⋆`.

## Main statements

* `Incognita.P010.take_stackHist`: the first `m` rounds of the stack model over `T ≥ m` rounds are
  the stack model over `m` rounds; `Incognita.P010.stackHist_apply_fst`: the arm of the round `i`
  is the choice `f i` of the history of the rounds `< i`.
* `Incognita.P010.onlineCount_take`: the count of an arm in the first `m` rounds.
* `Incognita.P010.decomposition`: the frozen statement `Incognita.Statements.P010.decomposition`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Incognita.TransferBandits

namespace Incognita.P010

section Steps

variable {α : Type*}

/-- The first `m` rounds of the stack model over `T ≥ m` rounds are the stack model over `m`
rounds [INC-P010, Definition `def:stack`]. -/
lemma take_stackHist (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ) :
    ∀ (T m : ℕ) (hm : m ≤ T), Fin.take m hm (stackHist f X T) = stackHist f X m
  | 0, m, hm => by
    obtain rfl : m = 0 := by omega
    exact funext fun i ↦ i.elim0
  | T + 1, m, hm => by
    rcases Nat.lt_or_ge m (T + 1) with h | h
    · have hmT : m ≤ T := Nat.lt_succ_iff.mp h
      have : Fin.take m hm (stackHist f X (T + 1)) =
          Fin.take m hmT (Fin.init (stackHist f X (T + 1))) := rfl
      rw [this, stackHist_succ, Fin.init_snoc, take_stackHist f X T m hmT]
    · obtain rfl : m = T + 1 := by omega
      exact Fin.take_eq_self _

/-- In the stack model, the arm of the round `i` is the choice `f i` of the history of the rounds
`< i` [INC-P010, Definition `def:stack`]. -/
lemma stackHist_apply_fst (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ) (T : ℕ)
    (i : Fin T) : (stackHist f X T i).1 = f i (stackHist f X i) := by
  have h1 : stackHist f X T i = Fin.take (i + 1) i.isLt (stackHist f X T) (Fin.last i) := by
    rw [Fin.take_apply]
    congr 1
  rw [h1, take_stackHist, stackHist_succ, Fin.snoc_last]

/-- The number of pulls of `a` in the first `m` rounds of a history `h` of `T ≥ m` rounds is the
number of rounds `i < m` of `h` that pull `a`. -/
lemma onlineCount_take [DecidableEq α] {T : ℕ} (h : Fin T → α × ℝ) (a : α) (m : ℕ)
    (hm : m ≤ T) :
    onlineCount a (Fin.take m hm h) = #{i : Fin T | (i : ℕ) < m ∧ (h i).1 = a} := by
  unfold onlineCount
  rw [← card_map (Fin.castLEEmb hm)]
  congr 1
  ext j
  simp only [mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩
  · rintro ⟨hj, hja⟩
    exact ⟨⟨j, hj⟩, hja, Fin.ext rfl⟩

end Steps

/-- [INC-P010, Lemma `lem:decomposition`] Let `K ≥ 2`, `L ∈ (0,1)^K`, `(ν, ν') ∈ 𝒫_L`, `a` a
suboptimal arm, `k⋆` an optimal arm and `T ≥ 3`, with `ℓ = ⌈8 log T / Δ_a²⌉` and the terms `E_on`,
`E_cap`, `E_sub` of Definition `def:terms`. For every source data `s` and every realisation of the
stacks, the game of `BC-UCB` with source data `s` in the stack model satisfies
`N_a(T) ≤ ℓ + E_on + E_cap + E_sub`. The hypotheses `K ≥ 2`, on `L` and on `(ν, ν')` are not
used. -/
@[nolint unusedArguments]
theorem decomposition {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ} (_hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1)
    {ν ν' : Kernel α ℝ} (_hνν' : (ν, ν') ∈ meanBand L) {a k₀ : α}
    (ha : ∃ b, (ν a)[id] < (ν b)[id]) (_hk₀ : (ν k₀)[id] = bestMean ν) {T : ℕ} (hT : 3 ≤ T)
    (s : Source α) (X : α → ℕ → ℝ) :
    onlineCount a (stackHist (fun n h ↦ bcucbArm e L n (s, h)) X T) ≤
      ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊ +
        onlineTerm k₀ (bestMean ν) (stackHist (fun n h ↦ bcucbArm e L n (s, h)) X T) +
        capTerm L s k₀ (bestMean ν) T +
        subTerm a (bestMean ν) ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊
          (stackHist (fun n h ↦ bcucbArm e L n (s, h)) X T) := by
  set f : (n : ℕ) → (Fin n → α × ℝ) → α := fun n h ↦ bcucbArm e L n (s, h) with hf
  set H := stackHist f X T with hH
  set μ := bestMean ν with hμ
  set ℓ := ⌈8 * Real.log T / (μ - (ν a)[id]) ^ 2⌉₊ with hℓ
  -- `ℓ ≥ 1`
  have hℓ1 : 1 ≤ ℓ := by
    obtain ⟨b, hb⟩ := ha
    have hΔ : 0 < μ - (ν a)[id] := by
      have : (ν b)[id] ≤ μ := le_ciSup (f := fun k ↦ (ν k)[id]) (Set.finite_range _).bddAbove b
      linarith
    have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hpull : ∀ i : Fin T, (H i).1 = bcucbArm e L i (s, stackHist f X i) := fun i ↦ by
    rw [hH, stackHist_apply_fst]
  have htake : ∀ i : Fin T, Fin.take i i.isLt.le H = stackHist f X i := fun i ↦
    take_stackHist f X T i _
  set c : Fin T → ℕ := fun i ↦ onlineCount a (Fin.take i i.isLt.le H) with hc_def
  have hc : ∀ i, c i = #{j : Fin T | (j : ℕ) < i ∧ (H j).1 = a} := fun i ↦
    onlineCount_take H a i i.isLt.le
  -- the count of `a` before a pull of `a` is smaller than the count at any later round
  have hlt : ∀ i j : Fin T, i < j → (H i).1 = a → c i < c j := by
    intro i j hij hia
    rw [hc, hc]
    refine card_lt_card ((ssubset_iff_of_subset fun x hx ↦ ?_).mpr ⟨i, ?_, ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.trans hij, hx.2⟩
    · simp [hij, hia]
    · simp
  -- in the first `K` rounds, the arm `a` is pulled with no earlier pull
  have hearly : ∀ i : Fin T, (i : ℕ) < Fintype.card α → (H i).1 = a → c i = 0 := by
    intro i hiK hia
    rw [hc, card_eq_zero, filter_eq_empty_iff]
    rintro j - ⟨hji, hja⟩
    have hj : (H j).1 = e ⟨j, by omega⟩ := by
      rw [hpull]
      simp [bcucbArm, show (j : ℕ) < Fintype.card α by omega]
    have hi : (H i).1 = e ⟨i, hiK⟩ := by
      rw [hpull]
      simp [bcucbArm, hiK]
    have := e.injective (hj.symm.trans (hja.trans (hia.symm.trans hi)))
    simp only [Fin.mk.injEq] at this
    omega
  -- the two kinds of pulls of `a`
  have hsplit : onlineCount a H ≤ #{i : Fin T | (H i).1 = a ∧ c i < ℓ} +
      #{i : Fin T | (H i).1 = a ∧ ℓ ≤ c i} := by
    unfold onlineCount
    refine (card_le_card fun i hi ↦ ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
    rcases lt_or_ge (c i) ℓ with h | h
    · exact Or.inl ⟨hi, h⟩
    · exact Or.inr ⟨hi, h⟩
  have hA : #{i : Fin T | (H i).1 = a ∧ c i < ℓ} ≤ ℓ := by
    calc _ ≤ (range ℓ).card := by
          refine card_le_card_of_injOn c (fun i hi ↦ ?_) fun i hi j hj hij ↦ ?_
          · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
            simpa using hi.2
          · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
            rcases lt_trichotomy i j with h | h | h
            · exact absurd hij (hlt i j h hi.1).ne
            · exact h
            · exact absurd hij (hlt j i h hj.1).ne'
      _ = ℓ := card_range ℓ
  -- the other pulls are counted by the three terms
  classical
  set Bon := univ.filter fun i : Fin T ↦ Fintype.card α ≤ (i : ℕ) ∧
    BatchedBandits.ucbIndex (pairsHist (Fin.take i i.isLt.le H)) k₀ < μ with hBon
  set Bcap := univ.filter fun i : Fin T ↦ Fintype.card α ≤ (i : ℕ) ∧ bcucbCap L s i k₀ < (μ : EReal)
    with hBcap
  set Bsub := univ.filter fun i : Fin T ↦ Fintype.card α ≤ (i : ℕ) ∧ (H i).1 = a ∧
    ℓ ≤ onlineCount a (Fin.take i i.isLt.le H) ∧
    μ ≤ BatchedBandits.ucbIndex (pairsHist (Fin.take i i.isLt.le H)) a with hBsub
  have hon : Bon.card = onlineTerm k₀ μ H := by
    unfold onlineTerm
    congr 1
  have hsub : Bsub.card = subTerm a μ ℓ H := by
    unfold subTerm
    congr 1
  have hcap : Bcap.card ≤ capTerm L s k₀ μ T := by
    unfold capTerm
    refine card_le_card_of_injOn Fin.val (fun i hi ↦ ?_) Fin.val_injective.injOn
    simp only [hBcap, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
    exact ⟨⟨hi.1, i.isLt⟩, hi.2⟩
  have hB : #{i : Fin T | (H i).1 = a ∧ ℓ ≤ c i} ≤ Bon.card + Bcap.card + Bsub.card := by
    refine (card_le_card fun i hi ↦ ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨hia, hci⟩ := hi
    have hiK : Fintype.card α ≤ (i : ℕ) := by
      by_contra h
      have := hearly i (by omega) hia
      omega
    have harm : a = BatchedBandits.firstArgmax e (bcucbIndex L s (stackHist f X i)) := by
      rw [← hia, hpull i]
      simp [bcucbArm, show ¬ (i : ℕ) < Fintype.card α by omega]
    have hmax : bcucbIndex L s (stackHist f X i) k₀ ≤ bcucbIndex L s (stackHist f X i) a := by
      rw [harm]
      exact BatchedBandits.firstArgmax_spec e _ k₀
    simp only [mem_union, hBon, hBcap, hBsub, mem_filter, mem_univ, true_and, htake i]
    by_cases h1 : BatchedBandits.ucbIndex (pairsHist (stackHist f X i)) k₀ < μ
    · exact Or.inl (Or.inl ⟨hiK, h1⟩)
    by_cases h2 : bcucbCap L s i k₀ < (μ : EReal)
    · exact Or.inl (Or.inr ⟨hiK, h2⟩)
    refine Or.inr ⟨hiK, hia, ?_, ?_⟩
    · have : c i = onlineCount a (stackHist f X i) := by rw [hc_def]; simp only [htake i]
      omega
    · push Not at h1 h2
      have hk : (μ : EReal) ≤ bcucbIndex L s (stackHist f X i) k₀ := by
        rw [coe_bcucbIndex]
        exact le_min (EReal.coe_le_coe_iff.mpr h1) h2
      have ha' : (bcucbIndex L s (stackHist f X i) a : EReal) ≤
          BatchedBandits.ucbIndex (pairsHist (stackHist f X i)) a := by
        rw [coe_bcucbIndex]
        exact min_le_left _ _
      have := EReal.coe_le_coe_iff.mp hk
      have := EReal.coe_le_coe_iff.mp ha'
      linarith
  calc onlineCount a H ≤ ℓ + (Bon.card + Bcap.card + Bsub.card) :=
        hsplit.trans (add_le_add hA hB)
    _ ≤ ℓ + onlineTerm k₀ μ H + capTerm L s k₀ μ T + subTerm a μ ℓ H := by
        rw [hon, hsub]
        omega

end Incognita.P010
