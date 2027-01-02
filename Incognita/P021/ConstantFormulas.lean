/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P021.Constant

/-! # P021: formulas for the robust constant (cor:levels and cor:count)

Proofs of [INC-P021, Corollary `cor:levels`] (one source, a step profile) and of
[INC-P021, Corollary `cor:count`] with its case eq:trim (several sources, a profile that depends on
the number of violated bounds).

Both say that the supremum of `f_c(s) = 1 - β_a(μ⋆ - s) - ∑_i c_i 𝒦_inf(ν'_{a,i}, s_i)` is attained
at one of finitely many points, whose coordinates are `0` or `(μ⋆ - L)_+` for a bound `L`.

## Main statements

* `step_profile` (cor:levels), `corrupted_sources` (cor:count), `corrupted_sources_trim` (eq:trim).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

namespace Incognita.P021

/-- `D_a(c) = 𝒦_a⁻¹ x` when `𝒦_a D_a(c) = x`. -/
lemma robustConstant_eq_inv_mul {α σ : Type*} [MeasurableSpace α] [MeasurableSpace σ] [Fintype σ]
    {β : α → (σ → ℝ) → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × σ) ℝ} {a : α} {c : σ → ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α σ) (ha : (ν a)[id] < bestMean ν) {x : ℝ}
    (h : (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c = x) :
    robustConstant β ν ν' a c = (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ * x := by
  have hKa : 0 < (dInf unitLaws (ν a) (bestMean ν)).toReal :=
    toReal_dInf_bestMean_pos hνν'.1 hνν'.2.2 ha
  rw [← h, inv_mul_cancel_left₀ hKa.ne']

/-- A source mean `s ∈ [0, μ]` whose drift `μ - s` is at most `L` costs at least as much as
`(μ - L)_+`. -/
lemma toReal_dInf_max_sub_le {P : Measure ℝ} (hP : P ∈ unitLaws) {μ s L : ℝ} (hs : 0 ≤ s)
    (hsμ : s ≤ μ) (hμ : μ < 1) (h : μ - s ≤ L) :
    (dInf unitLaws P (max (μ - L) 0)).toReal ≤ (dInf unitLaws P s).toReal :=
  toReal_dInf_mono hP (max_le (by linarith) hs) (hsμ.trans_lt hμ)

/-! ### Corollary `cor:levels` -/

/-- [INC-P021, Corollary `cor:levels`] **Step profile**: with one source and a profile equal to
`b_l` on the step `l`, the constant `D_a(c)` is the largest of the constants of the levels. -/
@[nolint unusedArguments]
theorem step_profile {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) {J : ℕ} {L b : Fin (J + 1) → ℝ} (hL0 : 0 ≤ L 0) (hL : StrictMono L)
    (hL1 : L (Fin.last J) = 1) (hb0 : 0 ≤ b 0) (hb : Monotone b) (hb1 : b (Fin.last J) ≤ 1)
    {ν : Kernel α ℝ} {ν' : Kernel (α × Fin 1) ℝ} (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin 1))
    {a : α} (ha : (ν a)[id] < bestMean ν) {β : α → (Fin 1 → ℝ) → ℝ}
    (hβ0 : ∀ z ∈ Set.Icc (0 : Fin 1 → ℝ) 1, z 0 ≤ L 0 → β a z = b 0)
    (hβ : ∀ z ∈ Set.Icc (0 : Fin 1 → ℝ) 1, ∀ l : Fin J, L l.castSucc < z 0 → z 0 ≤ L l.succ →
      β a z = b l.succ) {c : ℝ} (hc : 0 ≤ c) :
    robustConstant β ν ν' a (fun _ ↦ c) = (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ *
      Finset.univ.sup' Finset.univ_nonempty fun l ↦
        1 - b l - c * (dInf unitLaws (ν' (a, 0)) (max (bestMean ν - L l) 0)).toReal := by
  have hμ0 := (bestMean_pos hνν' ha).le
  have hP := source_mem_unitLaws hνν' a 0
  -- the level of a drift `z`: the least `l` with `z ≤ L_l`
  have hlev : ∀ z ∈ Set.Icc (0 : Fin 1 → ℝ) 1, ∃ l, β a z = b l ∧ z 0 ≤ L l ∧
      ∀ l', z 0 ≤ L l' → l ≤ l' := fun z hz ↦ by
    obtain ⟨l, hl, hmin⟩ := (Finset.univ.filter fun l ↦ z 0 ≤ L l).exists_minimal
      ⟨Fin.last J, by simpa [hL1] using hz.2 0⟩
    have hl' : z 0 ≤ L l := (Finset.mem_filter.1 hl).2
    have hmin' : ∀ l', z 0 ≤ L l' → l ≤ l' := fun l' h ↦
      (le_total l l').elim id (hmin (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    refine ⟨l, ?_, hl', hmin'⟩
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨m, rfl⟩
    · exact hβ0 z hz hl'
    · refine hβ z hz m (not_le.1 fun h ↦ ?_) hl'
      exact (hmin' _ h).not_gt (Fin.castSucc_lt_succ)
  have hβnn : ∀ z ∈ Set.Icc (0 : Fin 1 → ℝ) 1, 0 ≤ β a z := fun z hz ↦ by
    obtain ⟨l, hl, -⟩ := hlev z hz
    rw [hl]
    exact hb0.trans (hb (Fin.zero_le l))
  refine robustConstant_eq_inv_mul hνν' ha (le_antisymm ?_ (Finset.sup'_le _ _ fun l _ ↦ ?_))
  · refine mul_robustConstant_le hνν' ha ?_ fun s hs _ ↦ ?_
    · -- the level `L_J = 1` is worth `1 - b_J ≥ 0`
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (Fin.last J)))
      rw [hL1, max_eq_right (by linarith [hνν'.2.2]), dInf_unitLaws_zero hP, ENNReal.toReal_zero]
      linarith
    · obtain ⟨l, hl, hzl, -⟩ := hlev _ (sub_mem_Icc_of_mem_Icc hνν'.2.2.le hs)
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ l))
      rw [hl, Fin.sum_univ_one]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        (toReal_dInf_max_sub_le hP (hs.1 0) (hs.2 0) hνν'.2.2 hzl) hc) _
  · have hLl : 0 ≤ L l := hL0.trans (hL.monotone (Fin.zero_le l))
    have hs : (fun _ : Fin 1 ↦ max (bestMean ν - L l) 0) ∈ Set.Icc 0 fun _ ↦ bestMean ν :=
      ⟨fun _ ↦ le_max_right _ _, fun _ ↦ max_le (by linarith) hμ0⟩
    refine le_trans ?_ (le_mul_robustConstant hνν' ha hβnn (fun _ ↦ hc) hs)
    obtain ⟨l', hl', -, hmin⟩ := hlev _ (sub_mem_Icc_of_mem_Icc hνν'.2.2.le hs)
    have h1 := hb (hmin l (by linarith [le_max_left (bestMean ν - L l) 0]))
    rw [hl', Fin.sum_univ_one]
    linarith

/-! ### Corollary `cor:count` -/

section Trim

variable {σ : Type*} [Fintype σ] {y : σ → ℝ}

/-- Trimming more gives less: `trim_{q'}(y) ≤ trim_q(y)` for `q ≤ q'` and `y ≥ 0`. -/
lemma trimmedSum_anti (hy : 0 ≤ y) {q q' : ℕ} (hq : q ≤ q') :
    trimmedSum q' y ≤ trimmedSum q y := by
  refine Finset.le_inf' _ _ fun I hI ↦ ?_
  obtain ⟨I', hI', hcard⟩ := Finset.exists_subset_card_eq
    (show Fintype.card σ - q' ≤ I.card by rw [(Finset.mem_powersetCard.1 hI).2]; omega)
  exact (Finset.inf'_le _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hI' fun i _ _ ↦ hy i)

/-- The trimmed sums of `y ≥ 0` are nonnegative. -/
lemma trimmedSum_nonneg (hy : 0 ≤ y) (q : ℕ) : 0 ≤ trimmedSum q y :=
  Finset.le_inf' _ _ fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ hy i

end Trim

/-- [INC-P021, Corollary `cor:count`] **Corrupted sources**: when the profile is `b_q` if `q` of the
sources violate their bounds, the constant `D_a(c)` is the largest over `q` of the constants of a
learner that accepts a regret `T^{b_q}` and ignores the `q` most informative sources. -/
@[nolint unusedArguments]
theorem corrupted_sources {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) {M : ℕ} (_hM : 1 ≤ M) {L : α → Fin M → ℝ}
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
  have hμ0 := (bestMean_pos hνν' ha).le
  have hP := source_mem_unitLaws hνν' a
  have hcard : ∀ S : Finset (Fin M), S.card ≤ M := fun S ↦ by simpa using S.card_le_univ
  have hβnn : ∀ z ∈ Set.Icc (0 : Fin M → ℝ) 1, 0 ≤ β a z := fun z hz ↦ by
    rw [hβ a z hz]
    exact hb0.trans (hb (Nat.zero_le M) (hcard _) (Nat.zero_le _))
  refine robustConstant_eq_inv_mul hνν' ha (le_antisymm ?_ (Finset.sup'_le _ _ fun q hq ↦ ?_))
  · refine mul_robustConstant_le hνν' ha ?_ fun s hs _ ↦ ?_
    · -- `q = M` is worth `1 - b_M ≥ 0`
      refine le_trans ?_ (Finset.le_sup' _ (Finset.self_mem_range_succ M))
      have h0 := trimmedSum_card fun i ↦
        c i * (dInf unitLaws (ν' (a, i)) (max (bestMean ν - L a i) 0)).toReal
      rw [Fintype.card_fin] at h0
      rw [h0]
      linarith
    · -- the sources outside `S` satisfy their bounds
      rw [hβ a _ (sub_mem_Icc_of_mem_Icc hνν'.2.2.le hs)]
      set S := Finset.univ.filter fun i ↦ L a i < bestMean ν - s i with hS
      have hle := Finset.le_sup' (fun q ↦ 1 - b q - trimmedSum q fun i ↦
        c i * (dInf unitLaws (ν' (a, i)) (max (bestMean ν - L a i) 0)).toReal)
          (Finset.mem_range.2 (Nat.lt_succ_of_le (hcard S)))
      refine le_trans (sub_le_sub_left ?_ _) hle
      calc trimmedSum S.card (fun i ↦
            c i * (dInf unitLaws (ν' (a, i)) (max (bestMean ν - L a i) 0)).toReal)
          ≤ ∑ i ∈ Sᶜ, c i * (dInf unitLaws (ν' (a, i)) (max (bestMean ν - L a i) 0)).toReal :=
            Finset.inf'_le _ (Finset.mem_powersetCard.2
              ⟨Finset.subset_univ _, Finset.card_compl S⟩)
        _ ≤ ∑ i ∈ Sᶜ, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (toReal_dInf_max_sub_le (hP i) (hs.1 i) (hs.2 i) hνν'.2.2
                (not_lt.1 fun h ↦ Finset.mem_compl.1 hi
                  (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))) (hc i)
        _ ≤ ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
              mul_nonneg (hc i) ENNReal.toReal_nonneg
  · -- the `M - q` least informative sources are at their bounds, the others at `0`
    have hqM : q ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
    obtain ⟨I, hI, hIq⟩ := Finset.exists_mem_eq_inf'
      (Finset.powersetCard_nonempty_of_le (s := (Finset.univ : Finset (Fin M)))
        (Nat.sub_le (Fintype.card (Fin M)) q))
      fun I ↦ ∑ i ∈ I, c i * (dInf unitLaws (ν' (a, i)) (max (bestMean ν - L a i) 0)).toReal
    have hs : (fun i ↦ if i ∈ I then max (bestMean ν - L a i) 0 else 0) ∈
        Set.Icc 0 fun _ : Fin M ↦ bestMean ν := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> dsimp only <;> split_ifs
      exacts [le_max_right _ _, le_rfl, max_le (by linarith [(hL a i).1]) hμ0, hμ0]
    refine le_trans ?_ (le_mul_robustConstant hνν' ha hβnn hc hs)
    have hsum : ∑ i, c i * (dInf unitLaws (ν' (a, i))
        (if i ∈ I then max (bestMean ν - L a i) 0 else 0)).toReal =
          ∑ i ∈ I, c i * (dInf unitLaws (ν' (a, i)) (max (bestMean ν - L a i) 0)).toReal := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
      simp +contextual [dInf_unitLaws_zero (hP _), Finset.sum_filter]
    rw [hsum, hβ a _ (sub_mem_Icc_of_mem_Icc hνν'.2.2.le hs), trimmedSum, hIq]
    refine sub_le_sub_right (sub_le_sub_left (hb (hcard _) hqM ?_) _) _
    -- at most `q` sources violate their bounds
    calc (Finset.univ.filter fun i ↦ L a i <
          bestMean ν - if i ∈ I then max (bestMean ν - L a i) 0 else 0).card
        ≤ Iᶜ.card := Finset.card_le_card fun i hi ↦ Finset.mem_compl.2 fun hiI ↦ by
          have h1 := (Finset.mem_filter.1 hi).2
          rw [ite_eq_left hiI] at h1
          linarith [le_max_left (bestMean ν - L a i) 0]
      _ = q := by
          have h1 := (Finset.mem_powersetCard.1 hI).2
          rw [Finset.card_compl, h1, Fintype.card_fin]
          omega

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
  have hy : (0 : Fin M → ℝ) ≤ fun i ↦
      c i * (dInf unitLaws (ν' (a, i)) (max (bestMean ν - L a i) 0)).toReal :=
    fun i ↦ mul_nonneg (hc i) ENNReal.toReal_nonneg
  rw [corrupted_sources hK hM hL (b := fun n ↦ if n ≤ q then 0 else 1) (by simp)
    (fun m _ n _ hmn ↦ by beta_reduce; split_ifs <;> first | omega | norm_num)
    (by split_ifs <;> norm_num) hβ hνν' ha hc]
  congr 1
  refine le_antisymm (Finset.sup'_le _ _ fun n _ ↦ ?_) (max_le ?_ ?_)
  · split_ifs with hn
    · rw [sub_zero]
      exact (sub_le_sub_left (trimmedSum_anti hy hn) _).trans (le_max_left _ _)
    · exact le_max_of_le_right (by linarith [trimmedSum_nonneg hy n])
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_range.2 (Nat.lt_succ_of_le hq)))
    simp
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.self_mem_range_succ M))
    have h0 := trimmedSum_card fun i ↦
      c i * (dInf unitLaws (ν' (a, i)) (max (bestMean ν - L a i) 0)).toReal
    rw [Fintype.card_fin] at h0
    rw [h0]
    split_ifs <;> norm_num

end Incognita.P021
