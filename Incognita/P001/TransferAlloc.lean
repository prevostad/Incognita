/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.SimulatedDecisions

/-! # P001, `thm:lowEF`, Step 5: the allocations are close

The deterministic part of Step 5 of the proof of the frozen statement
`Incognita.Statements.P001.transfer_expFamily` [INC-P001, Theorem `thm:lowEF`]: the staircase
path `τ = Γ(A, ℓ)` reaches the point `σ = ∑_{r < T} ℓ_r e_{A_r}` (the paper's
`σ^{(T)} = (ϱ^k_{N_k(T)})_k`) at the time `s_T = ∑_{r < T} ℓ_r`, so `‖τ(1) - σ‖₁ = |s_T - 1|`, and
for every `x` with `∑_k x_k = 1` (the paper's `N(T)/T`), `‖τ(1) - x‖₁ ≤ 2 ‖σ - x‖₁`.

* `staircase_of_sum_le`: after the last round, `Γ(A, ℓ)(t) = σ + (t - s_T) e_{A_T}`.
* `sum_abs_staircase_one_sub_le`: `‖Γ(A, ℓ)(1) - x‖₁ ≤ 2 ‖σ - x‖₁` when `∑_k x_k = 1`.
* `sum_abs_simAlloc_one_sub_le`: for the simulated allocation of Definition `def:lowsim`, on the
  event that the marks are finite, `‖τ(1) - N(T)/T‖₁ ≤ 2 D_T` with
  `D_T = ∑_k max_{n ≤ T} |ϱ^k_n - n/T|` (the paper's `(1/T) ∑_k max_{n ≤ T} |ρ^k_n - n|`, with
  `ϱ = ρ/T`): `σ_k = ϱ^k_{N_k(T)}` by telescoping (`sum_range_lengths_arm`).
-/

@[expose] public section

open Finset Incognita.StochasticBandits.LimitGame

open scoped NNReal unitInterval

namespace Incognita.P001

variable {α : Type*} [DecidableEq α]

/-- After the last round, `t ≥ s_T = ∑_{r < T} ℓ_r`, the staircase path is
`Γ(A, ℓ)(t) = ∑_{r < T} ℓ_r e_{A_r} + (t - s_T) e_{A_T}`. -/
lemma staircase_of_sum_le {T : ℕ} (a : Fin (T + 1) → α) (ℓ : Fin T → ℝ) {t : ℝ}
    (ht : ∑ r, ℓ r ≤ t) :
    staircase a ℓ t = (∑ r, ℓ r • Pi.single (a r.castSucc) (1 : ℝ)) +
      (t - ∑ r, ℓ r) • Pi.single (a (Fin.last T)) (1 : ℝ) := by
  have hall : ∀ n, T ≤ n → (univ.filter fun r : Fin T ↦ r.val < n) = univ := fun n hn ↦
    filter_true_of_mem fun r _ ↦ r.isLt.trans_le hn
  have hn : Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ t) T = T :=
    Nat.findGreatest_eq (by rw [hall T le_rfl]; exact ht)
  simp only [staircase]
  simp_rw [hn, hall T le_rfl]
  rfl

/-- **Step 5** of the proof of [INC-P001, Theorem `thm:lowEF`], the first claim of
`(eq:low-alloc)`: with `σ = ∑_{r < T} ℓ_r e_{A_r}` (`ℓ ≥ 0`), for every `x` with `∑_k x_k = 1`,
`‖Γ(A, ℓ)(1) - x‖₁ ≤ 2 ‖σ - x‖₁`. The path passes through `σ` at the time `s_T = ∑_k σ_k`; if
`s_T ≥ 1` then `Γ(A, ℓ)(1) ≤ σ` componentwise, otherwise `Γ(A, ℓ)(1) = σ + (1 - s_T) e_{A_T}`, so
`‖Γ(A, ℓ)(1) - σ‖₁ = |s_T - 1| = |∑_k (σ_k - x_k)| ≤ ‖σ - x‖₁`. -/
lemma sum_abs_staircase_one_sub_le [Fintype α] [Nontrivial α] {T : ℕ} (hT : 1 ≤ T)
    (a : Fin (T + 1) → α) {ℓ : Fin T → ℝ} (hℓ : ∀ r, 0 ≤ ℓ r) {x : α → ℝ}
    (hx : ∑ k, x k = 1) :
    ∑ k, |staircase a ℓ 1 k - x k| ≤
      2 * ∑ k, |(∑ r, ℓ r • Pi.single (a r.castSucc) (1 : ℝ)) k - x k| := by
  set w : α → ℝ := ∑ r, ℓ r • Pi.single (a r.castSucc) (1 : ℝ) with hw
  obtain ⟨-, hmono, hsum, -, -⟩ := staircase_properties T hT a ℓ hℓ
  have hwsum : ∑ k, w k = ∑ r, ℓ r := by
    simp only [hw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_pi_single', ite_eq_left (mem_univ _), mul_one]
  have hs0 : 0 ≤ ∑ r, ℓ r := Finset.sum_nonneg fun r _ ↦ hℓ r
  -- `‖Γ(1) - σ‖₁ = |s_T - 1|`
  have hdist : ∑ k, |staircase a ℓ 1 k - w k| = |∑ r, ℓ r - 1| := by
    rcases le_or_gt (∑ r, ℓ r) 1 with h | h
    · rw [staircase_of_sum_le a ℓ h, abs_of_nonpos (by linarith)]
      simp only [← hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ∑ r, ℓ r)]
      rw [← Finset.mul_sum]
      simp only [Pi.single_apply, apply_ite abs, abs_one, abs_zero]
      rw [Finset.sum_ite_eq' univ, ite_eq_left (mem_univ _)]
      ring
    · have hle : ∀ k, staircase a ℓ 1 k ≤ w k := fun k ↦ by
        have h1 : staircase a ℓ 1 k ≤ staircase a ℓ (∑ r, ℓ r) k :=
          hmono k (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 hs0) h.le
        rw [staircase_of_sum_le a ℓ le_rfl, sub_self, zero_smul, add_zero] at h1
        exact h1
      rw [abs_of_pos (by linarith)]
      simp_rw [abs_of_nonpos (sub_nonpos.2 (hle _)), neg_sub]
      rw [Finset.sum_sub_distrib, hwsum, hsum 1 zero_le_one]
  have hs : |∑ r, ℓ r - 1| ≤ ∑ k, |w k - x k| := by
    rw [← hwsum, ← hx, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ∑ k, |staircase a ℓ 1 k - x k|
      ≤ ∑ k, (|staircase a ℓ 1 k - w k| + |w k - x k|) :=
        Finset.sum_le_sum fun k _ ↦ abs_sub_le _ _ _
    _ = |∑ r, ℓ r - 1| + ∑ k, |w k - x k| := by rw [Finset.sum_add_distrib, hdist]
    _ ≤ 2 * ∑ k, |w k - x k| := by linarith

/-- **Step 5** of the proof of [INC-P001, Theorem `thm:lowEF`], the first claim of
`(eq:low-alloc)`: on the event that the marks `ϱ^k_j`, `j ≤ T`, are finite (and nondecreasing,
with `ϱ^k_0 = 0`), the simulated allocation `τ` of Definition `def:lowsim` and the pull counts
`N(T)` of the learner run on the simulated reward array satisfy
`‖τ(1) - N(T)/T‖₁ ≤ 2 ∑_k max_{n ≤ T} |ϱ^k_n - n/T|`. -/
lemma sum_abs_simAlloc_one_sub_le {Ω : Type*} [Fintype α] [Nontrivial α] [MeasurableSpace α]
    [StandardBorelSpace α] {T : ℕ} (hT : 1 ≤ T) (alg : Learning.Algorithm Unit α ℝ) (k₀ : α)
    (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ)) (ϱ : α → ℕ → Ω → WithTop ℝ≥0) (z : ℝ × ℝ → ℝ)
    (u₀ : ℝ → ℕ → I) (u' : α → ℕ → ℝ → ℝ) (ω : Ω) (hϱ0 : ∀ k, ϱ k 0 ω = 0)
    (hϱ_mono : ∀ k j, j < T → ϱ k j ω ≤ ϱ k (j + 1) ω) (hF : ∀ k j, j ≤ T → ϱ k j ω ≠ ⊤) :
    ∑ k, |simAlloc T alg k₀ U Y ϱ z u₀ u' ω 1 k -
        (Learning.pullCount (Bandits.ArrayModel.action alg) k T
          (u₀ (U ω), simReward T U Y ϱ z u' ω) : ℝ) / T| ≤
      2 * ∑ k, ⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T| := by
  have : Nonempty α := ⟨k₀⟩
  set ap : Bandits.ArrayModel.ProbSpace α ℝ := (u₀ (U ω), simReward T U Y ϱ z u' ω) with hap
  set a := simArms T alg k₀ U Y ϱ z u₀ u' ω with ha
  set ℓ := simLengths T alg U Y ϱ z u₀ u' ω with hℓ_def
  set N : α → ℕ := fun k ↦ Learning.pullCount (Bandits.ArrayModel.action alg) k T ap with hN
  set m : α → ℕ → ℝ := fun k j ↦ ((WithTop.untopD 0 (ϱ k j ω) : ℝ≥0) : ℝ) with hm
  have hcnt : ∀ n : Fin T,
      Learning.pullCount (Bandits.ArrayModel.action alg)
        (Bandits.ArrayModel.action alg n.val ap) n.val ap < T := fun n ↦
    (Learning.pullCount_le _ _ _).trans_lt n.isLt
  have hmono : ∀ k j, j < T → m k j ≤ m k (j + 1) := fun k j hj ↦ by
    exact_mod_cast WithTop.untopD_mono (hF k (j + 1) hj) (hϱ_mono k j hj)
  have hℓ : ∀ r, 0 ≤ ℓ r := fun r ↦ sub_nonneg.2 (hmono _ _ (hcnt r))
  have hc : Continuous fun t : I ↦ staircase a ℓ t :=
    (staircase_properties T hT a ℓ hℓ).1.comp_continuous continuous_subtypeVal
      fun t ↦ t.property.1
  have hτ : simAlloc T alg k₀ U Y ϱ z u₀ u' ω 1 = staircase a ℓ 1 := by
    simp only [simAlloc]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hF, hc⟩)]
    simp
    rfl
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hx : ∑ k, (N k : ℝ) / T = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hT0]
    simp only [hN]
    exact_mod_cast
      Learning.sum_pullCount (A := Bandits.ArrayModel.action alg) (t := T) (ω := ap)
  rw [hτ]
  refine (sum_abs_staircase_one_sub_le hT a hℓ hx).trans ?_
  gcongr with k
  -- `σ_k = ϱ^k_{N_k(T)}`, by telescoping
  have hσ : (∑ r, ℓ r • Pi.single (a r.castSucc) (1 : ℝ)) k = m k (N k) := by
    have hm0 : ∀ k, m k 0 = 0 := fun k ↦ by simp [hm, hϱ0]
    rw [← sum_range_lengths_arm (Bandits.ArrayModel.action alg) ap m hm0 k T,
      ← Fin.sum_univ_eq_sum_range]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have har : a r.castSucc = Bandits.ArrayModel.action alg r.val ap := by
      simp [ha, simArms, r.isLt]
      rfl
    by_cases hk : Bandits.ArrayModel.action alg r.val ap = k
    · rw [ite_eq_left (har.trans hk).symm, ite_eq_left hk]
      subst hk
      rfl
    · rw [ite_eq_right fun h ↦ hk (har.symm.trans h.symm), ite_eq_right hk]
  rw [hσ]
  exact le_ciSup (f := fun n : Fin (T + 1) ↦ |m k n - n / T|) (Finite.bddAbove_range _)
    ⟨N k, Nat.lt_succ_of_le (Learning.pullCount_le _ _ _)⟩

end Incognita.P001
