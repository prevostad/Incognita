/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.ShortBatches

/-! # P014, Corollary `cor:critical`: the condition on the batch lengths has the right scale

The frozen statement `Incognita.Statements.P014.critical_batch_lengths` [INC-P014, Corollary
`cor:critical`]. The grid is that of the paper: from an odd rank the next end is
`t + ⌈C log t⌉`, from an even rank it is `t ^ 2`.

* `exists_alternating_grid`: this grid, with `t_1 ≥ C + 2`;
* `critical_batch_lengths`: the frozen statement, by `skip_short_batches` with `q_ℓ = ℓ + 2` at the
  even ranks of this grid.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter
open Incognita.BatchedBandits

namespace Incognita.P014

/-- For `C > 0` and `u ≥ C + 2`: `C log u + 1 ≤ u² - u`, so that `u + ⌈C log u⌉ ≤ u²`. -/
lemma mul_log_add_one_le {C u : ℝ} (hC : 0 < C) (hu : C + 2 ≤ u) :
    C * Real.log u + 1 ≤ u ^ 2 - u := by
  have h1 : Real.log u ≤ u := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hC.le]

/-- The grid of the proof of [INC-P014, Corollary `cor:critical`]: for `ℓ ≥ 1`,
`t_{ℓ+1} = t_ℓ + ⌈C log t_ℓ⌉` if `ℓ` is odd and `t_{ℓ+1} = t_ℓ ^ 2` if `ℓ` is even, with
`t_ℓ ≥ C + 2`. -/
lemma exists_alternating_grid (K : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ g : Grid K, (∀ ℓ, 1 ≤ ℓ → C + 2 ≤ g.t ℓ) ∧
      (∀ ℓ, Odd ℓ → g.t (ℓ + 1) = g.t ℓ + ⌈C * Real.log (g.t ℓ)⌉₊) ∧
      ∀ ℓ, 1 ≤ ℓ → Even ℓ → g.t (ℓ + 1) = g.t ℓ ^ 2 := by
  classical
  set N := max (max 2 K) ⌈C + 2⌉₊
  have hN2 : 2 ≤ N := (le_max_left 2 K).trans (le_max_left _ _)
  obtain ⟨t, ht0, ht1, hodd, heven⟩ : ∃ t : ℕ → ℕ, t 0 = 0 ∧ t 1 = N ∧
      (∀ ℓ, Odd ℓ → t (ℓ + 1) = t ℓ + ⌈C * Real.log (t ℓ : ℝ)⌉₊) ∧
      ∀ ℓ, 1 ≤ ℓ → Even ℓ → t (ℓ + 1) = t ℓ ^ 2 := by
    refine ⟨fun n ↦ Nat.rec (motive := fun _ ↦ ℕ) 0 (fun n r ↦ if n = 0 then N else
      if Odd n then r + ⌈C * Real.log (r : ℝ)⌉₊ else r ^ 2) n, rfl, rfl, fun ℓ hℓ ↦ ?_,
      fun ℓ hℓ1 hℓ ↦ ?_⟩
    · exact (ite_eq_right hℓ.pos.ne').trans (ite_eq_left hℓ)
    · exact (ite_eq_right (by omega)).trans (ite_eq_right (Nat.not_odd_iff_even.2 hℓ))
  have hstep (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (h : 2 ≤ t ℓ) : t ℓ < t (ℓ + 1) := by
    rcases Nat.even_or_odd ℓ with he | ho
    · rw [heven ℓ hℓ he]
      nlinarith
    · rw [hodd ℓ ho]
      have : 0 < ⌈C * Real.log (t ℓ : ℝ)⌉₊ :=
        Nat.ceil_pos.2 (mul_pos hC (Real.log_pos (by exact_mod_cast h)))
      omega
  have hge (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : N ≤ t ℓ := by
    induction ℓ, hℓ using Nat.le_induction with
    | base => exact ht1.ge
    | succ ℓ hℓ ih => exact ih.trans (hstep ℓ hℓ (hN2.trans ih)).le
  refine ⟨⟨t, ht0, strictMono_nat_of_lt_succ fun ℓ ↦ ?_, (le_max_left _ _).trans ht1.ge⟩,
    fun ℓ hℓ ↦ ?_, hodd, heven⟩
  · rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · rw [ht0, ht1]
      omega
    · exact hstep ℓ hℓ (hN2.trans (hge ℓ hℓ))
  · calc C + 2 ≤ (⌈C + 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ t ℓ := by exact_mod_cast (le_max_right _ _).trans (hge ℓ hℓ)

/-- [INC-P014, Corollary `cor:critical`] Let `C > 0`. On the grid of `exists_alternating_grid`,
`limsup_ℓ x_ℓ = 2`, `B_ℓ ≥ C log t_{ℓ-1}` for `ℓ ≥ 2`, and every learner batched on it and
consistent at its batch ends has `limsup_ℓ E_ν[N_a(t_ℓ)] / log t_{ℓ+2} ≥ 2 / 𝒦_a`. If this failed,
the counts would be `O(log t_{ℓ+2})`, and `skip_short_batches` at the even ranks `ℓ`, with
`q_ℓ = ℓ + 2`, would give `liminf E_ν[N_a(t_ℓ)] / log t_{ℓ+3} ≥ 1 / 𝒦_a`, where
`log t_{ℓ+3} = 2 log t_{ℓ+2}`. -/
theorem critical_batch_lengths {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {C : ℝ} (hC : 0 < C) :
    ∃ g : Grid (Fintype.card α),
      limsup (fun ℓ ↦ (g.ratio ℓ : EReal)) atTop = ((2 : ℝ) : EReal) ∧
      (∀ ℓ, 2 ≤ ℓ → C * Real.log (g.t (ℓ - 1)) ≤ (g.t ℓ : ℝ) - g.t (ℓ - 1)) ∧
      ∀ alg : Algorithm Unit α ℝ, IsBatched alg g →
        IsConsistentAtBatchEnds alg g (unitBandits α) →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
          ∀ c < 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
            ∃ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
              ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) := by
  obtain ⟨g, hge, hodd, heven⟩ := exists_alternating_grid (Fintype.card α) hC
  -- after an even rank the logarithm doubles; after an odd one it at most doubles
  have hlog_even (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h : Even ℓ) : g.logEnd (ℓ + 1) = 2 * g.logEnd ℓ := by
    rw [Grid.logEnd, heven ℓ h1 h, Nat.cast_pow, Real.log_pow, Nat.cast_two, Grid.logEnd]
  have hlen_odd (ℓ : ℕ) (h : Odd ℓ) :
      (g.t (ℓ + 1) : ℝ) - g.t ℓ < C * Real.log (g.t ℓ) + 1 := by
    rw [hodd ℓ h, Nat.cast_add, add_sub_cancel_left]
    exact Nat.ceil_lt_add_one (mul_nonneg hC.le (g.logEnd_nonneg ℓ))
  have hlog_le (ℓ : ℕ) (h1 : 1 ≤ ℓ) : g.logEnd (ℓ + 1) ≤ 2 * g.logEnd ℓ := by
    rcases Nat.even_or_odd ℓ with h | h
    · exact (hlog_even ℓ h1 h).le
    · have h2 : (g.t (ℓ + 1) : ℝ) ≤ (g.t ℓ : ℝ) ^ 2 := by
        linarith [hlen_odd ℓ h, mul_log_add_one_le hC (hge ℓ h1)]
      have h3 := Real.log_le_log (g.t_pos (by omega)) h2
      rwa [Real.log_pow, Nat.cast_two] at h3
  refine ⟨g, le_antisymm (limsup_le_of_le (by isBoundedDefault) ?_)
    (le_limsup_of_frequently_le (frequently_atTop.2 fun n ↦ ?_) (by isBoundedDefault)),
    fun ℓ hℓ ↦ ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ by omega)
    rw [EReal.coe_le_coe_iff, g.ratio_of_two_le hℓ, Nat.add_sub_cancel,
      div_le_iff₀ (g.logEnd_pos (by omega))]
    exact hlog_le m (by omega)
  · refine ⟨2 * (n + 1) + 1, by omega, ?_⟩
    rw [EReal.coe_le_coe_iff, g.ratio_of_two_le (by omega), Nat.add_sub_cancel,
      hlog_even _ (by omega) (even_two_mul _),
      mul_div_cancel_right₀ _ (g.logEnd_pos (by omega)).ne']
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ by omega)
    rw [Nat.add_sub_cancel]
    rcases Nat.even_or_odd m with h | h
    · rw [heven m (by omega) h, Nat.cast_pow]
      linarith [mul_log_add_one_le hC (hge m (by omega))]
    · rw [hodd m h, Nat.cast_add, add_sub_cancel_left]
      exact Nat.le_ceil _
  · intro alg hb hc ν _ hν a ha c hcd hne
    set u : ℕ → ℝ := fun ℓ ↦ ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν))
    have hle : ∀ᶠ ℓ in atTop, u ℓ ≤ c * g.logEnd (ℓ + 2) := by
      filter_upwards [hne] with ℓ hℓ
      exact (div_le_iff₀ (g.logEnd_pos (by omega))).1 (not_lt.1 hℓ)
    have hI : {ℓ : ℕ | 1 ≤ ℓ ∧ Even ℓ}.Infinite :=
      Set.infinite_of_forall_exists_gt fun n ↦
        ⟨2 * (n + 1), ⟨by omega, even_two_mul _⟩, by omega⟩
    have h := skip_short_batches hK g alg hb hc ν hν ha hI (fun _ h ↦ h.1) (q := fun ℓ ↦ ℓ + 2)
      (fun ℓ _ ↦ Nat.le_succ (ℓ + 1)) ⟨C + 1, ?_⟩
      ⟨c, ((tendsto_add_atTop_nat 1).eventually hle).mono fun _ h _ ↦ h⟩ (c / 2)
      (by rwa [div_lt_iff₀ two_pos, one_div_mul_eq_div])
    · obtain ⟨ℓ, ⟨h1, h2⟩, h3, h4⟩ := (((Nat.frequently_atTop_iff_infinite.2 hI).and_eventually
        (h.and hle))).exists
      have hL : 0 < g.logEnd (ℓ + 2) := g.logEnd_pos (by omega)
      have h5 := (lt_div_iff₀ (g.logEnd_pos (ℓ := ℓ + 2 + 1) (by omega))).1 (h3 ⟨h1, h2⟩)
      rw [hlog_even (ℓ + 2) (by omega) (h2.add even_two)] at h5
      change c / 2 * (2 * g.logEnd (ℓ + 2)) < u ℓ at h5
      linarith
    · filter_upwards [((g.tendsto_logEnd_atTop).comp
        (tendsto_add_atTop_nat 3)).eventually_ge_atTop 1] with ℓ hℓ hℓI
      have h1 := hlen_odd (ℓ + 1) hℓI.2.add_one
      have h2 : C * g.logEnd (ℓ + 1) ≤ C * g.logEnd (ℓ + 3) :=
        mul_le_mul_of_nonneg_left (g.logEnd_monotone (by omega)) hC.le
      change (1 : ℝ) ≤ g.logEnd (ℓ + 3) at hℓ
      change (g.t (ℓ + 2) : ℝ) - g.t (ℓ + 1) ≤ (C + 1) * g.logEnd (ℓ + 3)
      change (g.t (ℓ + 2) : ℝ) - g.t (ℓ + 1) < C * g.logEnd (ℓ + 1) + 1 at h1
      linarith

end Incognita.P014
