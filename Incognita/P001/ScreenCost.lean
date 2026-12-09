/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.ScreenCore
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # P001, `lem:u-cost`: the cost of the screening, whatever the gaps

The proof of the frozen statement `Incognita.Statements.P001.screen_cost`, for a fixed realization
`x` of the reward table, following the paper's proof:

* the basic bound `|μ̂_k(n) - μ_k| ≤ ρ_n + D_k` for `n ∈ [N]` (`(eq:u-basic)`,
  `abs_mean_sub_le_radius_add_excess`);
* `lem:u-survive`(iii), `Δ_k ≤ 4ρ_n + 4D` for a survivor `k ∈ S_n` (`gap_le_of_mem_active`). The
  paper follows the successive eliminators of an optimal arm; here the same argument is the
  invariant `∃ b ∈ S_n, μ_b + D_b ≥ μ* - 2 ∑_{j ∉ S_n} D_j` (`exists_mem_active_ge`), proved by
  induction on `n`: when `b` is eliminated at cycle `n + 1`, the arm of largest empirical mean
  survives and is better than `b` up to `D_b + D_i`, and `b` joins the eliminated arms;
* Steps 2–3: an arm with `ρ_n > Δ/8` has `Δ n ≤ 16 σ_p √(A N)` (`mul_le_of_lt_radius`), from
  `(A + 2 log t)² ≤ 2 A t` for `t ≥ 2A`, `A ≥ 8` (`add_two_mul_log_sq_le`, the paper's fact
  `min(x, (A + 4 log_+ x)/x) ≤ √(2A)` with `t = x²`); the bound is applied to each cycle `n` that
  `k` survives instead of to the largest one, `n̄(Δ/8)`, so the monotonicity of `ρ` is not used.

## Main statements

* `Incognita.P001.screen_cost` [INC-P001, Lemma `lem:u-cost`].
-/

@[expose] public section

open Finset

namespace Incognita.P001

open Incognita.StochasticBandits.ScreenCore

section Survivors

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `(eq:u-basic)` of [INC-P001, Appendix `sec:app-u-screen`]: `|μ̂(n) - μ| ≤ ρ_n + D'` for every
cycle `n ∈ [N]`. -/
lemma abs_mean_sub_le_radius_add_excess (σp A : ℝ) {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (μ : ℝ) (x : ℕ → ℝ) :
    |(∑ i ∈ range n, x i) / (n : ℝ) - μ| ≤ radius σp A N n + excess σp A N μ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  have hb : BddAbove (Set.range fun j : Fin N ↦
      max (|(∑ i ∈ range (j + 1), x i) / (j + 1 : ℕ) - μ| - radius σp A N (j + 1)) 0) :=
    (Set.finite_range _).bddAbove
  have := (le_max_left _ _).trans (le_ciSup hb ⟨m, hnN⟩)
  simp only at this
  unfold excess
  linarith

lemma radius_nonneg {σp : ℝ} (hσp : 0 ≤ σp) (A : ℝ) (N n : ℕ) : 0 ≤ radius σp A N n :=
  mul_nonneg hσp (Real.sqrt_nonneg _)

variable [Nonempty α]

/-- The invariant behind [INC-P001, Lemma `lem:u-survive`(ii)]: after `n ≤ N` cycles some active
arm `b` has `μ_b + D_b ≥ μ* - 2 ∑_{j ∉ S_n} D_j`. -/
lemma exists_mem_active_ge {σp : ℝ} (hσp : 0 ≤ σp) (A : ℝ) (N : ℕ) (x : α → ℕ → ℝ)
    (μ : α → ℝ) (n : ℕ) (hn : n ≤ N) :
    ∃ b ∈ active σp A N x n, (⨆ i, μ i) -
        2 * ∑ j ∈ univ \ active σp A N x n, excess σp A N (μ j) (x j) ≤
      μ b + excess σp A N (μ b) (x b) := by
  have hD0 : ∀ j, 0 ≤ excess σp A N (μ j) (x j) := fun j ↦ excess_nonneg _ _ _ _ _
  induction n with
  | zero =>
    obtain ⟨b, -, hb⟩ := exists_max_image univ μ univ_nonempty
    refine ⟨b, mem_univ _, ?_⟩
    simp only [active_zero, sdiff_self, bot_eq_empty, sum_empty, mul_zero, sub_zero]
    have := ciSup_le fun i ↦ hb i (mem_univ i)
    linarith [hD0 b]
  | succ n ih =>
    obtain ⟨b, hbS, hb⟩ := ih (by omega)
    set S := active σp A N x n
    have hsub : univ \ S ⊆ univ \ active σp A N x (n + 1) :=
      sdiff_subset_sdiff subset_rfl (active_succ_subset _ _ _ _ _)
    by_cases hb1 : b ∈ active σp A N x (n + 1)
    · refine ⟨b, hb1, le_trans ?_ hb⟩
      have := sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hD0 j
      linarith
    -- `b` is eliminated: the arm `i` of largest empirical mean survives.
    set m : α → ℝ := fun k ↦ (∑ j ∈ range (n + 1), x k j) / ((n + 1 : ℕ) : ℝ)
    set ρ := radius σp A N (n + 1)
    have hρ : 0 ≤ ρ := radius_nonneg hσp _ _ _
    obtain ⟨i, hiS, hi⟩ := exists_max_image S m ⟨b, hbS⟩
    have hi1 : i ∈ active σp A N x (n + 1) := by
      simp only [active, mem_filter]
      exact ⟨hiS, fun j hj ↦ by have := hi j hj; simp only [m] at this; linarith⟩
    have hbe : m i - ρ > m b + ρ := by
      simp only [active, mem_filter] at hb1
      push Not at hb1
      obtain ⟨j, hj, hlt⟩ := hb1 hbS
      have := hi j hj
      simp only [m] at this ⊢
      linarith
    have hbas : ∀ k, |m k - μ k| ≤ ρ + excess σp A N (μ k) (x k) := fun k ↦
      abs_mean_sub_le_radius_add_excess σp A (n := n + 1) (by omega) hn (μ k) (x k)
    have h1 := (abs_le.1 (hbas i)).2
    have h2 := (abs_le.1 (hbas b)).1
    have hins : insert b (univ \ S) ⊆ univ \ active σp A N x (n + 1) := by
      refine insert_subset ?_ hsub
      simp [hb1]
    have hsum := sum_le_sum_of_subset_of_nonneg hins fun j _ _ ↦ hD0 j
    rw [sum_insert (by simp [hbS])] at hsum
    refine ⟨i, hi1, ?_⟩
    linarith

omit [DecidableEq α] in
/-- [INC-P001, Lemma `lem:u-survive`(iii)]: for `n ∈ [N]` and a survivor `k ∈ S_n` of cycle `n`,
`Δ_k ≤ 4ρ_n + 4D`. -/
lemma gap_le_of_mem_active {σp : ℝ} (hσp : 0 ≤ σp) (A : ℝ) (N : ℕ) (x : α → ℕ → ℝ)
    (μ : α → ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) {k : α} (hk : k ∈ active σp A N x n) :
    (⨆ i, μ i) - μ k ≤
      4 * radius σp A N n + 4 * ∑ j, excess σp A N (μ j) (x j) := by
  classical
  set D : α → ℝ := fun j ↦ excess σp A N (μ j) (x j) with hD
  have hD0 : ∀ j, 0 ≤ D j := fun j ↦ excess_nonneg _ _ _ _ _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  obtain ⟨b, hbS, hb⟩ := exists_mem_active_ge hσp A N x μ m (by omega)
  set mh : α → ℝ := fun j ↦ (∑ i ∈ range (m + 1), x j i) / ((m + 1 : ℕ) : ℝ)
  set ρ := radius σp A N (m + 1)
  simp only [active, mem_filter] at hk
  have hkb : mh b - ρ ≤ mh k + ρ := hk.2 b hbS
  have hbas : ∀ j, |mh j - μ j| ≤ ρ + D j := fun j ↦
    abs_mean_sub_le_radius_add_excess σp A (n := m + 1) (by omega) hnN (μ j) (x j)
  have h1 := (abs_le.1 (hbas k)).2
  have h2 := (abs_le.1 (hbas b)).1
  have hins := sum_le_sum_of_subset_of_nonneg (subset_univ (insert b (univ \ active σp A N x m)))
    fun j _ _ ↦ hD0 j
  rw [sum_insert (by simp [hbS])] at hins
  have hk' : D k ≤ ∑ j, D j := single_le_sum (fun j _ ↦ hD0 j) (mem_univ k)
  have hρ : 0 ≤ ρ := radius_nonneg hσp A N (m + 1)
  have hb' : (⨆ i, μ i) - 2 * ∑ j ∈ univ \ active σp A N x m, D j ≤ μ b + D b := hb
  have hD1 : 0 ≤ ∑ j, D j := sum_nonneg fun j _ ↦ hD0 j
  linarith

end Survivors

/-- The fact of Step 3 of the proof of [INC-P001, Lemma `lem:u-cost`], squared, with `t = x²`:
`(A + 2 log t)² ≤ 2 A t` for `A ≥ 8` and `t ≥ 2A`. -/
lemma add_two_mul_log_sq_le {A t : ℝ} (hA : 8 ≤ A) (ht : 2 * A ≤ t) :
    (A + 2 * Real.log t) ^ 2 ≤ 2 * A * t := by
  set x := √t
  set s := √(2 * A)
  have ht0 : 0 ≤ t := by linarith
  have hx2 : x ^ 2 = t := Real.sq_sqrt ht0
  have hs2 : s ^ 2 = 2 * A := Real.sq_sqrt (by linarith)
  have hs4 : 4 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hxs : s ≤ x := Real.sqrt_le_sqrt ht
  have hx0 : 0 < x := by linarith
  have hlog : Real.log t = 2 * Real.log x := by
    rw [← hx2, Real.log_pow]; push_cast; ring
  -- `log x ≤ log 4 + x/4 - 1` and `log 4 < 1.3863`.
  have hl1 : Real.log (x / 4) ≤ x / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hx0.ne' (by norm_num)] at hl1
  have hl4 : Real.log 4 < 1.3863 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have key : A + 4 * Real.log x ≤ s * x := by nlinarith
  rw [hlog, show 2 * A * t = (s * x) ^ 2 by rw [mul_pow, hs2, hx2]]
  exact pow_le_pow_left₀ (by nlinarith) (by linarith) 2

/-- Steps 2–3 of the proof of [INC-P001, Lemma `lem:u-cost`]: a cycle `n ∈ [N]` with
`ρ_n > Δ/8` has `Δ n ≤ 16 σ_p √(A N)`, for `A ≥ 8`, `Δ > 0`, `σ_p > 0`. -/
lemma mul_le_of_lt_radius {σp A Δ : ℝ} (hσp : 0 < σp) (hA : 8 ≤ A) {N n : ℕ} (hn1 : 1 ≤ n)
    (hnN : n ≤ N) (hΔ : 0 < Δ) (h : Δ / 8 < radius σp A N n) :
    Δ * n ≤ 16 * σp * √(A * N) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hNn : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hN0 : (0 : ℝ) < N := by linarith
  have hσ2 : 0 < σp ^ 2 := by positivity
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  obtain ⟨L, hLdef⟩ : ∃ L, L = A + 2 * Real.log (N / n) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    have : 0 ≤ Real.log (N / n) := Real.log_nonneg (by rw [le_div_iff₀ hn0]; linarith)
    linarith
  -- `ρ_n > Δ/8` is `Δ² n < 128 σ_p² L`.
  have hρ : Δ ^ 2 * n < 128 * σp ^ 2 * L := by
    have h2 : (Δ / 8) ^ 2 < radius σp A N n ^ 2 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
    rw [radius, mul_pow, Real.sq_sqrt (by rw [← hLdef]; positivity), ← hLdef,
      show σp ^ 2 * (2 / n * L) = (2 * σp ^ 2 * L) / n by ring, lt_div_iff₀ hn0] at h2
    have : Δ ^ 2 * n = 64 * ((Δ / 8) ^ 2 * n) := by ring
    linarith
  -- It suffices to bound the square, times `Δ²`.
  rw [show 16 * σp * √(A * N) = √(256 * σp ^ 2 * A * N) by
    rw [show 256 * σp ^ 2 * A * N = (16 * σp) ^ 2 * (A * N) by ring,
      Real.sqrt_mul' _ (by positivity : (0 : ℝ) ≤ A * N), Real.sqrt_sq (by positivity)]]
  refine Real.le_sqrt_of_sq_le ?_
  obtain ⟨t, htdef⟩ : ∃ t, t = N * Δ ^ 2 / (128 * σp ^ 2) := ⟨_, rfl⟩
  have htN : N * Δ ^ 2 = 128 * σp ^ 2 * t := by rw [htdef]; field_simp
  refine le_of_mul_le_mul_right ?_ hΔ2
  rw [show (Δ * n) ^ 2 * Δ ^ 2 = (Δ ^ 2 * n) ^ 2 by ring,
    show 256 * σp ^ 2 * A * N * Δ ^ 2 = (128 * σp ^ 2) * (256 * σp ^ 2 * A * t) by
      rw [mul_assoc (256 * σp ^ 2 * A), htN]; ring]
  have hc0 : 0 ≤ 128 * σp ^ 2 := by positivity
  rcases le_or_gt t (2 * A) with ht | ht
  · -- `N Δ² ≤ 256 σ_p² A`: bound `n` by `N`.
    calc (Δ ^ 2 * n) ^ 2 ≤ (Δ ^ 2 * N) ^ 2 := pow_le_pow_left₀ (by positivity) (by gcongr) 2
      _ = (128 * σp ^ 2) * (Δ ^ 2 * N * t) := by
          rw [show Δ ^ 2 * (N : ℝ) = 128 * σp ^ 2 * t by rw [mul_comm]; exact htN]; ring
      _ ≤ (128 * σp ^ 2) * (256 * σp ^ 2 * A * t) := by
          refine mul_le_mul_of_nonneg_left ?_ hc0
          have ht0 : 0 ≤ t := by rw [htdef]; positivity
          rw [show Δ ^ 2 * (N : ℝ) = 128 * σp ^ 2 * t by rw [mul_comm]; exact htN]
          nlinarith [mul_nonneg (mul_nonneg hc0 ht0) (sub_nonneg.2 ht)]
  rcases le_or_gt (Δ ^ 2 * n) (128 * σp ^ 2) with hc | hc
  · -- `n ≤ c = 128 σ_p² / Δ²`.
    calc (Δ ^ 2 * n) ^ 2 ≤ (128 * σp ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
      _ = (128 * σp ^ 2) * (128 * σp ^ 2 * 1) := by ring
      _ ≤ (128 * σp ^ 2) * (128 * σp ^ 2 * (2 * A * t)) := by
          gcongr
          nlinarith
      _ = (128 * σp ^ 2) * (256 * σp ^ 2 * A * t) := by ring
  · -- `n > c`: `log (N/n) ≤ log t`, then the fact.
    have hlog : Real.log (N / n) ≤ Real.log t := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hn0, htdef, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hfact := add_two_mul_log_sq_le hA ht.le
    have hL : L ≤ A + 2 * Real.log t := by rw [hLdef]; linarith
    calc (Δ ^ 2 * n) ^ 2 ≤ (128 * σp ^ 2 * (A + 2 * Real.log t)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hρ.le.trans (by gcongr)) 2
      _ = (128 * σp ^ 2) * (128 * σp ^ 2 * (A + 2 * Real.log t) ^ 2) := by ring
      _ ≤ (128 * σp ^ 2) * (128 * σp ^ 2 * (2 * A * t)) := by gcongr
      _ = (128 * σp ^ 2) * (256 * σp ^ 2 * A * t) := by ring

/-- [INC-P001, Lemma `lem:u-cost`] Setting of Appendix `sec:app-u-screen`: `ν ∈ 𝒞(a,b,σ̄,σ_p)^K`
with means `μ_k`, `Δ_k := max_i μ_i - μ_k`, `N ≥ 1`, Stage 1 of Screen-Core run on the reward
table, `D_k := max_{1 ≤ n ≤ N} (|μ̂_k(n) - μ_k| - ρ_n)_+`, `D := ∑_k D_k`. Assume `A ≥ 8` and fix
any realization of the reward table. Let `n_k` be the number of pulls of arm `k` in Stage 1.
Then, for every `k ∈ [K]`, `Δ_k n_k ≤ (b - a) + 16 σ_p √(A N) + 8 N D`. -/
theorem screen_cost
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (a b σbar σp : ℝ) (hab : a < b) (hσbar : 0 < σbar) (hσp : σbar ≤ σp)
    (ν : α → MeasureTheory.Measure ℝ)
    (hν : ∀ k, ν k ∈ Incognita.StochasticBandits.subGaussClass a b σbar σp)
    (μ : α → ℝ) (hμ : ∀ k, μ k = ∫ y, y ∂(ν k)) (A : ℝ) (hA : 8 ≤ A) (N : ℕ) (hN : 1 ≤ N)
    (x : α → ℕ → ℝ) (k : α) :
    ((⨆ i, μ i) - μ k) * Incognita.StochasticBandits.ScreenCore.pulls σp A N x k ≤
      (b - a) + 16 * σp * √(A * N) +
        8 * N * ∑ j, Incognita.StochasticBandits.ScreenCore.excess σp A N (μ j) (x j) := by
  have hσp0 : 0 < σp := hσbar.trans_le hσp
  set D := ∑ j, excess σp A N (μ j) (x j)
  have hD0 : 0 ≤ D := sum_nonneg fun j _ ↦ excess_nonneg _ _ _ _ _
  have hmem : ∀ j, μ j ∈ Set.Icc a b := fun j ↦ hμ j ▸ (hν j).2.1
  have hbdd : BddAbove (Set.range μ) := (Set.finite_range μ).bddAbove
  set Δ := (⨆ i, μ i) - μ k
  have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (le_ciSup hbdd k)
  have hΔab : Δ ≤ b - a := by
    have : (⨆ i, μ i) ≤ b := ciSup_le fun i ↦ (hmem i).2
    linarith [(hmem k).1]
  have hpN : (pulls σp A N x k : ℝ) ≤ N := by
    exact_mod_cast (card_filter_le _ _).trans (card_range N).le
  have hR0 : 0 ≤ 16 * σp * √(A * N) := by positivity
  rcases le_or_gt Δ (8 * D) with hc | hc
  · -- `Δ_k ≤ 8D`: at most `N` pulls.
    have : Δ * pulls σp A N x k ≤ 8 * D * N :=
      mul_le_mul hc hpN (Nat.cast_nonneg _) (by positivity)
    nlinarith
  -- `Δ_k > 8D`: each cycle `n ≥ 1` that `k` survives has `ρ_n > Δ_k / 8`.
  have hΔ : 0 < Δ := by linarith
  set R := 16 * σp * √(A * N)
  have hsub : (range N).filter (fun n ↦ k ∈ active σp A N x n) ⊆ range (⌊R / Δ⌋₊ + 1) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    rw [mem_range, Nat.lt_succ_iff]
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · exact Nat.zero_le _
    have hgap := gap_le_of_mem_active hσp0.le A N x μ hn1 hn.1.le hn.2
    have hρ : Δ / 8 < radius σp A N n := by linarith
    have := mul_le_of_lt_radius hσp0 hA hn1 hn.1.le hΔ hρ
    exact Nat.le_floor (by rw [le_div_iff₀ hΔ]; linarith)
  have hp : (pulls σp A N x k : ℝ) ≤ ⌊R / Δ⌋₊ + 1 := by
    have := card_le_card hsub
    rw [card_range] at this
    exact_mod_cast this
  have hfl : Δ * (⌊R / Δ⌋₊ : ℝ) ≤ R := by
    have := Nat.floor_le (div_nonneg hR0 hΔ.le)
    rw [le_div_iff₀ hΔ] at this
    linarith
  calc Δ * pulls σp A N x k ≤ Δ * (⌊R / Δ⌋₊ + 1) := mul_le_mul_of_nonneg_left hp hΔ0
    _ ≤ (b - a) + R + 8 * N * D := by nlinarith

end Incognita.P001
