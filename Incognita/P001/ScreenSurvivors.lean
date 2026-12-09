/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.ScreenCost

/-! # P001, `lem:u-survive`: the survivors of the screening

The proof of the frozen statement `Incognita.Statements.P001.screen_survivors`, for a fixed
realization `x` of the reward table, as in the paper, from the basic bound
`|μ̂_k(n) - μ_k| ≤ ρ_n + D_k` (`abs_mean_sub_le_radius_add_excess`, `(eq:u-basic)`):

* (i) the arm `i_n` of largest empirical mean passes the test of cycle `n`, and an eliminated arm
  `k` has `μ̂_{i_n}(n) - μ̂_k(n) > 2ρ_n` (`eliminated_lt`);
* (ii) from the invariant `exists_mem_active_ge` of `lem:u-cost` (the paper's chain of
  eliminators), since the excess of the arm it gives is not among the eliminated arms;
* (iii) is `gap_le_of_mem_active` (proved for `lem:u-cost`);
* (iv) two survivors of cycle `N` have `μ̂_i(N) - μ̂_j(N) ≤ 2ρ_N` by the test of cycle `N`.

The hypotheses on the laws `ν` are not used (the lemma is about any realization of the table),
nor `A > 0`; only `σ_p ≥ 0`.

## Main statements

* `Incognita.P001.screen_survivors` [INC-P001, Lemma `lem:u-survive`].
-/

@[expose] public section

open Finset

namespace Incognita.P001

open Incognita.StochasticBandits.ScreenCore

section Survivors

variable {α : Type*} [Fintype α]

/-- The test of cycle `n + 1`, read on two arms of `S_{n+1}`: `μ̂_i(n+1) - μ̂_j(n+1) ≤ 2ρ_{n+1}`.
-/
lemma mean_sub_le_of_mem_active {σp A : ℝ} {N : ℕ} {x : α → ℕ → ℝ} {n : ℕ} {i j : α}
    (hi : i ∈ active σp A N x (n + 1)) (hj : j ∈ active σp A N x (n + 1)) :
    (∑ l ∈ range (n + 1), x i l) / (n + 1 : ℕ) - (∑ l ∈ range (n + 1), x j l) / (n + 1 : ℕ) ≤
      2 * radius σp A N (n + 1) := by
  simp only [active, mem_filter] at hi hj
  linarith [hj.2 i hi.1]

/-- [INC-P001, Lemma `lem:u-survive`(i)], the eliminated arms: if `i` has the largest empirical
mean in `S_n` and `k ∈ S_n` is eliminated at cycle `n + 1 ≤ N`, then
`μ_k - D_k - D_i < μ_i`. -/
lemma eliminated_lt {σp : ℝ} (A : ℝ) {N : ℕ} {x : α → ℕ → ℝ} (μ : α → ℝ) {n : ℕ} (hn : n < N)
    {i k : α} (hmax : ∀ j ∈ active σp A N x n,
      (∑ l ∈ range (n + 1), x j l) / (n + 1 : ℕ) ≤ (∑ l ∈ range (n + 1), x i l) / (n + 1 : ℕ))
    (hk : k ∈ active σp A N x n) (hk1 : k ∉ active σp A N x (n + 1)) :
    μ k - excess σp A N (μ k) (x k) - excess σp A N (μ i) (x i) < μ i := by
  simp only [active, mem_filter, hk, true_and, not_forall, not_le] at hk1
  obtain ⟨j, hj, hlt⟩ := hk1
  have hji := hmax j hj
  have h1 := (abs_le.1 (abs_mean_sub_le_radius_add_excess σp A (n := n + 1) (by omega) hn
    (μ i) (x i))).2
  have h2 := (abs_le.1 (abs_mean_sub_le_radius_add_excess σp A (n := n + 1) (by omega) hn
    (μ k) (x k))).1
  push_cast at h1 h2 hji hlt ⊢
  linarith

end Survivors

/-- [INC-P001, Lemma `lem:u-survive`] Stage 1 of Screen-Core on any realization of the reward
table: (i) the arm of largest empirical mean survives each cycle, and is better than each
eliminated arm `k` up to `D_k + D_{i_n}`; (ii) some arm of `S_n` is `2D`-optimal; (iii) the gap of
a survivor of cycle `n` is at most `4ρ_n + 4D`; (iv) the survivors of cycle `N` are within
`4ρ_N + 2D`, and the reference mean is within `ρ_N + D` of the mean of its arm. The hypotheses
`a < b`, on the laws `ν`, on the means `μ`, `A > 0` and the tie-breaking by the smallest index are
not used. -/
theorem screen_survivors
    {α : Type*} [Fintype α] [Nontrivial α] [LinearOrder α]
    (a b σbar σp : ℝ) (_hab : a < b) (hσbar : 0 < σbar) (hσp : σbar ≤ σp)
    (ν : α → MeasureTheory.Measure ℝ)
    (_hν : ∀ k, ν k ∈ Incognita.StochasticBandits.subGaussClass a b σbar σp)
    (μ : α → ℝ) (_hμ : ∀ k, μ k = ∫ y, y ∂(ν k)) (A : ℝ) (_hA : 0 < A) (N : ℕ) (hN : 1 ≤ N)
    (x : α → ℕ → ℝ) :
    -- (i)
    (∀ n < N, ∀ i, i ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x n →
      (∀ j ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x n,
        (∑ l ∈ Finset.range (n + 1), x j l) / (n + 1 : ℕ) ≤
          (∑ l ∈ Finset.range (n + 1), x i l) / (n + 1 : ℕ)) →
      (∀ j ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x n,
        (∑ l ∈ Finset.range (n + 1), x j l) / (n + 1 : ℕ) =
          (∑ l ∈ Finset.range (n + 1), x i l) / (n + 1 : ℕ) → i ≤ j) →
      i ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x (n + 1) ∧
      ∀ k ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x n,
        k ∉ Incognita.StochasticBandits.ScreenCore.active σp A N x (n + 1) →
        μ k - Incognita.StochasticBandits.ScreenCore.excess σp A N (μ k) (x k) -
          Incognita.StochasticBandits.ScreenCore.excess σp A N (μ i) (x i) < μ i) ∧
    -- (ii)
    (∀ n ≤ N, ∃ i ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x n,
      (⨆ k, μ k) - 2 * ∑ k, Incognita.StochasticBandits.ScreenCore.excess σp A N (μ k) (x k) ≤
        μ i) ∧
    -- (iii)
    (∀ n, 1 ≤ n → n ≤ N → ∀ k ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x n,
      (⨆ j, μ j) - μ k ≤ 4 * Incognita.StochasticBandits.ScreenCore.radius σp A N n +
        4 * ∑ j, Incognita.StochasticBandits.ScreenCore.excess σp A N (μ j) (x j)) ∧
    -- (iv)
    (∀ i ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x N,
      ∀ j ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x N,
        μ i - μ j ≤ 4 * Incognita.StochasticBandits.ScreenCore.radius σp A N N +
          2 * ∑ k, Incognita.StochasticBandits.ScreenCore.excess σp A N (μ k) (x k)) ∧
    (∀ i₀ ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x N,
      (∀ j ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x N,
        (∑ l ∈ Finset.range N, x j l) / N ≤ (∑ l ∈ Finset.range N, x i₀ l) / N) →
      (∀ j ∈ Incognita.StochasticBandits.ScreenCore.active σp A N x N,
        (∑ l ∈ Finset.range N, x j l) / N = (∑ l ∈ Finset.range N, x i₀ l) / N → i₀ ≤ j) →
      |(∑ l ∈ Finset.range N, x i₀ l) / N - μ i₀| ≤
        Incognita.StochasticBandits.ScreenCore.radius σp A N N +
          ∑ k, Incognita.StochasticBandits.ScreenCore.excess σp A N (μ k) (x k)) := by
  have hσp0 : 0 ≤ σp := hσbar.le.trans hσp
  set D : α → ℝ := fun k ↦ excess σp A N (μ k) (x k) with hD
  have hD0 : ∀ k, 0 ≤ D k := fun k ↦ excess_nonneg _ _ _ _ _
  have hDle : ∀ k, D k ≤ ∑ j, D j := fun k ↦ single_le_sum (fun j _ ↦ hD0 j) (mem_univ k)
  refine ⟨fun n hn i hi hmax _ ↦ ⟨?_, fun k hk hk1 ↦ eliminated_lt A μ hn hmax hk hk1⟩,
    fun n hn ↦ ?_, fun n hn1 hnN k hk ↦ gap_le_of_mem_active hσp0 A N x μ hn1 hnN hk,
    fun i hi j hj ↦ ?_, fun i₀ hi₀ _ _ ↦ ?_⟩
  · -- (i): `i` passes the test of cycle `n + 1`.
    have hρ := radius_nonneg hσp0 A N (n + 1)
    simp only [active, mem_filter]
    exact ⟨hi, fun j hj ↦ by linarith [hmax j hj]⟩
  · -- (ii): from the invariant of `lem:u-cost`.
    classical
    obtain ⟨i, hiS, hle⟩ := exists_mem_active_ge hσp0 A N x μ n hn
    refine ⟨i, hiS, ?_⟩
    have hins := sum_le_sum_of_subset_of_nonneg
      (subset_univ (insert i (univ \ active σp A N x n))) fun j _ _ ↦ hD0 j
    rw [sum_insert (by simp [hiS])] at hins
    have hle' : (⨆ k, μ k) - 2 * ∑ j ∈ univ \ active σp A N x n, D j ≤ μ i + D i := hle
    linarith [hD0 i]
  · -- (iv): two survivors of cycle `N`.
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have hm := mean_sub_le_of_mem_active hi hj
    have h1 := (abs_le.1 (abs_mean_sub_le_radius_add_excess σp A (n := m + 1) hN le_rfl
      (μ i) (x i))).1
    have h2 := (abs_le.1 (abs_mean_sub_le_radius_add_excess σp A (n := m + 1) hN le_rfl
      (μ j) (x j))).2
    have hi' : D i ≤ ∑ k, D k := hDle i
    have hj' : D j ≤ ∑ k, D k := hDle j
    simp only [hD] at hi' hj'
    linarith
  · -- (iv): the reference mean.
    exact (abs_mean_sub_le_radius_add_excess σp A hN le_rfl (μ i₀) (x i₀)).trans
      (by linarith [hDle i₀])

end Incognita.P001
