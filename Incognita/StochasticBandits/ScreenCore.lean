/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-! # The screening stage of Screen-Core

Stage 1 of the policy `Screen-Core(δ, A, π°)` [INC-P001, Definition `def:sc`], as a deterministic
function of a realization of the reward table, and the deviation `D` of [INC-P001, Appendix
`sec:app-u-screen`]. The paper's lemmas on the screening (`lem:u-survive`, `lem:u-cost`) are about
a fixed realization of the table; `lem:u-dev` is about the excess `D'` of one arm.

The reward table is `x : α → ℕ → ℝ`, `x k i` the `(i + 1)`-th reward of arm `k` (0-based: the
paper's `X_{k, i+1}`). The number of cycles `N = ⌊δT/K⌋` is an argument `N : ℕ`; the empirical mean
of the first `n` rewards of arm `k` is `(∑ i ∈ range n, x k i) / n`, the paper's `μ̂_k(n)`.

## Main definitions

* `radius σp A N n`: the radius `ρ_n = σ_p √((2/n)(A + 2 log(N/n)))`.
* `excess σp A N μ x`: `max_{1 ≤ n ≤ N} (|μ̂(n) - μ| - ρ_n)_+` for the sequence `x` of mean `μ`:
  `D'` of Lemma `lem:u-dev`, and `D_k` for the row `x k` of the table and the mean `μ_k`.
* `active σp A N x n`: the active set `S_n` after cycle `n` (`S_0` is all the arms).
* `pulls σp A N x k`: the number `n_k` of pulls of arm `k` in Stage 1, one per cycle `n ∈ [N]`
  with `k ∈ S_{n-1}`.

## Main statements (checks)

* `active_zero`, `active_of_const`, `pulls_of_const`, `excess_const` (known cases: `S_0 = [K]`;
  equal rewards eliminate no arm, each arm is pulled `N` times; a constant sequence equal to its
  mean has excess `0`).
* `excess_pos_of_lt`, `not_mem_active_one` (exclusions: a large first deviation gives a positive
  excess; a much worse arm is eliminated in the first cycle).
-/

@[expose] public section

open Finset

namespace Incognita.StochasticBandits.ScreenCore

/-- The **radius** `ρ_n = σ_p √((2/n)(A + 2 log(N/n)))` of cycle `n ∈ [N]` of Screen-Core
[INC-P001, Definition `def:sc`]. Defined for every `n`; the statements use `1 ≤ n ≤ N`, where
`A + 2 log(N/n) ≥ A > 0`. -/
noncomputable def radius (σp A : ℝ) (N n : ℕ) : ℝ :=
  σp * √((2 / n) * (A + 2 * Real.log (N / n)))

/-- The **excess** of the empirical means of a sequence `x` of mean `μ` over the radii,
`max_{1 ≤ n ≤ N} (|μ̂(n) - μ| - ρ_n)_+`, where `μ̂(n) = (x_0 + ⋯ + x_{n-1}) / n` [INC-P001,
Appendix `sec:app-u-screen` and Lemma `lem:u-dev`]: the paper's `D'` for a sequence, and `D_k`
for the row `x k` of the reward table and the mean `μ_k`. The maximum is a real `iSup` over
`n ∈ Fin N` (the cycle `n + 1`); it is `0` when `N = 0`. -/
noncomputable def excess (σp A : ℝ) (N : ℕ) (μ : ℝ) (x : ℕ → ℝ) : ℝ :=
  ⨆ n : Fin N, max (|(∑ i ∈ range (n + 1), x i) / (n + 1 : ℕ) - μ| - radius σp A N (n + 1)) 0

variable {α : Type*} [Fintype α]

/-- The **active sets** `S_n` of Stage 1 of Screen-Core [INC-P001, Definition `def:sc`], for the
reward table `x`: `S_0` is all the arms, and in cycle `n + 1` each arm of `S_n` is pulled once
(its `(n + 1)`-th reward) and kept iff `μ̂_k(n+1) + ρ_{n+1} ≥ max_{i ∈ S_n} μ̂_i(n+1) - ρ_{n+1}`,
written as `μ̂_i(n+1) - ρ_{n+1} ≤ μ̂_k(n+1) + ρ_{n+1}` for every `i ∈ S_n` (the same condition, with
no maximum of a possibly empty set). -/
noncomputable def active (σp A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) : ℕ → Finset α
  | 0 => univ
  | n + 1 => (active σp A N x n).filter fun k ↦
      ∀ i ∈ active σp A N x n,
        (∑ j ∈ range (n + 1), x i j) / (n + 1 : ℕ) - radius σp A N (n + 1) ≤
          (∑ j ∈ range (n + 1), x k j) / (n + 1 : ℕ) + radius σp A N (n + 1)

/-- The number `n_k` of **pulls of arm `k` in Stage 1** of Screen-Core [INC-P001, Appendix
`sec:app-u-setting`]: one pull in each cycle `n ∈ [N]` such that `k ∈ S_{n-1}`, that is the number
of `n ∈ {0, …, N - 1}` with `k ∈ S_n`. -/
noncomputable def pulls [DecidableEq α] (σp A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) (k : α) : ℕ :=
  ((range N).filter fun n ↦ k ∈ active σp A N x n).card

/-- **Known case**: `S_0` is the set of all the arms. -/
lemma active_zero (σp A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) : active σp A N x 0 = univ := rfl

/-- The active sets are nested: `S_{n+1} ⊆ S_n`. -/
lemma active_succ_subset (σp A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) (n : ℕ) :
    active σp A N x (n + 1) ⊆ active σp A N x n := by
  intro k hk
  rw [active, mem_filter] at hk
  exact hk.1

/-- **Known case**: when all the arms have the same rewards, no arm is ever eliminated (for
nonnegative radii, which holds for `σ_p ≥ 0`). -/
lemma active_of_const {σp A : ℝ} (hσp : 0 ≤ σp) (N : ℕ) (y : ℕ → ℝ) (n : ℕ) :
    active σp A N (fun _ : α ↦ y) n = univ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr : 0 ≤ radius σp A N (n + 1) := mul_nonneg hσp (Real.sqrt_nonneg _)
    rw [active, ih]
    ext k
    simp only [mem_filter, mem_univ, true_and, iff_true]
    intro i _
    linarith

/-- **Known case**: when no arm is eliminated, each arm is pulled once per cycle, `n_k = N`. -/
lemma pulls_of_const [DecidableEq α] {σp A : ℝ} (hσp : 0 ≤ σp) (N : ℕ) (y : ℕ → ℝ) (k : α) :
    pulls σp A N (fun _ ↦ y) k = N := by
  simp [pulls, active_of_const hσp]

/-- The excess is nonnegative (a maximum of positive parts, `0` for `N = 0`). -/
lemma excess_nonneg (σp A : ℝ) (N : ℕ) (μ : ℝ) (x : ℕ → ℝ) : 0 ≤ excess σp A N μ x := by
  rcases isEmpty_or_nonempty (Fin N) with h | h
  · simp [excess]
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, Fin.pos_iff_nonempty.mpr h⟩
      (le_max_right _ _)

/-- **Known case**: a constant sequence equal to its mean has excess `0` (for nonnegative radii,
which holds for `σ_p ≥ 0`). -/
lemma excess_const {σp A : ℝ} (hσp : 0 ≤ σp) (N : ℕ) (μ : ℝ) :
    excess σp A N μ (fun _ ↦ μ) = 0 := by
  refine le_antisymm ?_ (excess_nonneg _ _ _ _ _)
  unfold excess
  refine Real.iSup_le (fun n ↦ ?_) le_rfl
  refine max_le ?_ le_rfl
  have hr : 0 ≤ radius σp A N (n + 1) := mul_nonneg hσp (Real.sqrt_nonneg _)
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hn, sub_self, abs_zero]
  linarith

/-- **Exclusion**: a sequence whose first entry deviates from `μ` by more than `ρ_1` has a positive
excess (for `N ≥ 1`), so `excess` is not trivially `0`. -/
lemma excess_pos_of_lt {σp A : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} {x : ℕ → ℝ}
    (h : radius σp A N 1 < |x 0 - μ|) : 0 < excess σp A N μ x := by
  have hb : BddAbove (Set.range fun n : Fin N ↦
      max (|(∑ i ∈ range (n + 1), x i) / (n + 1 : ℕ) - μ| - radius σp A N (n + 1)) 0) :=
    (Set.finite_range _).bddAbove
  refine lt_of_lt_of_le ?_ (le_ciSup hb ⟨0, hN⟩)
  simp only [zero_add, range_one, sum_singleton, Nat.cast_one, div_one]
  exact lt_max_of_lt_left (by linarith)

/-- **Exclusion**: in the first cycle, an arm whose first reward is below that of another arm by
more than `2ρ_1` is eliminated, so the screening is not trivial. -/
lemma not_mem_active_one {σp A : ℝ} {N : ℕ} {x : α → ℕ → ℝ} {i k : α}
    (h : x k 0 + radius σp A N 1 < x i 0 - radius σp A N 1) : k ∉ active σp A N x 1 := by
  rw [active, mem_filter]
  rintro ⟨-, hk⟩
  have := hk i (by simp [active])
  simp only [zero_add, range_one, sum_singleton, Nat.cast_one, div_one] at this
  linarith

end Incognita.StochasticBandits.ScreenCore
