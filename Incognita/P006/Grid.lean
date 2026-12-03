/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid

/-! # P006, `lem:grid`: batch ends, batches, logarithmic ends and ratios

Proofs of the three frozen statements of [INC-P006, Lemma `lem:grid`], each with exactly the type
of `Incognita.Statements.P006.<name>`, from the API of `Incognita.BatchedBandits.Grid`.

* (i) `grid_t_ge`: `t_1 + ℓ - 1 ≤ t_ℓ` for `ℓ ≥ 1`, and `t_ℓ → ∞`;
* (ii) `grid_batchOf`: every round is in exactly one batch, `batchOf`;
* (iii) `grid_logEnd`: `L_ℓ ≥ log 2 > 0`, `L` strictly increasing, `x_ℓ > 1`,
  `L_ℓ = L_1 ∏_{k=2}^ℓ x_k` and `t_ℓ = t_{ℓ-1}^{x_ℓ}`.
-/

@[expose] public section

open Filter

namespace Incognita.P006

open Incognita.BatchedBandits

/-- [INC-P006, Lemma `lem:grid`(i)] `t_ℓ ≥ t_1 + ℓ - 1` for `ℓ ≥ 1`, and `t_ℓ → ∞`. -/
theorem grid_t_ge {K : ℕ} (g : Incognita.BatchedBandits.Grid K) :
    (∀ ℓ, 1 ≤ ℓ → g.t 1 + ℓ - 1 ≤ g.t ℓ) ∧ Filter.Tendsto g.t Filter.atTop Filter.atTop := by
  refine ⟨fun ℓ hℓ ↦ ?_, g.strictMono.tendsto_atTop⟩
  induction ℓ, hℓ using Nat.le_induction with
  | base => omega
  | succ ℓ _ ih =>
    have : g.t ℓ < g.t (ℓ + 1) := g.strictMono (Nat.lt_add_one ℓ)
    omega

/-- [INC-P006, Lemma `lem:grid`(ii)] Every round `n` (from `0`) is in exactly one batch, namely
`batchOf n`, with `t (batchOf n - 1) ≤ n < t (batchOf n)`; `batchOf (t ℓ - 1) = ℓ`, `batchOf` is
monotone, and `batchOf n = 1` iff `n < t 1`. -/
theorem grid_batchOf {K : ℕ} (g : Incognita.BatchedBandits.Grid K) :
    (∀ n ℓ, 1 ≤ ℓ → (g.t (ℓ - 1) ≤ n ∧ n < g.t ℓ ↔ g.batchOf n = ℓ)) ∧
      (∀ n, 1 ≤ g.batchOf n ∧ g.t (g.batchOf n - 1) ≤ n ∧ n < g.t (g.batchOf n)) ∧
      (∀ ℓ, 1 ≤ ℓ → g.batchOf (g.t ℓ - 1) = ℓ) ∧
      Monotone g.batchOf ∧
      (∀ n, g.batchOf n = 1 ↔ n < g.t 1) := by
  have hmem : ∀ n ℓ, 1 ≤ ℓ → (g.t (ℓ - 1) ≤ n ∧ n < g.t ℓ ↔ g.batchOf n = ℓ) := by
    intro n ℓ hℓ
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    simpa using (g.batchOf_eq_iff (n := n) (ℓ := m)).symm
  refine ⟨hmem, fun n ↦ ⟨g.one_le_batchOf n, g.t_batchOf_sub_one_le n, g.lt_t_batchOf n⟩,
    fun ℓ hℓ ↦ ?_, fun n m hnm ↦ ?_, fun n ↦ ?_⟩
  · refine (hmem _ ℓ hℓ).1 ⟨?_, ?_⟩
    · have := g.strictMono (show ℓ - 1 < ℓ by omega)
      omega
    · have := g.two_le_t hℓ
      omega
  · have h1 := g.t_batchOf_sub_one_le n
    have h2 := g.lt_t_batchOf m
    have := g.strictMono.lt_iff_lt.mp (show g.t (g.batchOf n - 1) < g.t (g.batchOf m) by omega)
    have := g.one_le_batchOf n
    omega
  · simpa using (hmem n 1 le_rfl).symm

/-- [INC-P006, Lemma `lem:grid`(iii)] `L_ℓ ≥ log 2 > 0` for `ℓ ≥ 1`; `L` is strictly increasing on
`ℓ ≥ 1`; for `ℓ ≥ 2`, `x_ℓ > 1`, `L_ℓ = L_1 ∏_{k=2}^ℓ x_k` and `t_ℓ = t_{ℓ-1}^{x_ℓ}`. -/
theorem grid_logEnd {K : ℕ} (g : Incognita.BatchedBandits.Grid K) :
    (∀ ℓ, 1 ≤ ℓ → Real.log 2 ≤ g.logEnd ℓ) ∧ 0 < Real.log 2 ∧
      StrictMonoOn g.logEnd (Set.Ici 1) ∧
      (∀ ℓ, 2 ≤ ℓ → 1 < g.ratio ℓ) ∧
      (∀ ℓ, 2 ≤ ℓ → g.logEnd ℓ = g.logEnd 1 * ∏ k ∈ Finset.Icc 2 ℓ, g.ratio k) ∧
      (∀ ℓ, 2 ≤ ℓ → (g.t ℓ : ℝ) = (g.t (ℓ - 1) : ℝ) ^ g.ratio ℓ) := by
  refine ⟨fun ℓ hℓ ↦ g.log_two_le_logEnd hℓ, Real.log_pos one_lt_two,
    fun ℓ hℓ ℓ' _ hlt ↦ ?_, fun ℓ hℓ ↦ g.one_lt_ratio hℓ, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · exact Real.log_lt_log (g.t_pos hℓ) (by exact_mod_cast g.strictMono hlt)
  · induction ℓ, hℓ using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.prod_singleton, show (2 : ℕ) = 1 + 1 from rfl,
        g.logEnd_succ_eq le_rfl, mul_comm]
    | succ ℓ hℓ ih =>
      rw [g.logEnd_succ_eq (by omega), ih, Finset.prod_Icc_succ_top (by omega)]
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← g.exp_logEnd (by omega : 1 ≤ m + 1),
      ← g.exp_logEnd (by omega : 1 ≤ m), ← Real.exp_mul, g.logEnd_succ_eq (by omega), mul_comm]

end Incognita.P006
