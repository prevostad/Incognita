/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameChecks

/-! # Staircase paths

The staircase path `Γ(α, ℓ)` of [INC-P001, Lemma `lem:staircase`]: the allocation that runs the
arms `α_1, …, α_{T+1}` one after the other, round `n + 1` lasting `ℓ_n` (`0 ≤ n < T`), the last arm
`α_{T+1}` running forever. It describes the allocation of a `T`-round policy whose rounds have
random lengths (the simulated allocation of Definition `def:lowsim`).

Indices are 0-based: the sequence of arms is `a : Fin (T + 1) → α` (`a n` is the paper's
`α_{n+1}`) and the round lengths are `ℓ : Fin T → ℝ` (`ℓ r` is the paper's `ℓ_r`). With
`s_n = ∑_{r < n} ℓ_r` and `w_n = ∑_{r < n} ℓ_r e_{a r}` (`0 ≤ n ≤ T`), the path is
`Γ(a, ℓ)(t) = w_n + (t - s_n) e_{a n}` for `t ∈ [s_n, s_{n+1})`, `s_{T+1} = ∞`.

## Main definitions

* `Incognita.StochasticBandits.LimitGame.staircase a ℓ`: the path `Γ(a, ℓ) : ℝ → ℝ^α`.

## Checks

* `staircase_of_forall_eq_zero` (known case): when every round has length `0`, the last arm runs
  from time `0`: `Γ(a, 0)(t) = t e_{a T}`.
* `staircase_of_lt` (known case): during the first round (`t < ℓ_0`), the first arm runs:
  `Γ(a, ℓ)(t) = t e_{a 0}`.
* `staircase_eq_singleArm`, `staircase_const_eq_singleArm` (known cases): when every round has
  length `0`, or when the arm sequence is constant, the restriction of `staircase` to `[0, 1]`
  agrees with `LimitGame.singleArm`.
-/

@[expose] public section

open scoped unitInterval

namespace Incognita.StochasticBandits.LimitGame

variable {α : Type*} [DecidableEq α]

/-- The **staircase path** `Γ(a, ℓ)` [INC-P001, Lemma `lem:staircase`] of a sequence of arms
`a : Fin (T + 1) → α` and of round lengths `ℓ : Fin T → ℝ`: with `s_n = ∑_{r < n} ℓ_r` and
`w_n = ∑_{r < n} ℓ_r e_{a r}`, `Γ(a, ℓ)(t) = w_n + (t - s_n) e_{a n}`, where `n ≤ T` is the largest
index with `s_n ≤ t`. For `ℓ ≥ 0` and `t ≥ 0`, this `n` is the one with `t ∈ [s_n, s_{n+1})`
(`s_{T+1} = ∞`; rounds of length `0` are empty intervals), the paper's definition; `a n` is the
paper's `α_{n+1}` (0-based indices). The paper defines the path on `[0, ∞)` only; for `t < 0` the
value is irrelevant (`n = 0`). -/
noncomputable def staircase {T : ℕ} (a : Fin (T + 1) → α) (ℓ : Fin T → ℝ) (t : ℝ) : α → ℝ :=
  let n := Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ t) T
  (∑ r : Fin T with r.val < n, ℓ r • Pi.single (a r.castSucc) 1) +
    (t - ∑ r : Fin T with r.val < n, ℓ r) •
      Pi.single (a ⟨n, Nat.lt_succ_of_le (Nat.findGreatest_le T)⟩) 1

/-- **Known case**: when every round has length `0`, the staircase path is the last arm `a T` run
from time `0`: `Γ(a, 0)(t) = t e_{a T}`. -/
lemma staircase_of_forall_eq_zero {T : ℕ} (a : Fin (T + 1) → α) {ℓ : Fin T → ℝ}
    (hℓ : ∀ r, ℓ r = 0) {t : ℝ} (ht : 0 ≤ t) :
    staircase a ℓ t = t • Pi.single (a (Fin.last T)) 1 := by
  have hn : Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ t) T = T :=
    Nat.findGreatest_eq_iff.2
      ⟨le_rfl, fun _ ↦ by simp [hℓ, ht], fun n hn hn' ↦ absurd hn' (by omega)⟩
  simp only [staircase]
  simp_rw [hn, hℓ, zero_smul, Finset.sum_const_zero, zero_add, sub_zero]
  rfl

/-- **Known case**: during the first round, `0 ≤ t < ℓ_0`, the staircase path runs the first arm:
`Γ(a, ℓ)(t) = t e_{a 0}`. -/
lemma staircase_of_lt {T : ℕ} (a : Fin (T + 2) → α) {ℓ : Fin (T + 1) → ℝ} (hℓ : ∀ r, 0 ≤ ℓ r)
    {t : ℝ} (ht : t < ℓ 0) :
    staircase a ℓ t = t • Pi.single (a 0) 1 := by
  have hn : Nat.findGreatest (fun n ↦ ∑ r : Fin (T + 1) with r.val < n, ℓ r ≤ t) (T + 1) = 0 := by
    refine Nat.findGreatest_eq_iff.2 ⟨Nat.zero_le _, fun h ↦ absurd rfl h, fun n hn _ hle ↦ ?_⟩
    have h0 : (0 : Fin (T + 1)) ∈ Finset.univ.filter fun r : Fin (T + 1) ↦ r.val < n := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero]
      omega
    exact (ht.trans_le (Finset.single_le_sum (fun r _ ↦ hℓ r) h0)).not_ge hle
  simp only [staircase]
  simp_rw [hn]
  simp

/-- **Known case**: when every round has length `0`, the restriction of the staircase path to
`[0, 1]` agrees with `singleArm α (a (Fin.last T))`. -/
lemma staircase_eq_singleArm {T : ℕ} (a : Fin (T + 1) → α) {ℓ : Fin T → ℝ}
    (hℓ : ∀ r, ℓ r = 0) (t : I) :
    staircase a ℓ t = singleArm α (a (Fin.last T)) t := by
  rw [staircase_of_forall_eq_zero a hℓ t.property.1]
  ext k
  simp [singleArm, Pi.single_apply]

/-- **Known case**: when the arm sequence is constant equal to `k₀`, the restriction of the
staircase path to `[0, 1]` agrees with `singleArm α k₀` (for any round lengths `ℓ`). -/
lemma staircase_const_eq_singleArm {T : ℕ} (k₀ : α) (ℓ : Fin T → ℝ) (t : I) :
    staircase (fun _ ↦ k₀) ℓ t = singleArm α k₀ t := by
  simp only [staircase, ← Finset.sum_smul, ← add_smul, add_sub_cancel]
  ext k
  simp [singleArm, Pi.single_apply]

end Incognita.StochasticBandits.LimitGame
