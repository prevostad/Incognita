/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Batched

/-! # P006, `lem:mask`: the masked form of "sees the rewards up to `r`" and of batching

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Lemma `lem:mask`] Let `π` be a learner. For `t ≥ 1` and an integer `r ≥ 0`,
`mask_r` is measurable, and `π_t` sees the rewards up to `r` if and only if
`π_t(· | h) = π_t(· | mask_r(h))` for every `h ∈ ℋ_{t-1}`. Hence, for a grid `g`, `π` is batched
on `g` if and only if `π_t` is the kernel `h ↦ π_t(· | mask_{t_{b(t)-1}}(h))` for every `t ≥ 1`.

Differences of form with the paper:
* The arms are a finite type `α` with the discrete σ-algebra (`Fintype α`,
  `MeasurableSingletonClass α`). A learner is an LML algorithm `Algorithm Unit α ℝ`: its policy at
  the 0-based round `n` is the paper's `π_{n+1}`, a kernel from `Hist Unit α ℝ n × Unit` (histories
  of the rounds `0, …, n - 1`, with the trivial observation) to `α`; `π_t(· | h)` is
  `alg.policy n (h, ())`, and equality of two kernels is their equality at every `h`.
* `mask_r` replaces the rewards `y_s` of the paper's rounds `s > r` by `0`; with `s = i + 1` these
  are the 0-based rounds `i ≥ r`, so `mask_r h` is written
  `fun i ↦ if i < r then h i else ((), (h i).action, 0)`. Measurability is for the product
  σ-algebra of `Hist Unit α ℝ n`.
* "Sees the rewards up to `r`" is `SeesRewardsUpTo alg n r`, and "batched on `g`" is
  `IsBatched alg g` (the paper's `t_{b(t)-1}` is `g.t (g.batchOf n - 1)`), as in the frozen
  statements of `thm:main`. A grid is a `Grid (Fintype.card α)`.
* The paper's convention `K ≥ 2` is not needed and not added. -/
theorem Incognita.Statements.P006.seesRewardsUpTo_iff_mask {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (alg : Learning.Algorithm Unit α ℝ) :
    (∀ n r : ℕ,
      Measurable (fun (h : Learning.Hist Unit α ℝ n) (i : Fin n) ↦
          if (i : ℕ) < r then h i else ((), (h i).action, (0 : ℝ))) ∧
        (Incognita.BatchedBandits.SeesRewardsUpTo alg n r ↔
          ∀ h : Learning.Hist Unit α ℝ n, alg.policy n (h, ()) =
            alg.policy n
              (fun i : Fin n ↦ if (i : ℕ) < r then h i else ((), (h i).action, 0), ()))) ∧
      ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        (Incognita.BatchedBandits.IsBatched alg g ↔
          ∀ (n : ℕ) (h : Learning.Hist Unit α ℝ n), alg.policy n (h, ()) =
            alg.policy n (fun i : Fin n ↦
              if (i : ℕ) < g.t (g.batchOf n - 1) then h i else ((), (h i).action, 0), ())) := by
  sorry
