/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameDuplication

/-! # P001, `lem:g-act`(iii): the duplication of an arm in the limit game

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-act`(iii)] For a limit policy `Q'` on `K + 1` arms, `J_# Q'` is a limit
policy on `K` arms and `r^{(K)}(J_# Q', h) = r^{(K+1)}(Q', (h_1, …, h_K, h_1))` for every
`h ∈ ℝ^K`, where `J(x', a')` adds the coordinates of the arm `K + 1` to those of the arm `1`.

Differences of form with the paper:

* Arms: the `K` arms are a type `α` with `[Fintype α] [DecidableEq α]`, for any `K = |α|` (the
  paper exempts (iii) from `K ≥ 2`; the arm `k₀ : α` gives `K ≥ 1`); the `K + 1` arms are
  `Option α`, the arms `some k` and the extra arm `none`. The paper duplicates its arm `1` into
  the arm `K + 1`; here any arm `k₀ : α` is duplicated into `none` (an enumeration of `α`
  starting at `k₀` gives the paper's statement).
* `J` is `LimitGame.dupMap α k₀`:
  `J(x', a')_k = (x'_{some k} + 1{k = k₀} x'_{none}, a'_{some k} + 1{k = k₀} a'_{none})`;
  `J_# Q'` is `Q'.map (dupMap α k₀)`.
* `(h_1, …, h_K, h_1)` is `fun o ↦ o.elim (h k₀) h`: `h k` on the arm `some k`, `h k₀` on `none`.
* A limit policy is `LimitGame.IsLimitPolicy` (Definition `def:limit`) on the arms `α` or
  `Option α`; `r^{(K)}` and `r^{(K+1)}` are `LimitGame.risk α` and `LimitGame.risk (Option α)`
  (Definition `def:risk`), in `[0, ∞]`. -/
theorem Incognita.Statements.P001.act_dup
    {α : Type*} [Fintype α] [DecidableEq α] (k₀ : α)
    (Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega (Option α)))
    (hQ' : Incognita.StochasticBandits.LimitGame.IsLimitPolicy (Option α) Q') :
    Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
      (Q'.map (Incognita.StochasticBandits.LimitGame.dupMap α k₀)) ∧
    ∀ h : α → ℝ, Incognita.StochasticBandits.LimitGame.risk α
        (Q'.map (Incognita.StochasticBandits.LimitGame.dupMap α k₀)) h =
      Incognita.StochasticBandits.LimitGame.risk (Option α) Q' (fun o ↦ o.elim (h k₀) h) := by
  sorry
