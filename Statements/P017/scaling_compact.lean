/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame

/-! # P017, `lem:scaling`(iv): compactness of the policies on the half-line -/

@[expose] public section

/-- [INC-P017, Lemma `lem:scaling`(iv)] Every sequence `(Q_n)` in `𝒲_∞` has a subsequence for which
there is `Q ∈ 𝒲_∞` with `r_t(Q_n, h) → r_t(Q, h)` for all `t > 0` and `h ∈ ℝ^K`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the paper's convention) and
  `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* `𝒲_∞` is `LimitGame.IsHalfLinePolicy α` (Definition `def:limit`), `r_t(Q, h)` is `LimitGame.riskAt
  Q h t` (Definition `def:risk`), and the convergence is in `[0, ∞]`. A subsequence is a strictly
  increasing `φ : ℕ → ℕ`; it does not depend on `t` and `h`. -/
theorem Incognita.Statements.P017.scaling_compact
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (Qs : ℕ → MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α))
    (hQs : ∀ n, Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α (Qs n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α),
        Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q ∧
        ∀ t : NNReal, 0 < t → ∀ h : α → ℝ,
          Filter.Tendsto
            (fun n ↦ Incognita.StochasticBandits.LimitGame.riskAt (Qs (φ n)) h t) Filter.atTop
            (nhds (Incognita.StochasticBandits.LimitGame.riskAt Q h t)) := by
  sorry
