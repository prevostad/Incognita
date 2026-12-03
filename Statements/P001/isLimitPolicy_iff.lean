/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame

/-! # P001, `lem:g-compact`(i): the limit policies by their martingale conditions

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-compact`(i)] A probability `Q` on `Ω` is a limit policy if and only
if, for every `M ∈ 𝓜 = {X_k, X_k² - τ_k, X_k X_j : k ≠ j}`, every `0 ≤ u ≤ t ≤ 1` and every
bounded `𝓕_u`-measurable `Z`, `E_Q|M_t| < ∞` and `E_Q[(M_t - M_u) Z] = 0`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`.
* "A probability on `Ω`": the paper's `Ω = C₀([0,1], ℝ^K) × 𝒜` is the subset of
  `LimitGame.Omega α` where `X(0) = 0` and `τ` is an allocation (Definition `def:alloc`), so a
  probability on it is a probability measure `Q` on `Omega α` carried by that subset
  (hypotheses `hQ` and `hΩ`). A limit policy is `LimitGame.IsLimitPolicy α Q`
  (Definition `def:limit`).
* `𝓜` is written as the processes `X_k` (first conjunct) and `X_k X_j - 1{k = j} τ_k` for all
  `k, j` (second conjunct): for `k = j` this is `X_k² - τ_k`, for `k ≠ j` it is `X_k X_j`.
* `E_Q|M_t| < ∞` is `Integrable (M t) Q`; `𝓕_u` is the coordinate filtration
  `LimitGame.filtration α u` (Definition `def:alloc`); "bounded" is `∃ C, ∀ ω, |Z ω| ≤ C`. -/
theorem Incognita.Statements.P001.isLimitPolicy_iff
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : MeasureTheory.IsProbabilityMeasure Q)
    (hΩ : ∀ᵐ ω ∂Q, ω.1 0 = 0 ∧ ω.2 ∈ Incognita.StochasticBandits.LimitGame.allocations α) :
    Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ↔
      (∀ k, ∀ u t : unitInterval, u ≤ t →
        ∀ Z : Incognita.StochasticBandits.LimitGame.Omega α → ℝ,
          @Measurable _ ℝ (Incognita.StochasticBandits.LimitGame.filtration α u) _ Z →
          (∃ C, ∀ ω, |Z ω| ≤ C) →
          MeasureTheory.Integrable (fun ω ↦ ω.1 t k) Q ∧
            ∫ ω, (ω.1 t k - ω.1 u k) * Z ω ∂Q = 0) ∧
      (∀ k j, ∀ u t : unitInterval, u ≤ t →
        ∀ Z : Incognita.StochasticBandits.LimitGame.Omega α → ℝ,
          @Measurable _ ℝ (Incognita.StochasticBandits.LimitGame.filtration α u) _ Z →
          (∃ C, ∀ ω, |Z ω| ≤ C) →
          MeasureTheory.Integrable
              (fun ω ↦ ω.1 t k * ω.1 t j - if k = j then ω.2 t k else 0) Q ∧
            ∫ ω, ((ω.1 t k * ω.1 t j - if k = j then ω.2 t k else 0) -
              (ω.1 u k * ω.1 u j - if k = j then ω.2 u k else 0)) * Z ω ∂Q = 0) := by
  sorry
