/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStaircase

/-! # P001, `lem:staircase`: staircase paths

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:staircase`] Let `T ≥ 1`, `α = (α_1, …, α_{T+1}) ∈ [K]^{T+1}` and
`ℓ = (ℓ_0, …, ℓ_{T-1}) ∈ [0, ∞)^T`, and let `Γ(α, ℓ) : [0, ∞) → ℝ^K` be the staircase path. Then
`Γ(α, ℓ)` is continuous, each coordinate is nondecreasing, `∑_k Γ_k(α, ℓ)(t) = t` (so
`Γ(α, ℓ)|_{[0,1]} ∈ 𝒜`), and for every `ℓ' ∈ [0, ∞)^T`,
`sup_{t ≥ 0} ‖Γ(α, ℓ)(t) - Γ(α, ℓ')(t)‖₁ ≤ 2 ‖ℓ - ℓ'‖₁`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`; `ℝ^K` is `α → ℝ`. The paper's sequence of arms (also written
  `α`) is `a : Fin (T + 1) → α`, with `a n` the paper's `α_{n+1}`; the round lengths are
  `ℓ : Fin T → ℝ` with `0 ≤ ℓ r` (0-based indices, as the paper's `ℓ`).
* `Γ(α, ℓ)` is `LimitGame.staircase a ℓ : ℝ → (α → ℝ)`, defined on all of `ℝ`: the claims are on
  `[0, ∞)` (`Set.Ici 0`), the paper's domain (continuity as `ContinuousOn`, monotonicity as
  `MonotoneOn`).
* `Γ(α, ℓ)|_{[0,1]} ∈ 𝒜` is: some allocation `τ ∈ LimitGame.allocations α` (Definition
  `def:alloc`) agrees with `Γ(a, ℓ)` on `[0, 1]`.
* The supremum bound is stated for every `t ≥ 0`, with `‖x‖₁ = ∑_k |x_k|` and
  `‖ℓ - ℓ'‖₁ = ∑_r |ℓ_r - ℓ'_r|`. -/
theorem Incognita.Statements.P001.staircase_properties
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (T : ℕ) (hT : 1 ≤ T) (a : Fin (T + 1) → α) (ℓ : Fin T → ℝ) (hℓ : ∀ r, 0 ≤ ℓ r) :
    ContinuousOn (Incognita.StochasticBandits.LimitGame.staircase a ℓ) (Set.Ici 0) ∧
    (∀ k : α, MonotoneOn (fun t ↦ Incognita.StochasticBandits.LimitGame.staircase a ℓ t k)
      (Set.Ici 0)) ∧
    (∀ t : ℝ, 0 ≤ t → ∑ k, Incognita.StochasticBandits.LimitGame.staircase a ℓ t k = t) ∧
    (∃ τ ∈ Incognita.StochasticBandits.LimitGame.allocations α,
      ∀ t : unitInterval, τ t = Incognita.StochasticBandits.LimitGame.staircase a ℓ t) ∧
    ∀ ℓ' : Fin T → ℝ, (∀ r, 0 ≤ ℓ' r) → ∀ t : ℝ, 0 ≤ t →
      ∑ k, |Incognita.StochasticBandits.LimitGame.staircase a ℓ t k -
          Incognita.StochasticBandits.LimitGame.staircase a ℓ' t k| ≤
        2 * ∑ r, |ℓ r - ℓ' r| := by
  sorry
