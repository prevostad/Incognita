/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY

/-! # P000, `lem:W`: the IMED phase lifts the water level

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:W`] With the default activation exponents `ϑ`, for every run of
`HY(w₀, β, ω, ϑ, γ)` on every sequence of rewards in `[0, 1]` and every batch `j ≥ ℓ_W`:
(i) (W2) holds in batch `j`: every arm `c` pulled in batch `j` has `log N_c(t_(j-1)) ≤ Λ_j`;
(ii) if batch `j` is activated (`j - 1 ∈ Act`), then
`Λ_j ≥ log ((s_(j-1) - t_(j-1)) / K) ≥ log t_(j-1)`.
Here [INC-P000, Definition `def:water`] the water level of batch `j` is
`Λ_j = min_c (N_c(t_j) K̃_(j-1)(c) / x_(j-1)² + log N_c(t_j))`, and `ℓ_W` is the smallest
`j ≥ 2` such that every `j' ≥ j` satisfies `t_(j'-1) ≥ e^e`, `U_(j') + K ≤ t_(j'-1)` and
`t_(j'-1)^(1+ϑ_(j'-1)) - t_(j'-1) - 1 ≥ K t_(j'-1)`.

Differences of form with the paper:
* Arms, grid, parameters and runs as in `Incognita.Statements.P000.imed_round`: `α` finite with
  `K = Fintype.card α ≥ 2`, `g : Grid (Fintype.card α)`, `w₀ ≥ 0`, `β ≥ 2`, `ω_ℓ ∈ (0, 1]`
  non-increasing and `γ_ℓ ∈ (0, 1/2]` for `ℓ ≥ 1`; a run is a trajectory `(O, A, Y)` at `ω` with
  rewards in `[0, 1]` and `A n ω = HY.next … n (history O A Y n ω)`. The activation exponents are
  the default ones, `g.hyTheta`, as the lemma says; `s_ℓ` is `g.imedEnd g.hyTheta ℓ`, `U_j` is
  `g.netSize β j`.
* "`j ≥ ℓ_W`" is written with the definition of `ℓ_W` unfolded: `2 ≤ j` and every `j' ≥ j`
  satisfies the three conditions (`hW`). This is equivalent: the set of the `j ≥ 2` from which the
  three conditions hold is upward closed, and `ℓ_W` is its least element (when it exists, which
  Definition `def:water` asserts for the default `ϑ` and which is not part of the lemma).
* Rounds are numbered from `0`: "the rounds of batch `j`" are the `n` with `g.batchOf n = j`, and
  the arm pulled at the round `n` is `A n ω`; `N_c(t_j)` is `pullCount A c (g.t j) ω`.
* `K̃_(j-1)(c)` is computed at the batch end `t_(j-1)` from the history of the rounds before it,
  `HY.imedKinf w₀ (history O A Y (g.t (j - 1)) ω) (g.t (j - 1)) c`, in `ℝ≥0∞`; the water level is
  the infimum over the arms (a minimum over a finite set) in `EReal` of
  `N_c(t_j) K̃_(j-1)(c) / x_(j-1)²` (computed in `ℝ≥0∞`, `∞` when `K̃ = ∞` and `N ≥ 1`) plus
  `log N_c(t_j)`, as `def:water` writes it. In (ii), `s_(j-1) - t_(j-1)` is a real difference. -/
theorem Incognita.Statements.P000.water_level_lift {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs γ : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta γ g n
      (Learning.history O A Y n ω))
    {j : ℕ} (hj : 2 ≤ j)
    (hW : ∀ j' : ℕ, j ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1) :
    (∀ n : ℕ, g.batchOf n = j →
      ((Real.log (Learning.pullCount A (A n ω) (g.t (j - 1)) ω) : ℝ) : EReal) ≤
        ⨅ c, ((((Learning.pullCount A c (g.t j) ω : ENNReal) *
            Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
              (g.t (j - 1)) c / ENNReal.ofReal (g.ratio (j - 1) ^ 2) : ENNReal) : EReal) +
          ((Real.log (Learning.pullCount A c (g.t j) ω) : ℝ) : EReal))) ∧
    (g.imedEnd g.hyTheta (j - 1) < g.t j →
      ((Real.log (((g.imedEnd g.hyTheta (j - 1) : ℝ) - g.t (j - 1)) / Fintype.card α) : ℝ) :
          EReal) ≤
        ⨅ c, ((((Learning.pullCount A c (g.t j) ω : ENNReal) *
            Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
              (g.t (j - 1)) c / ENNReal.ofReal (g.ratio (j - 1) ^ 2) : ENNReal) : EReal) +
          ((Real.log (Learning.pullCount A c (g.t j) ω) : ℝ) : EReal)) ∧
      Real.log (g.t (j - 1)) ≤
        Real.log (((g.imedEnd g.hyTheta (j - 1) : ℝ) - g.t (j - 1)) / Fintype.card α)) := by
  sorry
